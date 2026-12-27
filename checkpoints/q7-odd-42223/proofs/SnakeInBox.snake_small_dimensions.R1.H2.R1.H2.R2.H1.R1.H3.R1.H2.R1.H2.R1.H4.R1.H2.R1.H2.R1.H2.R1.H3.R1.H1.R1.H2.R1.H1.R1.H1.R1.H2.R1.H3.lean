import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2280359 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 131953475846196) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 7449600047) (lf 132506252353681) (lf 17114710238)) (node (node (lf 11879587985) (lf 131955623329876) (lf 11879587985) (lf 11879587985)) (lf 4362543145) (lf 1008925627905638600) (lf 3424553)) (node (lf 50031738724379) (lf 139100905971885) (lf 123710025179297) (lf 3506533)) (node (lf 123705863938201) (lf 14362984647) (lf 131957301805228) (lf 10201366552))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 97318524526761) (lf 121510599237781) (lf 8389533761)) (node (node (lf 46732801155093) (lf 16912449636) (lf 46732801155093) (lf 46732801155093)) (lf 67624193450011) (lf 51132995575837) (lf 3391803)) (node (lf 85837127663781805736230924) (lf 12953575583) (lf 13134568226422339960868) (lf 3482023)) (node (lf 55528894341157) (lf 7969930299079227113608) (lf 132507191877809) (lf 123155772080156))) (node (node (node (lf 9887797112474236461060) (lf 16107044931) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7084346957107568115856) (lf 122060287959190) (lf 3482023)) (node (lf 10671562903) (lf 33539064504349) (lf 121510330736797) (lf 3375433)) (node (lf 6375596059) (lf 96716463925156082222497824) (lf 7584161893) (lf 3441021)) (node (lf 101166882300040) (lf 7315497029) (lf 974951) (lf 123156577386536))) (node (node (node (lf 1695889) (lf 14362992726) (lf 1695889) (lf 1695889)) (lf 12349513876) (lf 48933972287513) (lf 3326223)) (node (lf 88520954929289) (lf 106115557187765) (lf 140202833862871) (lf 3490133)) (node (lf 1318945) (lf 680003) (lf 1941613) (lf 16107044871)) (node (lf 90671650296583557193433100) (lf 778319) (lf 8389501021) (lf 11543543852)))) (node (node (node (node (lf 4630683653) (lf 12482797626) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 6107603027) (lf 140203706269886)) (node (node (lf 1812127763) (lf 14362116182) (lf 1812127763) (lf 1812127763)) (lf 12953526453) (lf 1794139) (lf 3522861)) (node (lf 120409073901723) (lf 9298023808194401697964) (lf 123709890896033) (lf 3424615)) (node (lf 106113677861009) (lf 57729259986953) (lf 110621361574202983892762670) (lf 139648178307096))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849705) (lf 120960776315028) (lf 7584096321)) (node (node (lf 46732801122309) (lf 17046683750) (lf 46732801122309) (lf 46732801122309)) (lf 94905178124558541550600218) (lf 139103322218715) (lf 3408193)) (node (lf 121508719730843) (lf 12819325103) (lf 13208400242012120989734) (lf 3252619)) (node (lf 1324083581899038726) (lf 8560262142083443753096) (lf 1085498367919587536) (lf 138548935098396))) (node (node (node (lf 112711552868493) (lf 13893173320) (lf 112711552868493) (lf 112711552868493)) (lf 3959840787) (lf 53332287348821) (lf 3178761)) (node (lf 1253401) (lf 68723570860061) (lf 8265136760400524181660) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 106115557171377) (lf 7047258153) (lf 3408255)) (node (lf 1044936280432255112) (lf 14832771277) (lf 974953) (lf 138549740404776))) (node (node (node (lf 113261375897744) (lf 1695844) (lf 113261375897744) (lf 113261375897744)) (lf 12752191638) (lf 6510288921) (lf 3408153)) (node (lf 119307280490633) (lf 103916399665325) (lf 140202699612319) (lf 3473751)) (node (lf 18143888220177) (lf 55531042086981) (lf 68727060930661) (lf 92369177608216)) (node (lf 130304812884109) (lf 1827023) (lf 14020088513050138345532) (lf 139649520484396)))) (node (node (node (node (lf 188423) (lf 116560715481146) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 1744981) (lf 8523849793)) (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (lf 12953526425) (lf 14832853147) (lf 3375413)) (node (lf 1286173) (lf 1564735) (lf 1013431976714698912) (lf 3309933)) (node (lf 7084274890716363292816) (lf 99135754527523827993837576) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 110512261243017) (lf 12885737536) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833321) (lf 103367511432038939215151174) (lf 3227907)) (node (lf 117110136348821) (lf 12617998490) (lf 139103053766813) (lf 3178821)) (node (lf 121508719730837) (lf 17114325167) (lf 57731273498697) (lf 3449251)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 1085497268139327664) (lf 102265856147496))) (node (node (node (lf 112161730035853) (lf 13422592072) (lf 112161730035853) (lf 112161730035853)) (lf 11363464596172608782356) (lf 53332287348809) (lf 3326217)) (node (lf 84628054144109948558278664) (lf 35738221912093) (lf 9298167940976408625308) (lf 3293515)) (node (lf 14966595743) (lf 7121298999747529801888) (lf 62129453998121) (lf 11543085063)) (node (lf 58827831894059) (lf 15906480325) (lf 1693418338057388088) (lf 105564659515436))) (node (node (node (lf 5435957257) (lf 16912449615) (lf 5435957257) (lf 5435957257)) (lf 1515577) (lf 119311441764505) (lf 3391773)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 1843297) (lf 3277149)) (node (lf 35736342700049) (lf 117111747322053) (lf 68726792429645) (lf 105563317338136)) (node (lf 1062952877965025420) (lf 123709085556937) (lf 16980345020) (lf 109963242962996)))) (node (node (node (node (lf 22541666164741) (lf 12483084346) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 12544200349672429731908) (lf 8523751489)) (node (node (lf 15944596496389) (lf 138553498501216) (lf 15944596496389) (lf 15944596496389)) (lf 101716973658265) (lf 53332555817045) (lf 3506485)) (node (lf 85835946946058649289785356) (lf 106115691405487) (lf 1603340847951945764) (lf 3285391)) (node (lf 24741763391493) (lf 128107132035271) (lf 132507192107241) (lf 10469629980))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 106114751733905) (lf 122610110881943) (lf 3326211)) (node (lf 1237015) (lf 35738222026797) (lf 139103322218701) (lf 3162439)) (node (lf 8117414157133615939724) (lf 4362592317) (lf 62129454243881) (lf 3187075)) (node (lf 89464347826477860678582308) (lf 14631420108) (lf 1007667) (lf 11274936360))) (node (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 103916265447573) (lf 53332287332425) (lf 3211535)) (node (lf 84628054252200188107194376) (lf 68723570810925) (lf 105785658228184424664121374) (lf 3375445)) (node (lf 12819095703) (lf 869299194036617376) (lf 16108036264) (lf 14227767303)) (node (lf 26941055082509) (lf 15906480269) (lf 8255266875) (lf 13892943916))) (node (node (node (lf 14026940557) (lf 117661971955796) (lf 14026940557) (lf 14026940557)) (lf 31339638497305) (lf 123709622493385) (lf 3211559)) (node (lf 7969822190145161560200) (lf 106115557073053) (lf 123710025212121) (lf 3375461)) (node (lf 106113677910169) (lf 56630687899719) (lf 139104396091597) (lf 13892780056)) (node (lf 3288719399) (lf 132505178579089) (lf 8523833455) (lf 117659824472116))))) (node (node (node (node (node (lf 872488965) (lf 138550545711156) (lf 872488965) (lf 872488965)) (lf 91277957943850287122169894) (lf 8265082710607389065360) (lf 17114710206)) (node (node (lf 14027071633) (lf 138552693194836) (lf 14027071633) (lf 14027071633)) (lf 4362543129) (lf 977398781112287384) (lf 3457321)) (node (lf 32437673615379) (lf 139100905971869) (lf 123710025113761) (lf 3539301)) (node (lf 106113677893777) (lf 1646665) (lf 138554371571884) (lf 10201382936))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 121510330671253) (lf 925793)) (node (node (lf 29139004465157) (lf 17046683748) (lf 29139004465157) (lf 29139004465157)) (lf 94902964506261946789871642) (lf 68725718556701) (lf 3244349)) (node (lf 88521223397517) (lf 17114341567) (lf 13208400242012188368966) (lf 3359091)) (node (lf 55528357404677) (lf 8560226109437932765320) (lf 132507057856721) (lf 10469802012))) (node (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855234388183685070992) (lf 118761685827734) (lf 3514795)) (node (lf 14429659287) (lf 68723570860085) (lf 139103053717661) (lf 3408201)) (node (lf 4228112407) (lf 106115691421881) (lf 62129454227529) (lf 3473789)) (node (lf 127555698294953) (lf 5167947789) (lf 974935) (lf 11275108392))) (node (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 12617949332) (lf 5973385241) (lf 3227927)) (node (lf 119307817394327) (lf 106115557187757) (lf 123710025162911) (lf 3539285)) (node (lf 18144022470681) (lf 1613893) (lf 62129722712165) (lf 16912449543)) (node (lf 90673421238059478307651620) (lf 909391) (lf 8389500989) (lf 11543560236)))) (node (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (lf 130854635831471) (lf 5704933395) (lf 1040509)) (node (node (lf 1220629) (lf 14362132566) (lf 1220629) (lf 1220629)) (lf 12416622761) (lf 6376104027) (lf 3359023)) (node (lf 102265185861787) (lf 9298023808194401697948) (lf 123709622460577) (lf 3457383)) (node (lf 123705863905425) (lf 48933166948361) (lf 140203907735727) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 117660629778496) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607919) (lf 118761551593620) (lf 3162371)) (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 12752224443) (lf 123709890977949) (lf 3440961)) (node (lf 88521223348365) (lf 12819325087) (lf 1908841) (lf 3375481)) (node (lf 1384489) (lf 647245) (lf 1085498367919587504) (lf 139648446742556))) (node (node (node (lf 112711552966797) (lf 116561655005256) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 48934106603593) (lf 3211529)) (node (lf 18143619768329) (lf 35738221977645) (lf 9298167940976811344028) (lf 3195211)) (node (lf 10805829787) (lf 106115557171361) (lf 57731139051561) (lf 3441023)) (node (lf 1044936280432255112) (lf 15906513101) (lf 974937) (lf 139649252048936))) (node (node (node (lf 1187857) (lf 1695846) (lf 1187857) (lf 1187857)) (lf 1507478) (lf 5973286937) (lf 3424537)) (node (lf 119309428072601) (lf 139100906021045) (lf 140202699579551) (lf 3490135)) (node (lf 35736342732825) (lf 55531042021381) (lf 62129722662989) (lf 94568200896536)) (node (lf 103365905588364) (lf 1958095) (lf 139104127525053) (lf 102266661453876)))) (node (node (node (node (lf 319495) (lf 117660227125306) (lf 319495) (lf 319495)) (lf 35737416605737) (lf 48933972369477) (lf 1040497)) (node (node (lf 29139004465171) (lf 15033204832) (lf 29139004465171) (lf 29139004465171)) (lf 12416524441) (lf 14967070875) (lf 3391797)) (node (lf 51129505521685) (lf 35738356244527) (lf 1013431976446263456) (lf 3162479)) (node (lf 8265006124671624773784) (lf 99135754527527676485877768) (lf 62129856946257) (lf 105563585773596))) (node (node (node (lf 109961364504713) (lf 131954281152576) (lf 109961364504713) (lf 109961364504713)) (lf 106114751766673) (lf 103367511432038939215151126) (lf 3252619)) (node (lf 98966516727957) (lf 12752216218) (lf 123709890928845) (lf 3195205)) (node (lf 121508719730829) (lf 17114325151) (lf 57731273498665) (lf 3473785)) (node (lf 26940786647049) (lf 1695949) (lf 974931) (lf 105564391079976))) (node (node (node (lf 385041) (lf 13422608456) (lf 385041) (lf 385041)) (lf 11363446580124630417428) (lf 6510288983) (lf 3178765)) (node (lf 84628054252200188107210772) (lf 68723839311917) (lf 1826911) (lf 3342667)) (node (lf 10671579287) (lf 869299194305118384) (lf 7047028777) (lf 12080021511)) (node (lf 1417261) (lf 13758931085) (lf 8523849851) (lf 11543273516))) (node (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 35737953542185) (lf 123709622509769) (lf 3490077)) (node (lf 7969822190145161576596) (lf 106115557138605) (lf 6510338081) (lf 3244383)) (node (lf 53330676293657) (lf 13691846853) (lf 68726792429613) (lf 10201096216)) (node (lf 129754989961356) (lf 132505178579145) (lf 139104060407996) (lf 12080242740)))) (node (node (node (node (lf 40133852209157) (lf 131953878499386) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 12544200349672429731860) (lf 1024113)) (node (node (lf 29139004497941) (lf 139653010145376) (lf 29139004497941) (lf 29139004497941)) (lf 106115288604825) (lf 68725718605909) (lf 3522869)) (node (lf 85837127663781805736280084) (lf 106115691405471) (lf 13134568226422339960868) (lf 3309935)) (node (lf 55528357437477) (lf 128106595147913) (lf 132507192107217) (lf 13892812828))) (node (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607913) (lf 119311441649815) (lf 3350935)) (node (lf 47830433718291) (lf 35738222026781) (lf 123709890863261) (lf 3211591)) (node (lf 8117414157133615890572) (lf 4362592289) (lf 7047274569) (lf 3219847)) (node (lf 89464347826474012186542088) (lf 1679437) (lf 679987) (lf 13892911144))) (node (node (node (lf 9961593105864873607174) (lf 14227767375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366442524820) (lf 6510288981) (lf 3244303)) (node (lf 88520954929301) (lf 68723570810909) (lf 123710025195735) (lf 3391829)) (node (lf 14966579351) (lf 869298094524989600) (lf 15638003880) (lf 14362001415)) (node (lf 59926672416805) (lf 8707854109071898083468) (lf 8255135803) (lf 116559775957036))) (node (node (node (lf 10805715081) (lf 123159530176596) (lf 10805715081) (lf 10805715081)) (lf 3825639465) (lf 123709622493337) (lf 3227943)) (node (lf 1269787) (lf 139101174472877) (lf 123710025212113) (lf 3391845)) (node (lf 123705863954585) (lf 98530627489893313900199942) (lf 139104396091565) (lf 116558433779736)) (node (lf 7449485359) (lf 132506252353737) (lf 8523735135) (lf 123157382692916))))) (node (node (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 8855378520966094717072) (lf 17114579134)) (node (node (lf 14027202705) (lf 139652204838996) (lf 14027202705) (lf 14027202705)) (lf 3825541145) (lf 1008925627905540248) (lf 3522857)) (node (lf 102815008792731) (lf 139100905906333) (lf 123709890961617) (lf 3359079)) (node (lf 123705863938193) (lf 48933166964805) (lf 1957999) (lf 131951596797976))) (node (node (node (lf 79790579942186610048679940) (lf 12885549120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849709) (lf 120960776315076) (lf 925761)) (node (node (lf 46731190509573) (lf 16107044966) (lf 46731190509573) (lf 46731190509573)) (lf 94905178124558541550665770) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 103914654638235) (lf 140200686117039) (lf 13208400242012188368934) (lf 3391859)) (node (lf 55528894275589) (lf 8560262138234951729288) (lf 132507057856689) (lf 10469818396))) (node (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 122060220711062) (lf 3522821)) (node (lf 14429708439) (lf 33539064438813) (lf 139103053652125) (lf 3457353)) (node (lf 6375596055) (lf 106115691421873) (lf 62129454227497) (lf 3359103)) (node (lf 127555161366664) (lf 7315628109) (lf 8523800663) (lf 11275124776))) (node (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 12752191638) (lf 6510288969) (lf 3277079)) (node (lf 88520954912905) (lf 106115557187741) (lf 140202833862815) (lf 3359063)) (node (lf 35736342749213) (lf 55531042054213) (lf 68726792478821) (lf 17046683655)) (node (lf 90673421238057828838834188) (lf 1712335) (lf 8389369917) (lf 131952938975276)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12482895930) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1450033) (lf 6107619411) (lf 8523849841)) (node (node (lf 15944596496403) (lf 131955757547606) (lf 15944596496403) (lf 15944596496403)) (lf 12416622745) (lf 104576584825608357357961242) (lf 3244337)) (node (lf 119857371906203) (lf 9298023808194401632412) (lf 1013431976714764496) (lf 3506535)) (node (lf 123708011454617) (lf 57729259970569) (lf 131957436039342) (lf 94568469331996))) (node (node (node (lf 110511187435657) (lf 123158187999296) (lf 110511187435657) (lf 110511187435657)) (lf 106114751766697) (lf 120960574849172) (lf 3187075)) (node (node (lf 117108525703317) (lf 139654083887216) (lf 117108525703317) (lf 117108525703317)) (lf 104466222637210) (lf 139103053766869) (lf 3522881)) (node (lf 103914654638229) (lf 17114325179) (lf 62129454243941) (lf 3408249)) (node (lf 31338833174565) (lf 745551) (lf 1085498367919390896) (lf 94569274638376))) (node (node (node (lf 112160656195725) (lf 117661166649416) (lf 112160656195725) (lf 112160656195725)) (lf 31339638579221) (lf 5973401685) (lf 3227913)) (node (lf 31337759301641) (lf 35738221977629) (lf 9298167940976811278492) (lf 3244363)) (node (lf 10805829783) (lf 106115557105825) (lf 7584161865) (lf 10200743943)) (node (lf 32438747504683) (lf 14027432077) (lf 860249) (lf 98967589650476))) (node (node (node (lf 1140957193) (lf 16107044943) (lf 1140957193) (lf 1140957193)) (lf 12752191638) (lf 123709622509781) (lf 3490073)) (node (lf 119309428007049) (lf 103916399599773) (lf 8265145767599913156766) (lf 3359067)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 62129722662957) (lf 98966247473176)) (node (lf 129754989985965) (lf 1712209) (lf 16980476124) (lf 105565196386356)))) (node (node (node (node (lf 581639) (lf 123157785346106) (lf 581639) (lf 581639)) (lf 26941055115281) (lf 46734814781461) (lf 1040481)) (node (node (lf 46731190509587) (lf 15033221216) (lf 46731190509587) (lf 46731190509587)) (lf 106115288703145) (lf 122060556427418) (lf 3424565)) (node (lf 51129237020685) (lf 35738356244511) (lf 1013430876934635680) (lf 3211631)) (node (lf 8265006124671490523280) (lf 99135754527527676485861384) (lf 7584211025) (lf 10469531676))) (node (node (node (lf 109962438246537) (lf 138551351017536) (lf 109962438246537) (lf 109962438246537)) (lf 132504104607917) (lf 103367511405016791359471638) (lf 3285391)) (node (lf 116558702772373) (lf 1548349) (lf 139103322218709) (lf 3227973)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 7584161895) (lf 3506553)) (node (lf 31339370061833) (lf 1794253) (lf 974899) (lf 11274838056))) (node (node (node (lf 647185) (lf 131954818023496) (lf 647185) (lf 647185)) (lf 11363464594523139899412) (lf 5973401673) (lf 3244301)) (node (lf 84628054252196339615170568) (lf 68723839311901) (lf 53332690034775) (lf 3244369)) (node (lf 12819095707) (lf 869299194305118368) (lf 132506789159081) (lf 12482723847)) (node (lf 59926403964965) (lf 15906611405) (lf 8389615675) (lf 109962706092076))) (node (node (node (lf 5436088337) (lf 17046683727) (lf 5436088337) (lf 5436088337)) (lf 35737953542169) (lf 123709622509721) (lf 3522845)) (node (lf 7969822186296669536392) (lf 106115557138589) (lf 6510321753) (lf 3318163)) (node (lf 106113677910173) (lf 14228750533) (lf 59930162339885) (lf 109961363914776)) (node (lf 1062952877965025420) (lf 132506252353741) (lf 139104060407996) (lf 13893009460)))) (node (node (node (node (lf 40134925950981) (lf 138550948364346) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446953) (lf 12544182333624451366932) (lf 1024097)) (node (node (lf 46731190542357) (lf 835684) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 51133398294557) (lf 3309881)) (node (lf 85837127663781805736280076) (lf 140200686117051) (lf 1603338648727093284) (lf 3342703)) (node (lf 55528894308389) (lf 114912455598217) (lf 132507192107185) (lf 116558702215196))) (node (node (node (lf 24740957888517) (lf 15033172035) (lf 24740957888517) (lf 24740957888517)) (lf 132503030800529) (lf 122060287959238) (lf 3416479)) (node (lf 47830836387863) (lf 68723839311931) (lf 139103322218653) (lf 3227975)) (node (lf 4228128799) (lf 4362575929) (lf 7047274537) (lf 3391869)) (node (lf 89464347826477860678565896) (lf 7315529805) (lf 1666398940255895602) (lf 116559507521576))) (node (node (node (lf 1302673) (lf 14228774996) (lf 1302673) (lf 1302673)) (lf 12617973941) (lf 53332287332377) (lf 3260687)) (node (lf 84122774184073) (lf 68723570745373) (lf 140202833862875) (lf 3424597)) (node (lf 14966841503) (lf 565315) (lf 7449976939) (lf 15033171975)) (node (lf 59927477723173) (lf 663631) (lf 2072701) (lf 117659287601196))) (node (node (node (lf 11879456905) (lf 14227898452) (lf 11879456905) (lf 11879456905)) (lf 3825639449) (lf 119311307448473) (lf 3309863)) (node (lf 32437673631771) (lf 139101174472861) (lf 123710025212065) (lf 3424613)) (node (lf 123708011454623) (lf 98531217785703672605851654) (lf 132507057627309) (lf 117657945423896)) (node (lf 4228243495) (lf 123709085524113) (lf 115457101795695841518534718) (lf 12080414772))))) (node (node (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 5839167571) (lf 140203706269886)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11511056563710483300376) (lf 1008925627771322520) (lf 3457325)) (node (lf 120409073885339) (lf 7084401006900703232156) (lf 123709890961569) (lf 3408231)) (node (lf 123708011454621) (lf 40136939708425) (lf 110621361578709332567638062) (lf 138548666662936))) (node (node (node (lf 79791760533807327459983364) (lf 13893107776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783081) (lf 990910679573102740) (lf 794689)) (node (node (lf 46732801187861) (lf 16912449638) (lf 46732801187861) (lf 46732801187861)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 3375425)) (node (lf 121506840682651) (lf 140200686117023) (lf 13208400238713586106406) (lf 3539315)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 132507057660081) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 13422420040) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 1777753) (lf 3547567)) (node (lf 117658348617879) (lf 68723570860077) (lf 9298167940976811344076) (lf 3490121)) (node (lf 6375858207) (lf 106115691421857) (lf 7047258185) (lf 3383707)) (node (lf 127555698237576) (lf 14027432133) (lf 7986798679) (lf 131952670539816))) (node (node (node (lf 1695919) (lf 819279) (lf 1695919) (lf 1695919)) (lf 1556664) (lf 53332287234073) (lf 3375385)) (node (lf 101715631349909) (lf 139101174472891) (lf 140202699612375) (lf 3408215)) (node (lf 35736342749209) (lf 55530236715013) (lf 59930565189677) (lf 85772107743256)) (node (lf 90673421238059478307602444) (lf 1695943) (lf 68726792364093) (lf 138550008840236)))) (node (node (node (node (lf 73735) (lf 13893058618) (lf 73735) (lf 73735)) (lf 26941189365801) (lf 5839151123) (lf 8523849825)) (node (node (lf 29138736029715) (lf 138552827412566) (lf 29138736029715) (lf 29138736029715)) (lf 12953526441) (lf 14967087323) (lf 3326257)) (node (lf 119859250970779) (lf 9298010295745849426076) (lf 1013431976714764448) (lf 3539303)) (node (lf 123708011454609) (lf 99135754527527676485877828) (lf 139654017433774) (lf 98966515908636))) (node (node (node (lf 110512261177481) (lf 12885721152) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 1761367) (lf 3195139)) (node (node (lf 117110136316053) (lf 139654889193596) (lf 117110136316053) (lf 117110136316053)) (lf 104466222637210) (lf 121510733455517) (lf 3547567)) (node (lf 121506572181645) (lf 140200551866543) (lf 7047274597) (lf 3424633)) (node (lf 22542605918217) (lf 876623) (lf 1085498367650955440) (lf 98967321215016))) (node (node (node (lf 112161729937549) (lf 123158724870216) (lf 112161729937549) (lf 112161729937549)) (lf 11363464596172608782372) (lf 48934106603545) (lf 3293449)) (node (lf 84626873552489231146975240) (lf 68723839311925) (lf 9298154428528259072156) (lf 3260747)) (node (lf 12819112095) (lf 106115288670369) (lf 7584161833) (lf 11274616839)) (node (lf 58827831877675) (lf 14832738501) (lf 729145) (lf 102266124582956))) (node (node (node (lf 3288473609) (lf 16107823216) (lf 3288473609) (lf 3288473609)) (lf 1556630) (lf 119311441764553) (lf 3522841)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 9371950412022486253726) (lf 3440987)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 68727060930605) (lf 102264782405656)) (node (lf 129754184654988) (lf 101553901350691461298487312) (lf 16980476092) (lf 12080144436)))) (node (node (node (node (lf 1122313) (lf 12483067962) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 48933972254741) (lf 1040449)) (node (node (lf 46732801122323) (lf 131956428636256) (lf 46732801122323) (lf 46732801122323)) (lf 106115288703129) (lf 1810525) (lf 3473717)) (node (lf 51131384569877) (lf 12953575611) (lf 1603340847951945796) (lf 3244399)) (node (lf 29140078370853) (lf 114912455614661) (lf 111225344864161882050265136) (lf 109961632350236))) (node (node (node (lf 109962438312073) (lf 139650862661696) (lf 109962438312073) (lf 109962438312073)) (lf 132503030833297) (lf 103367511432038939215052822) (lf 3293443)) (node (lf 116560313417877) (lf 35738222026805) (lf 123709890928797) (lf 3342661)) (node (lf 8117414157133615939732) (lf 1581121) (lf 62129454243913) (lf 3539321)) (node (lf 57727649128457) (lf 1794255) (lf 1007699) (lf 109962437656616))) (node (node (node (lf 647199) (lf 138551887888456) (lf 647199) (lf 647199)) (lf 11363464596172608667668) (lf 5973401625) (lf 3162383)) (node (lf 84628054252200188107210760) (lf 33538661785629) (lf 52232909938719) (lf 3342673)) (node (lf 14966579355) (lf 869299194305052832) (lf 16108036296) (lf 12885426183)) (node (lf 59926403964941) (lf 14832738445) (lf 8523833403) (lf 11543371820))) (node (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 4362543157) (lf 119311441666201) (lf 3440927)) (node (lf 7969822190145161576584) (lf 139101174472885) (lf 6510288929) (lf 3514795)) (node (lf 123705863954589) (lf 1630279) (lf 110016382146554406048989228) (lf 10201194520)) (node (lf 3288719403) (lf 123709085556881) (lf 2089087) (lf 116560312827956)))) (node (node (node (node (lf 22541666230281) (lf 139650460008506) (lf 22541666230281) (lf 22541666230281)) (lf 91882494649641645491191824) (lf 12544200349672429617172) (lf 1024065)) (node (node (lf 29138736029701) (lf 16107044964) (lf 29138736029701) (lf 29138736029701)) (lf 34638576115739) (lf 53332555767837) (lf 3359035)) (node (lf 85837127663780156267462668) (lf 12953575599) (lf 1603340847750348836) (lf 3457393)) (node (lf 55528088969221) (lf 8560262142083443769540) (lf 132507192074417) (lf 117658213859356))) (node (node (node (lf 42334217805837) (lf 819267) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607889) (lf 999917878962077846) (lf 3449251)) (node (lf 10256777031044682629126) (lf 33539064504365) (lf 139103053717709) (lf 3342663)) (node (lf 2080595991) (lf 4362543153) (lf 57731273269289) (lf 3416479)) (node (lf 128105521160329) (lf 6241755205) (lf 1040503) (lf 117659019165736))) (node (node (node (lf 1433745) (lf 14362001487) (lf 1433745) (lf 1433745)) (lf 103366442524820) (lf 5973385289) (lf 3293455)) (node (lf 119307280507029) (lf 95509714830349899919622172) (lf 123710025195679) (lf 3473749)) (node (lf 8191210140627843104918) (lf 581699) (lf 7315742763) (lf 819207)) (node (lf 59926403915789) (lf 647239) (lf 8389615709) (lf 123156845821996))) (node (node (node (lf 14026940553) (lf 14227914836) (lf 14026940553) (lf 14026940553)) (lf 35737953443865) (lf 123709622395033) (lf 3326247)) (node (lf 32437539397651) (lf 103915996946589) (lf 123710025179345) (lf 3457381)) (node (lf 106113677893785) (lf 13826064583) (lf 139104127393965) (lf 123155503644696)) (node (lf 7449468967) (lf 132505178546321) (lf 140203773386943) (lf 12080431156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22c62a0852f1149 0x22c444e8535113d 0x21e4229887a9163 0x114c234877c9167) (w 0x221c22a884e916b 0x114c232884c916f 0x13141dc48b7916e 0x162c30148b98962)) (q (w 0xbe40c383569177 0x6140bb8068917b 0x230639f8692917f 0x1cfc39648c38e5a) (w 0x100411e85ae918b 0x18fe31f8694918f 0x2326200818f0a25 0x17b2465c2f70bdd))) (q (q (w 0x1ca436648cd896a 0x233e00083b10c62 0x234625484b90771 0xc1a469c73f0db5) (w 0x214246ac323065a 0x12fc1dc48d78a5e 0x191c35648d9895a 0x236e39086fe8d5b)) (q (w 0x237e28c88dd8d2e 0x18c600086330c61 0x46c02180ff0caa 0x1cec32c40438242) (w 0x18ce000805b0c5e 0x98232ac7310d55 0x1d1c38248e1851a 0x1252472c6f911c7)))) (q (q (q (w 0xa541a948e78216 0x23ae01581c091d3 0x2bc13048ed847a 0x1442478c28d11df) (w 0x1cfc39e48f38802 0x129c25983b88e7b 0x23de122825091eb 0x1d0247cc6430dc1)) (q (w 0x9142f482510c7e 0x23f61b1841c91f7 0x1a6c2e886470e6d 0x2406255851091ff) (w 0x240e0be818f00d1 0x93a482c1a1049d 0x6240344907832e 0x18ec330490982f2))) (q (q (w 0x98a31dc6bf00b6 0x41415646618162 0x195c39c86489217 0xd62014c05b0052) (w 0xd62324c23b02f2 0x16f2484c2971212 0x62c034490d8e46 0x244647c8698921f)) (q (w 0x19a2489c3230c09 0x144248ac6930e7e 0x191c34d49178b36 0x246e22b884c9233) (w 0x247625d84ab0771 0x1cba48fc8e30e55 0x2e4134472f8e62 0x9aa491c3111243))))) (q (q (q (q (w 0x1d1c3a249258172 0x1c2639887088e8b 0x17c2493c4b50851 0x12dc21449298986) (w 0x9ac0ac80c69257 0x1cec365492d84ce 0x24be02d83b10cb2 0x16ba498c1570219)) (q (w 0xa643d949338476 0x63407b4935852e 0x1cc437e493788fe 0x24e61fd85148dfb) (w 0x16f249dc3fb074d 0xa6c3f6493d880e 0x234c396493f8532 0x9724a1c41d1283))) (q (q (w 0x2304354494585e6 0x252639685d0928f 0x252e3e8823b0fc9 0x252c11682311065) (w 0x25361fd85b09297 0x11344a7c4070839 0xe941e3837492a3 0x15ec2f743a5874e)) (q (w 0x255617b825c92a7 0x255e16e82c51039 0x9724acc31d0559 0x89c0e5495b8532) (w 0x257e39f86fa92bb 0x1bea4b0c22700d1 0xbdc4ad48c5918a 0x1a1e390868692c7)))) (q (q (q (w 0xe9a33ac6470ce9 0x1a5a4b2c3e507ce 0xc7c13249678c82 0x8140a7806892d3) (w 0x25b6190826492d7 0x25be37f87210dbd 0x1324b8c31b00d1 0x1360f581ed07b2)) (q (w 0x94c4b9c8dd0a39 0x25de407806892eb 0x14724bcc3230c05 0x2464129497b8a5e) (w 0x25fe149826a92fb 0x9b23a1c7210e85 0x239428e49818646 0x260e0a7826491cb))) (q (q (w 0x1cca4c2c29911dd 0x162c03449878c82 0x262e180825c9313 0x26361e883cf0bd9) (w 0xccc134498f86ea 0x264e11881ca9323 0x143428a81510321 0x265e1e78374932b)) (q (w 0x2666118857b0b61 0x266e2b084970bd9 0x1f12338c73f0ce1 0xc04131499d8b82) (w 0x268617d85f0933f 0x268e2bd82fb0bdd 0x1f9a4d2c91104a9 0x10724d3c2cb059e)))))) (q (q (q (q (q (w 0xc5c13249a99222 0x26b619380689357 0x26c61aa89af864a 0x1f3a4d9c5550391) (w 0x225a4dac2cb056e 0x14524dbc6270c4a 0x6044dcc3fb08fe 0x130c21449bb897a)) (q (w 0x26fe17e85f0937b 0xfc428a49c18986 0x2716181895a9387 0x12f44e3c3030be1) (w 0x272e25e85f09393 0x17c24e6c32f0555 0x88403449cf85e2 0x25c618c897093a3))) (q (q (w 0x18124e9c0ad1379 0x15540e349d589c2 0xac608382b093af 0x1812321c6430ce5) (w 0x15842f6467389ca 0x276e19482aa93b3 0x2776145830304b9 0xec24efc28b04b9)) (q (w 0xa544aa46cb8d96 0x278e14a825c93c3 0xcae082832b0559 0x2796055830304c5) (w 0x1b724f3c18d06b5 0x20b236ec7410e62 0x16ba4f4c17f0302 0x93a4f5c58b0452)))) (q (q (q (w 0x175c15249ed91ba 0x27c62dd841c93df 0x28423089f384a2 0xe44038838e93eb) (w 0x27e6203843293ef 0x6524fdc55d0a2d 0x42a0c9c19300ba 0xadc127419582aa)) (q (w 0x1b241d849fd848a 0x81c034462d8c5a 0x117c3cb46c98102 0x100428949ff8f3a) (w 0xc9c46480689403 0x1e6c30086050b16 0x100403448c9888e 0x2344287850d029e))) (q (q (w 0x1ea430086050b16 0x1e6c46487930c3e 0x12d44ff414f888e 0x63c289850f07fa) (w 0x1814104832700d2 0x186c3c987a90c02 0x13840a787a70c4a 0xee20a7c4470f36)) (q (w 0x27fe2f688c98af2 0xc740ca88d9092a 0x1092501c79b0c0a 0x139c46c83b9131a) (w 0x1e9c3c987a91406 0x188c313861d0f3a 0x1e6c0a787a108b6 0x12d44ff414f888e))))) (q (q (q (q (w 0x8fc115806893ff 0x63447a85149407 0x27fc3d4861f0f26 0x281626e879b07f6) (w 0x12d428a83f10771 0x186c3c987a9031a 0x1e6c50287a70c4a 0x1e5c22b8767088e)) (q (w 0x1374226879d08aa 0x53c3cf84530f42 0x18943d34a058ba2 0x6341fd8793140f) (w 0x144a504c50f0a1a 0x1e4c505c3fb031a 0x1ea430d861f0f4e 0x1e745028a09096a))) (q (q (w 0x11343d087670f2e 0x1e7c229845708aa 0x53e2e88447029e 0x117c3b38a0b0f2d) (w 0x1e5a502c44708c6 0x6341fd876708d6 0x1e7425a850f0a1a 0x27fa502c447140a)) (q (w 0x27fe3ce879f09b6 0x28143cd845f08aa 0x63446885149413 0x1e5c1fd84470f36) (w 0x115c4ff4a099412 0x2814504876708c6 0x1e4c3d087a70f52 0x185c30a86130c16)))) (q (q (q (w 0x1e6c2e8814f0f56 0x53c2e087a4829f 0x1e9429787a2829f 0x8a4034414f829e) (w 0x281626d843c93ff 0x28260be818f1311 0x1a2505c2f70be1 0xb8412e4a0d8102)) (q (w 0x8e414d8358941f 0xc5c1564a118312 0x28563a386e49427 0x10b250bc0a104ad) (w 0x230c1274a19895a 0x28762728a029437 0xc5c148860506b2 0x1eac3d387a1031a))) (q (q (w 0x182c30d861d0f26 0x146250fc79b0c3e 0x30c1354a218df6 0x243e0bd890e9447) (w 0x289615f8245120d 0x11d4513c61d1135 0xd0432a866a9453 0x99c05c831101a6)) (q (w 0x1bdc336465584d6 0x28ae06987350cdb 0x1b3a516c153021d 0x6f231ac3b10c6a) (w 0x170445441998332 0x270e23f89c28d9f 0x702517c5550b61 0xf6409d40e181c2))))))) (q (q (q (q (q (q (w 0x28c617e817f0be6 0x117c519c53b0ba1 0x25cc4fe4a358b82 0x28e6050841c946f) (w 0x28ee061829304d1 0x118451ec02301b1 0x29060b68a3c947f 0x107a521c0c304d1)) (q (w 0xd944a74a4586ca 0x116622c8a44948f 0x1162524c56d0a31 0x292e0538459893e) (w 0x1482526c0170379 0x110a527c3650a86 0x1d1c3914a518186 0x171c20e893d0db2))) (q (q (w 0x1bec28e4723880e 0x24f631288ac8df7 0x1072366c6cd0761 0x17442d9851d12de) (w 0x1bee37d863d0e5a 0x106a340c7310d01 0x170c20385d11282 0x2956462851894a7)) (q (w 0x1a0a31ec63d1441 0x30c07a46418c82 0x261e4c386829443 0x94252bc157021d) (w 0x2c412f4a5991fe 0x286e50d85d094b7 0x95252ec27b0ba1 0x2bc12f4a5f91ba)))) (q (q (q (w 0xde42914a6185ee 0x299648a80d894c7 0x19ba32cc65900b5 0x1cdc06c86478c8e) (w 0x19ae398866a8cdf 0x1bfa233c4671481 0x16142d646ff8e86 0x1bfc28b47438a46)) (q (w 0x8cc11180689483 0x29a61bc852694cf 0x106a535c19d1145 0x1a0a36ec5e90dba) (w 0x16ec20d468392ce 0x1b6c536c25312cf 0xd9428b4a6f8d26 0x29ce13a825694e3))) (q (q (w 0x106a53ac2c311ed 0x25bc28b4a778b6e 0x101c2258365083a 0x17a437f851894f3) (w 0x5c0e04a7b8b72 0x9f405080d894fb 0x2a0617a825a94ff 0x99a541c31104dd)) (q (w 0x11e42134a85863e 0x12b424a4a87896e 0x260e0a689829513 0x942545c14d04c9) (w 0x942546c245056e 0x33a547c0d9122a 0x22b2067c251122a 0x1b4c1d84a918b62))))) (q (q (q (q (w 0x2a4e488841a8da7 0x3940194a9584a2 0x158454840e580f6 0x2a462ea85e90c36) (w 0x17b24b4c28f12d1 0x250420c4a978af2 0x1936394864c9283 0x235ac7290d69)) (q (w 0x722315c7390c56 0x2a6e11e8a99805e 0x107c00b83630751 0x1bdc33486e114fe) (w 0x28434986990e7e 0x20dc1968604953b 0x1a6453a860b100e 0x101c20d86e10dee))) (q (q (w 0x125c23984f91056 0x2a7e13e80a108c6 0x2a7628981611539 0x174429583fb153e) (w 0x20cc349873f0e5a 0x182c41b84e10c36 0x9f430e882d0b66 0x1b8420d84071056)) (q (w 0x125c05086990dee 0x15cc4174a9f88c6 0x106c2db8aa18bd2 0x1cc437b87410dc2) (w 0x118c05086950d32 0x20ba551c49705b2 0x9f455182570342 0x19ca551c2d90142)))) (q (q (q (w 0x1ec43e5806912e2 0x8ec11f822b07d6 0x26b2552c5b10b52 0x26b630086050b16) (w 0x25c4147823b06b1 0x13ec4d6881f0f96 0x2a941f284010a12 0x2e44fc888c8a13)) (q (w 0x181413484d309c2 0x1f1c4568317051e 0x182c29585091036 0x1cfc372872d0ba2) (w 0x15bc36c86db0e8e 0x65c36e841b0ac2 0x29d42da85b90b76 0xb6424b825104ae))) (q (q (w 0x26b650185b08a13 0x13ec27084e5111a 0xdfc21e4aa587d2 0x2a9e1f283fb0a0a) (w 0xfac03483270c09 0x16c42d4823f0456 0x2a9e2958889154e 0x174429584731539)) (q (w 0x1bdc370841b0b66 0x1cb423180a10d32 0x2a7613e86930e7e 0x14ac5528aa7113d) (w 0x2a761fd8a9c954b 0x2a7442c853b1151 0x1cfc39685b30ba2 0x101c448827d0d26)))))) (q (q (q (q (q (w 0x1a6437b86e10836 0x2a7623184970142 0x2a7427d84e31359 0x2a9443b88ad1122) (w 0x182c29585610ae6 0x101c2e885e90c36 0x1b8420d85b30b6e 0x1cc437b872d0e82)) (q (w 0x1a4c34a86990e7e 0x118c16c84970a12 0x2a52284c27d0142 0x16c24d6c5b50b66) (w 0x13ac2638a030792 0x14f444a4a9d89ce 0x8ec553c7c1154b 0x213a554c52b0b62))) (q (q (w 0x1a444a83ff146a 0x2aa43028325064e 0x17a44438561153a 0x106c29585b7080e) (w 0x1cb43a086e10ba2 0x1a6439f87310dee 0x10442ee86930d2a 0x125c305889b10ca)) (q (w 0x95c0d08892953b 0x187430d8897153a 0x142424b82d9135a 0x118c050827d1546) (w 0x2a762e088948a13 0xa6c551c32304cd 0x13441da84ca9553 0x13462b988928997)))) (q (q (q (w 0x1a5439887410bd2 0xb9440a85d5144a 0x132c0bf82d906aa 0xc8c13d85dd0822) (w 0xa4424b8aa90f82 0x2aae284882d0efe 0x227a136c0c104d9 0x10d2556c5730ade)) (q (w 0xb941564aaf880e 0x2aae30e8aaa9563 0xd62559c32306b1 0x16ba55ac23b063a) (w 0x21a55bc3eb07ca 0x13940344ab98056 0x1caa55dc51307d2 0x26bc3024abd942a))) (q (q (w 0x2b062e08830957f 0x1102561c0c301ed 0x20ac2708ac58186 0x144a563c447089a) (w 0x186c4194ac987fa 0x2b3619886049597 0x134c289840100d2 0x1b643a386e50866)) (q (w 0x30441584070836 0x3dc04580b90186 0x1a2372c82701f2 0x99c567c3310666) (w 0x1812568c2930056 0x12ac0284ad3959e 0x8f455c83d70772 0x1b9428284f915a6))))) (q (q (q (q (w 0x209c5688293092e 0x13f40c58ad28a0b 0x209c0e98acb0a0a 0x2aea282cac1158e) (w 0x89c30284fb09f2 0x6341918a1106b2 0x2582282c2930a0a 0x13941ac89618472)) (q (w 0xa3c3028ad189fa 0x14143b887790646 0x1d9a282caab0a12 0x14f425d8a53014e) (w 0x1df422687830772 0x1de424b84e1091e 0x1da4191860504f6 0x141455585090ee2))) (q (q (w 0x3e409880b695a7 0x13e41038abb00fa 0xd64302860309f6 0xc8c148818d06aa) (w 0x294a05bc4110496 0x12ec29e8793014e 0x209c24b83b91062 0x123c415844d04f6)) (q (w 0x1ecc55dc60509c2 0x141456980b715ab 0x1d045504ad79556 0x175451286950e62) (w 0x125c56b832d100e 0x2dc3d9827b05b2 0x2de2828aab15a6 0x144c3008209121d)))) (q (q (q (w 0x144a282c4e10c0a 0x28760c6847f143a 0x2a864d784e50c0d 0x1edc555c53d10a5) (w 0x1da429e878295a7 0x2b6629d87c495af 0x1f0a569cad30aa6 0x93a56dc1a1032e)) (q (w 0x15cc56eca7b11be 0x154c22f8a1a95bf 0x144c1fe8abe95c3 0xc7c0344ae389c2) (w 0xf241cf4ae58642 0x16fc3674ae7879e 0x2ba6247843c8d9f 0x2bae29a854d10a5))) (q (q (w 0x2bb630d860b1159 0x6342654aef816e 0xf541dc4af182fe 0x288c3df4af38b62) (w 0x2bde18b830e95eb 0x95a57cc27b120d 0x101c226808b1526 0x65c13d889101e6)) (q (w 0x280c3e584e302b6 0x2a4e0c688770476 0x228c56d827b15bd 0xb6429585550f96) (w 0x2bcc1488a9295bf 0xfec289848f15be 0x21dc3c4818d08fe 0x125c30e860b1136)))))))) (q (q (q (q (q (q (q (w 0x30c0794a9385b2 0x22440458a290522 0x226c0c685c3135a 0x1eaa514c60b0c3a) (w 0x29bc1aa80a705ca 0x207c39f8291062e 0x2b842e882450e5a 0x65c13d85531452)) (q (w 0x187444d818d05b2 0x2ae2514c45f0c16 0xc3c03481330802 0x63418b831f0642) (w 0x8ec1ad83590476 0x63451487cb0536 0x226c43b878910b2 0x1774125861d0c16))) (q (q (w 0x4ce54981d3092e 0x106a514c08b01e5 0x182c41b4a6f880e 0x142457781331527) (w 0x105428e40b7816e 0x1a411183568267 0x67450d4415935e 0xa6c1ad45098a92)) (q (w 0x26bc2c5860695bf 0x2b8627e818f1206 0x133a571c47315c5 0x24743c84aef8222) (w 0x2bf618e835695f7 0x1142674aff85c6 0x16b2580c08707ae 0xedc2634b038afa)))) (q (q (q (w 0x124415644c78766 0x2c1e1eb81f0960b 0x2c2622d844d110d 0x1dfa585c19d0fc1) (w 0x1972586c45b08c6 0x123c289465d8e32 0x2bc41fe802d1602 0xedc267471988fe)) (q (w 0x2b8c4094b018766 0xfa41f28512961f 0x2c4e0df83a09623 0xbe403489711215) (w 0x213a58ac2330446 0x280a58bc45f08b6 0x242e18e82e51216 0x2c6616d82c30f21))) (q (q (w 0x242e172890b15f9 0x16b257ec5470ba1 0xaaa58dc23f0802 0x18744164b1d865a) (w 0x2c8630e8896963f 0x5d451380691176 0x104426383570306 0xc8c44d44c78bba)) (q (w 0xbe430e860b098e 0x170445244c7963e 0x131c11a8b20944f 0x1e02263c61b163e) (w 0x9b2590c769033a 0x2b941364b238522 0xc407c4b2580d2 0x209c5678a92964f))))) (q (q (q (q (w 0x131c413891c9653 0x2bee4078afa9657 0xc8c30588771239 0x2cbe30d886e965b) (w 0x2b92596cb2d1179 0x30c21f4b31965e 0x8d4597891c9667 0x19cc4564b2d965a)) (q (w 0x19ce30d80690c16 0x2cbe13e827b0ed1 0x131e2638b2d1655 0x148a595c32d1525) (w 0x1b64382c7470e0a 0x101c1bc85850836 0x208c41586010a76 0x20c427c847f08ea))) (q (q (w 0x1e4c05384970dca 0x2b1c0158ac10526 0x177420884c70996 0x17c02e83351596) (w 0x92c185804d1656 0x13659585dd098e 0x208c3968a351061 0x9443498a9f0e7e)) (q (w 0x2a4a372c24504fa 0x7b2549c90f0662 0x1cc43a085e90ac2 0x1ecc13d82510d2a) (w 0x1b943b88a93009a 0x201c18582450baa 0x132c24b824b1656 0xb6c2ee84111602)))) (q (q (q (w 0x1362638793014e 0x13459482371595 0xc2e1498266809b 0x14ac52946e5809a) (w 0x123c27d882b15e6 0x186c30289d51066 0x118c13e860b106e 0x17742088b010996)) (q (w 0x2a4e24b8793014e 0x13454986e50ee1 0x162c2d646e5898e 0x104455d84ca9527) (w 0x1ecc263804d0bba 0x30c13746e58dca 0x182c3728836953f 0x186c4a58ad48dcb))) (q (q (w 0x134372860b106e 0x104426384cb016e 0x7a42d6404d8bba 0x10041ad8ab90b1e) (w 0x2bb418f83230522 0x10445788b010996 0x23fa372c3230bba 0x154c55dca75135a)) (q (w 0x216413d80a708be 0x2c643e5881f0f56 0x2b9438c86e50c16 0x132c24b8323062e) (w 0xd6420885dd1602 0x17742088af10522 0x17442958a908dcb 0x1cfc398872d0e82)))))) (q (q (q (q (q (w 0x26b453a86930d2a 0x118c050827d0802 0x2bb43c4881f15ca 0x2c6418b83230c16) (w 0x2c042658497062e 0x2c1a34ac5dd0822 0x2c14267871987aa 0x9c4133473185c6)) (q (w 0x26b428488a29523 0x1f2c23180a1048a 0x182c24b8789103e 0x29c55d45099632) (w 0x2c643b3876f15ae 0x259e4b382509577 0x1cfc34d86db8db6 0x1a6e39b872d0d5e))) (q (q (w 0x1812349c6930db5 0x1a6c2e846db891e 0x2aec05089ad158f 0x13843be4abb9632) (w 0x111c22684630a26 0x2bcc2958aba95ab 0x133c1e48b01092e 0x223255dc5dd0822)) (q (w 0x215420d8ae3080e 0x174437b85530dc2 0x9444d6869b0d32 0x1e143e382450142) (w 0xf2456a8abb1036 0xa3c28486db099e 0x132c24b835904e2 0x1cc458c861b1602)))) (q (q (q (w 0x177420886e50d2a 0x1cfc33480d28dc3 0x9f44b486930172 0x1e2448184630142) (w 0x1422349c60502c2 0x1814305878904fa 0x2c6437084fd0d26 0x1b9434a860b0e62)) (q (w 0x104458084cb092e 0xa4413445098bba 0x1b8606282688d27 0x1b9622684630ef9) (w 0x88c1198b310ce5 0x2c040268509046a 0x10442ee84c70996 0x131e30587e8809b))) (q (q (w 0x14f43f144cb8646 0x187448e87de8a13 0x5d403446738fb2 0x8e411383550e63) (w 0xd6457b835a923b 0x2bca55dcaf10522 0x1f9436d84cf0792 0x17443f4861b0a56)) (q (w 0x9f44d6860b0d36 0x2aec3b5869508c6 0x125c20885dd0496 0x1e3405382db0fb2) (w 0xf5c02844cf8ce6 0xa4413346959572 0x1f4426587d11573 0x1eb2265c0b7009a))))) (q (q (q (q (w 0x174430d894b0a12 0x118c13e89ad0d36 0x1e3405382db092e 0x1343e884cf0ce6) (w 0x132c3b544cf816e 0x13605b804d099e 0xaba05bc3630831 0x89403444cb820e)) (q (w 0x1d1c48644cf846e 0x14442d086068ce7 0x11cc286490d89ca 0x2b562708abb87f6) (w 0x99a56bc5530ba1 0x13743024ae38652 0x25ae040896a95e3 0x148234fc7470d3d))) (q (q (w 0x2c063998af791b6 0x2c1e2a4854f113d 0x4da594c3650721 0x18bc0004b2b8116) (w 0x2cb619186088c5f 0x197402d4b3190ee 0x2cd60ce87a28cbb 0x202a59bc4e10a1d)) (q (w 0x1a259cc8190a76 0xfac2c74b3b87fa 0x13b61f484ec8b1f 0x22ca277c3e909dd) (w 0xfac2c648b39612 0x100e1f284028b1b 0x1b22202c3e50809 0xcb430446c987d6)))) (q (q (q (w 0x2fe00880be8c13 0xdea1f7c3dd07dd 0x541be437b802a 0x96007802486fb) (w 0xdb2013c00f004d 0xf8426c436d86ba 0x16261f1858889b3 0x161a1b7c35d06dd)) (q (w 0x4c0d4458787c6 0x2576147895c8353 0x1462584c27713f9 0x6344dc4b3d8a5e) (w 0x2a6e2aa8a9a967f 0x1922558c3171561 0x131451846498536 0x29fe2318a7e9463))) (q (q (w 0x294a014c00f0051 0x2adc5794a53889a 0x28761fd8a1c956f 0x2568c3e915a1) (w 0x18dc00046398c72 0x36322800c8003 0x16a31bc65b00b5 0x197c02d46458cae)) (q (w 0x52633b814880b7 0xec2101c68b0405 0x1bb424643b18da2 0x1236377848c8caf) (w 0x16f232dc7250b79 0x1d1c10145bd8e4e 0x195e3a386568407 0x1c2a32fc7210d89))))))) (q (q (q (q (q (q (w 0x1c8438f46778e42 0x1b1637b86c68d17 0x1a82363c6f70dd5 0x1cfc32d46a18e7e) (w 0x1a2635786888cb7 0x32342c6af0d09 0x1ce435c400d8d5e 0x1ae639c87128d5f)) (q (w 0x1aca322c7390c89 0x1cec31746b38e76 0x1b2e39d86ca8c5f 0x198a35ec7290d79) (w 0x1ca433d46638e52 0x193e37a864e8cf7 0x16a000c6f50001 0x1bd41d8405b8dea))) (q (q (w 0x194635286508763 0x1a3a33fc6a50cfd 0x1a9431c468f8d4a 0xdee1af837a8c73) (w 0xdea1bec35f06f9 0xf7c1be437b87be 0xdfe1f3837e86fb 0x28da1c0c3e70701)) (q (w 0x203c58746a584ee 0x1bae59a878a8da3 0x1bb61ea83d10859 0x2ac2377c2470c61) (w 0x12cc1ed46f5820e 0x21a37bc37107e2 0x1dd2385c02d07fe 0x213a389c46908ca)))) (q (q (q (w 0x1c4e389877f08d6 0x1c7e22a846b0ef9 0x1c7e38f891b0ee9 0x1c863c4846b10b1) (w 0x22d444384570efd 0x212423288648e4b 0xd441368a668e4f 0x1ca618b82e30522)) (q (w 0x16c2117c22f13a1 0x100428a47398802 0x1cfe0cd81bc8e77 0x1f3a121c05d0485) (w 0x1e423a3c2bb05a2 0x1d1e3a3878d0572 0x292245ac5610a31 0x66c28c491b8336))) (q (q (w 0x28de0e6863293a3 0x2ca2087c10f0271 0x15b45274a498a96 0x2bce07d8b2a949f) (w 0x106a587c0a104a1 0xad42f84b298816 0x1f6446487e49657 0x85401d81e6966b)) (q (w 0x8c2a881bc8077 0x15462bd85f2842b 0x24944fc4b4185f6 0x2d0e1b1851c924b) (w 0x117404e849f0835 0x2d1e469841e968b 0x1e825a4ca150ccd 0xee20b9c17302d6))))) (q (q (q (q (w 0x1c0c28e4b4b8fea 0x1b7c46d851c969b 0x2d464af86c2969f 0x14725a9c3910a3a) (w 0x14cc28c4b5592be 0x2d664888b4496af 0x352341c6830379 0x2c2a5adc011001e)) (q (w 0x2ec3194b0b832e 0x209c1dc4633817a 0x2d7e05c826e96bb 0xd6c1aa832114cd) (w 0x73c316865296c3 0x18b60f381e30082 0x23e412985bb1471 0x147438187011232))) (q (q (w 0x2d96144825c96c7 0x15144e84b6785ee 0x102424c841a96d3 0x2dae2b185188933) (w 0x9825b6c52b0b61 0xc845014b6f8116 0x2d8617d8b6096e3 0xd945b9c97304a9)) (q (w 0x2dde0d2851c96eb 0xee25bcc56b0d99 0xda43654b7b8f76 0x2a325b5cb6b0a3a) (w 0x122c20d4b7d8142 0x40424e86570812 0x101c339448b8812 0x18d437884a48caf)))) (q (q (q (w 0x106c1df841c894b 0x6400581bc877f 0xc04181878c8c6b 0x2dfe144825e8de3) (w 0x2e0617b83030f25 0x12920ddc0230375 0x102c32d44a5877e 0x2d9c3b842498492)) (q (w 0x2e0e17b8b7e8cb7 0x2e1600f817101b1 0x158440b819d0a31 0x85c10e87d0970f) (w 0x1f342bf8b4a843b 0x2e2e1228b0e9713 0x27e25c6c3fb0a21 0x15ec44f4b8f8b86))) (q (q (w 0x2e4e2a4889c9723 0x21a44644b958a7a 0x21bc1dc48c9913e 0x2e662bd857f172f) (w 0x2e6e00f816901b1 0x20ca5cec3f50a21 0x14625cfcb5d0af2 0x21741dc4ba18e06)) (q (w 0x2e9643983b89747 0x22825d3c2891545 0x67c0de4ba98a92 0x2d7c06b4bab8032) (w 0x2ebe0b88636975b 0x2a025d8c4dd1749 0x24345014bb38512 0x640cc490d86ae)))))) (q (q (q (q (q (w 0xd6c5b883548333 0x285421a4b718512 0x2ede19189d4976b 0x219c41f875f125d) (w 0x23f604588fc9773 0x106231ac63506dd 0x1e325ddc36106ba 0x212a5dec2f505e6)) (q (w 0x102420c4bbf88d6 0x15dc1d887109783 0xaf416187ec8763 0xdac0cf851c8aef) (w 0x11125e1c95f0e23 0x6e25e2c0b906ee 0x26ba5e3c1ff03f6 0x2f261aa835b0466))) (q (q (w 0x205a5e5c40b0839 0x14525e6c7cf0ae6 0x216444883fb08e6 0x139420a4bcf9136) (w 0x3f40b1811a882b 0x2f462278a6e82c7 0x253a5e9c65f0dbd 0xbe43e6494f889e)) (q (w 0xbe43d04bd58f1e 0xbcc5e44bd78fbe 0x2f662b989d09793 0x2f6e11a82f306b5) (w 0x2f7611a82f906ad 0x13625efc5850a45 0xd6a26cc431017a 0xfe45814be185f2)))) (q (q (q (w 0x2b941ac4237846e 0x2c0e148818d005a 0x135e36684d70c6d 0x1036206840f119d) (w 0x27425f1c28d04d5 0xb041284be58ace 0x26406c4be78136 0x13742874be98032)) (q (w 0x139459d4beb894e 0x24da59dc50f0a2a 0x24de14880c31606 0x2c0e25983f50a29) (w 0xea25f6c3730849 0x18ec1bd4bef87f6 0x2fc631786ba8c77 0x69c31d4bf386f6))) (q (q (w 0x2d8a31dc5250a46 0x26a41294b63833a 0x2d8e13c8b6297eb 0x27d25fbc3630741) (w 0x9724fac8c111a6 0x8f44ff42e985d2 0x140038bf493ff 0x2fd60d28252800b)) (q (w 0x234c129800b1471 0x1406c86691182 0xfcc1ed4005813e 0x102c5f9852697f3) (w 0x1fda5f9c5b3080e 0x24441284bfb84ba 0x2ff65ef86009223 0xdca5ffc98d06e5))))) (q (q (q (q (w 0x17c21e7c429079e 0x5b40694c01896a 0x236640788d89807 0x24b2602cb490869) (w 0x2d240694c078516 0x23642f84b498866 0x302e0a884ee9813 0x1a5a5b1c0a116c5)) (q (w 0x203c4684af795ee 0x303e4b78418981b 0x8242c64c118a2e 0x203c46889a09827) (w 0x305e46986e6982b 0x3066203841b0862 0x306e0c1823906b5 0x149a60ec5850c01))) (q (q (w 0x19dc28e8391035e 0x1b9c374895f0cbe 0x19b449080d2983f 0x308624b85f09243) (w 0x17c2611c09b04ad 0x18e435b4c25895a 0x30821b7c36f184f 0x304c3024c29856a)) (q (w 0x14c460f4c2b8c02 0x2d5e0ce8b56983f 0x17b440b8c2d8ac2 0x119e04d8466985f) (w 0x17b2618c7050df1 0xc042f74c3391b2 0x10a261bc57b186b 0x5c5fb4c39895a)))) (q (q (q (w 0x158c5bc4bf78a3a 0x148c47186c08ac7 0x101c2184b79871e 0x191432980409877) (w 0x194e5ff84248083 0x2d925ffc27d1469 0xd8c28b4c3d85e6 0x31061bf8442987f)) (q (w 0x2d8a5e9cbd30729 0x134c5fe4c4386ca 0x3116469841897fb 0x2d4628b8b51071d) (w 0x109a623c1a10f9d 0x15f41dc4c49815a 0x3136058892a9897 0x233a627c95f0a2d))) (q (q (w 0xd8c2124c518aca 0x31560c3835a98a7 0x28261ac8a090c0d 0x201c3058aa3103d) (w 0x2ffc40c4c578c3e 0x205c1b289f50e5a 0x201a5ffc2710fd6 0x2ffc62b861f0512)) (q (w 0x2acc40f4bff98ae 0x1dbc148818d0c16 0x205430f880717fe 0x167c5504bff8c3a) (w 0x1dba550c23f1406 0x2bec23f8a53013a 0x2e3428984970da2 0x181c138858b1206))))))))) (q (q (q (q (q (q (q (q (w 0x315e1fd880f1412 0x2cf40d3819f0c65 0x238c4af8b8f0a4a 0x1dbc395872d142a) (w 0x1ac13882910ba2 0x162c481806906b2 0x1d54404880d0b0a 0x17044078aa10a56)) (q (w 0x203c625419f889a 0xd640c6876e9897 0x1cb42e88271050a 0x312c3e78bd912be) (w 0x204c226819f0b5a 0x134c27284dd09c2 0x15543d8852b18ae 0x205c1fd88190b82))) (q (q (w 0x207c5508bff1016 0x205430f88070c16 0x186c40d880f0c3a 0x2a864af8bd8833f) (w 0xc8c0cf4bff8e5a 0x182c40f861f100e 0x14f414a87b0833f 0x1fac1918c571412)) (q (w 0x162c4818b8d009a 0x203c1fd85af1032 0x186c40d861d102a 0x182c40f861f100e) (w 0x27542414c57833e 0x1343f583231212 0x162c48185110a26 0x187440a880f0b5e)))) (q (q (q (w 0x187c403861b1036 0x2426208860b103e 0x315c4848401157d 0x206c30e8815101e) (w 0x207c30f88070c36 0xee2484c19f0c16 0x28d255fc80f07ea 0x10c41388a150e56)) (q (w 0x17fc1bc890306b2 0x2afc2d788190b16 0x1374269880f1016 0x204c203844d0b86) (w 0x2ffc2e84abf89c2 0xbc29787b118af 0xf4413883a3102e 0x240c03483590f9e))) (q (q (w 0x162c2ff8c4b0772 0x16bc2d888190702 0x170c2268abf07f6 0x139426e84e11026) (w 0x187440a880f1212 0x187c403861b1036 0x67e0cf860b103e 0x1dbc142809d14a5)) (q (w 0x8ec3d88a1d0da2 0x125c4078a0302fa 0x2876382872a9213 0xa5c4c8c0c11321) (w 0x144c208842f0906 0x2bec484804d0fd6 0x8ec3d888190a7a 0x26bc30385a10a22))))) (q (q (q (q (w 0x280c0be84e5047e 0x182c40f819f101e 0x186c40d861f100e 0x204a484c61d102a) (w 0x8fc4d7890913aa 0x187440a880f033e 0x187c403861b1036 0x14320cfc60b103e)) (q (w 0xdfc1fd851315c2 0x2426270846d087a 0x67c408880f11e9 0x174255fc61d102a) (w 0x316659e8afb918a 0x205c3e7819b050a 0x14ac2aa8c4b0f62 0x280c2c585af0b5a))) (q (q (w 0x139426e890308ae 0x2cfc28685150ede 0x170423c83fb157e 0x67c40889091026) (w 0x187c403860b103e 0x187440a861b1036 0xfb42d74abf901e 0x6bc3e78393046a)) (q (w 0x2cf42ad8bd90a4e 0x187c403861b1036 0x238c59c880b0b82 0x1b14396895f0e56) (w 0x115440b81ab0e6a 0x2424409880b06f2 0x187c403860b103e 0x187440a861b1036)))) (q (q (q (w 0x2ce42e08bdf101e 0x2424409880b06f2 0x187c403860b103e 0x187440a861b1036) (w 0x312e39588e3101e 0xde459c85c117bd 0x207c48488131016 0x206c30f88070c16)) (q (w 0x203c30e88150c36 0x204455f872b11c6 0x2cb44034c5b833e 0x3176305881f0c3e) (w 0x317e31786790351 0x202440b851706ce 0x103c396895f0eaa 0x10c4291852703fe))) (q (q (w 0x1cac4718379142a 0x204c22a85c10ba2 0x3174269880f1212 0x17042e88c4b18b6) (w 0x2afc40584551672 0x67c40889091026 0x187c403860b103e 0x187440a861b1036)) (q (w 0xc8c548419f901e 0x207c30f8807033e 0x201a0cfc8190c16 0x140c54947558646) (w 0x20261ac8a091206 0x162c2d685030c0d 0x298c40c49099206 0x238c30185c30b0a)))))) (q (q (q (q (q (w 0x170c22a85d10e56 0x1dbc04d8a529413 0x1bdc38587eb1022 0x22f402482f30f22) (w 0x15cc1dc80690f9e 0xfec2d688170b16 0xd5c2958a091016 0x1bde40785611212)) (q (w 0x1bdc39c89890b55 0x139426e84e11026 0x1584403880f0c0a 0x8d45e646f78eaa) (w 0x67c2f088070dee 0x186c40d860b103e 0x1bde30f861d102a 0x1ec4142826d0edd))) (q (q (w 0x9c4404823b1406 0x67c2b087550dee 0x205440d8807103e 0x187430d861f0c16) (w 0x1384300419f901e 0xd4c54586c88def 0x2b7a364c32306aa 0x14bc40c475582fe)) (q (w 0x28261fd85ae9013 0x2062545c80f1171 0xa540e14abf8b82 0x60c3984adf8476) (w 0x13142bc85f48e63 0x14860ce85209673 0x17425e6c57b060d 0x7e42924abf957e)))) (q (q (q (w 0x234c4f941fb83f6 0x117c39b872d1232 0x9dc51a80a706ca 0x11c452849f3859a) (w 0x316e2bd88cc9897 0x187c312881d1036 0x2044313881518bb 0x6843e7881913e6)) (q (w 0x185c40f49f39016 0x2054061844109c2 0x11ac3b784470c4e 0x318640584551026) (w 0x109c25a819f1039 0xd8c408876f08f6 0x147404580a70136 0x1cb448c895f04ae))) (q (q (w 0x20546308abf0e6e 0x151c16682770c4e 0x30024f9c9f31016 0x187c62e881d060e) (w 0x25cc12b4c01866e 0x25ce212808b06c6 0x318625a8c5d8852 0x3004631c6271029)) (q (w 0x3da600c1110496 0x1dba632c2930182 0x111c2318bef0062 0x1cb44bd8abf06c6) (w 0x95c34b88c111b6 0x15544cc87cf0342 0x319e1fd852f04ee 0x118c40985050edd))))) (q (q (q (q (w 0x1cb455f8447089a 0x1ec40ce82571182 0x206c40f83fb18ce 0x187c3128617103a) (w 0x20642978627102a 0x27cc6008811014e 0x14164078277059a 0x144c2718a03126d)) (q (w 0x11fc0c6880f07f6 0x184c368881e93e7 0x113440989f31036 0x95c460872d0ba2) (w 0x67413d8549014e 0x17042828807031a 0x1b4463088108da3 0x11fc0ce827b0a92))) (q (q (w 0x1b4640c819f103a 0x206c20a8613103d 0x14544dc850f07fa 0xb6c3e7881d181a) (w 0x203c36882b505ae 0x11fc2828807031a 0x18ac358836c882b 0x29c22d8a6c8c57)) (q (w 0x1cb446987371232 0x27ce15a8c088da3 0x127c408847d18ba 0x67413d8549092e) (w 0x105440a861d103a 0x27cc46c8c5c9803 0x1524223845b1022 0x30ba606c19d04f6)))) (q (q (q (w 0x1b444af881111b2 0x170460685d10e5a 0x187440e8c011032 0x9ec2a48415102a) (w 0xa445514415833a 0x1bea368c505100e 0x29c46cc36508be 0x30060ce827b0a92)) (q (w 0x11ec606c9f318c1 0x18543058815103a 0x9ec2a486d1103e 0x202c6008811033a) (w 0x174220ac7b1082a 0x67a368c1b9130e 0x2d14408419f85b6 0x95c12989f30b76))) (q (q (w 0x1cdc396891911a6 0x20742348abf0136 0x2edc40f4abf833e 0x2d162e185bf1026) (w 0x111c2318c0d1021 0x2afc40a819f103a 0x9ec0ce84150ede 0x17ca600c7b10a92)) (q (w 0x2e1c20d8c0d892e 0xad44f985bb1022 0x234c4af825704a6 0x174439b872d1232) (w 0x2afc40a8b451802 0x1dbc04d819f103a 0x152413d819d082a 0x105628288070f62))))))) (q (q (q (q (q (q (w 0x106c55fc5611819 0x27cc2dd88110a32 0x246412b8253056a 0x1cb44af88d30e6e) (w 0x68460a87ce970f 0x1414403809b170e 0xbec11689e69803 0x15844664c0d8536)) (q (w 0x95c05385191022 0x30343e782d70342 0x257c39b8919082a 0x305628288070e5a) (w 0x27cc4d08c4704ad 0x30042318811096a 0x246460a876f0136 0x202428288070e6e))) (q (q (w 0x67e0cf881c9803 0x11544094c019802 0x111c59d8b371016 0x318259dc80f1206) (w 0x12d44f989a1188e 0x174422384631022 0x67c5a28c011012 0x31824f9c505100e)) (q (w 0x24dc4094c15888e 0x204422f844d1016 0x1f3c15a81a1182a 0x1dbc14d8c0d13ce) (w 0x174420a880f13e6 0x67c5a28c011012 0x2cea405c505100e 0x206c309881f11a2)))) (q (q (q (w 0x1744405823b044e 0x30040cf8b451012 0x10542828807101e 0x8e41138b24833f) (w 0x23ac5724809901e 0x634407880906b2 0x9f43b78271082a 0x67e2828807033e)) (q (w 0x2052404c6491311 0x1462405c19f0c3a 0x9aa468c56d0342 0x1584619493781be) (w 0x1f3c0d0895f167a 0x14144038c0905f6 0x20224c4c80b103a 0xc8c55989790312))) (q (q (w 0x203c138827d0ede 0x254c3e748098476 0x2e1c34d81a1056a 0x262440880a7093e) (w 0x170429785d10e5a 0x206c40f88091032 0x67c40a86150c46 0x201c20a880b103a)) (q (w 0x162c4bb48098a0a 0xc8c50886490c06 0x207c40484690ede 0x205431186151036) (w 0x14144038415033e 0x16d452a85d0833f 0x91c0478252882b 0xbfc3304505833a))))) (q (q (q (q (w 0x202e19183529013 0x294a49cc4791271 0xb243d54977814e 0x52c5064989903e) (w 0x11b425a8bec93e7 0x2846309889a941b 0x1e6c1dc4b258c46 0xb6c16688348f37)) (q (w 0x29c04d877a9677 0x70c03e81c6968b 0x11842a58c4280fb 0x30062518bd0970f) (w 0x302613982790ee1 0x249a606c03501ed 0x74431b492788da 0x54c06341d18d9a))) (q (q (w 0x30be1ba839e982b 0x30ce1d983e507ce 0x310e1f583e90c01 0x1462623c2ff04b5) (w 0xc9445d452d8a5a 0x319e18b835298c3 0xa2634c3ff0b61 0xf441ba4c6b86d6)) (q (w 0x31be196826698db 0x99a638c3d10b61 0x9c44964c73862e 0x31de198826698eb) (w 0x148a1e7c3cf0855 0x1be45a888e30b2a 0x180263cc36514e2 0x29042f44c7b9826)))) (q (q (q (w 0x31f60ad82649483 0x15b40d08a5f0a59 0x31fe363870094bf 0x2862640c42f180d) (w 0x33421b4c8386e6 0x68418287d0990b 0xad43f6879304aa 0x128c04e86dc990f)) (q (w 0xc943984c89880e 0x180a645c35b06a6 0x163c2d74c8d865a 0x9ac0ac8266991f) (w 0x29a62988a689923 0x972649c73d0bd1 0x27422c4c9585d6 0x247648e835288b3))) (q (q (w 0x14b60d0856d0a59 0x325e17e84c50be5 0x1a25e9cbd30831 0x257264ccae50dc2) (w 0x1eba64dc05f0066 0x306c5724c9d84fa 0x158461f4c9f923a 0x328e1b2841c9943)) (q (w 0xee2652c5310a31 0xd9c5bb4ca790ee 0x32a617585f096ef 0x1be237fc6ff0bd1) (w 0x22c07a4cab8ce6 0xe4420e80b9002e 0x285436288f9086a 0xd9428e86f90e02)))))) (q (q (q (q (q (w 0x112c1bc84070a62 0x32b624784ee883b 0xee2657c80f0771 0x2e443f04cb18fb2) (w 0x2ef65de8bd49723 0x2cd25eac2851939 0x11345c74b359732 0x32762988a70971f)) (q (w 0x2f9a13fc27f1709 0x9e42824b85848a 0x10361b0840c8a0b 0x327a315c35d0c55) (w 0xa3c6394be7851e 0x122e2ed848a993f 0x18ca26bc3e109ad 0x171c20e46338022))) (q (q (w 0x321e5c08c86883b 0x233a29bc53718f1 0x9d45be4c7986ba 0x2e1613e8b8496fb) (w 0x2a8a5f9c36117e5 0x12b42f64cb3851e 0x32de0838494996b 0x29c20384491529)) (q (w 0x15f45d24cb9893e 0x32f62c585aa9977 0x16c41d4820d1499 0x2d5c28e856106c6) (w 0x14cc0ce864111b6 0x1cfe2a5873e949b 0x32fe27084750a1d 0x2fa660cafb13a1)))) (q (q (q (w 0x29b232ec65d0cca 0x1cb448c866591a6 0xd945204cc38e6e 0x8fc4d74cc58ae6) (w 0x1c6a663c35b06aa 0x25f439b4cc980b6 0x332e2a38a7092fb 0x1742666c8db1679)) (q (w 0xf1c2134ccf8e5e 0xabe18c82ae99a3 0x2ca2669c31d0555 0x28420d40918122) (w 0x335620a82529653 0x17c2158c2ed0561 0x95a66bc5ef07aa 0x15fc1dc4cd991ba))) (q (q (w 0xac402583b899b7 0x337e462897a99bb 0x3386140827b0fd9 0xbb466e8b1503d5) (w 0xbb466e81f299c7 0x7cc66d8cba99cb 0x2c7430c88ae83e7 0x2c5441a88ab05da)) (q (w 0x7ac1588ce519b6 0xbb40f982ed19ba 0x20da0f9ccdd0562 0x1fe230cc6210c1a) (w 0x152443e45c58b8a 0x1344144b158f7a 0x22740ce87fe99cb 0xac615883b899cf))))) (q (q (q (q (w 0x22b2674c6191065 0x338c30c8ce90c22 0x7ce1768b1d03e6 0x7cc267857d03e1) (w 0xbb466e82b10656 0x21f4050878083e7 0x1ff42a487ae8563 0x2c1e58387c68c33)) (q (w 0xb9460d89711239 0x335c2c085ee99bb 0xfa4300887699c7 0x12c465b4ce987d6) (w 0x33ae18e8606996f 0x33b60c384bd0a21 0x27b60ce89ed16ad 0x6745ab88dd13f9))) (q (q (w 0x117c619884899df 0x1de2619c85d088e 0x21da678c85d08c6 0xfa41f586090c2e) (w 0x33ce17388270c13 0x2174053845f1489 0x1e6c2f88497096a 0x212430a886519da)) (q (w 0x24cc675855510ee 0x1c0447c8609104e 0xecc1f5852f0a32 0x6841db83e507d2) (w 0x18244ef87f48c13 0x2192304c56119e6 0x25e44f388770c2a 0x93c138827d0ef2)))) (q (q (q (w 0xafc28c87031232 0x279e1f582450342 0x203c4f389e30fe9 0x10a423d886493cf) (w 0x21744bc88770c2a 0x2e1404580a70ef2 0x1464381891904aa 0x1e6c3fa82450342)) (q (w 0xad417e82f70bd6 0x24cc11d852b13ce 0xedc1f283b307d6 0x2c224f3c80f0ac2) (w 0x14bc28c87031232 0xcd41334a458342 0x29143fa828b1886 0x21ac2b0806700ca))) (q (q (w 0x19640789e7104e 0x19219acccd0d2d 0x21ac1db88c90c12 0x1f641d9858310de) (w 0x10f443040658f76 0x182c59888268c13 0x203e1f483eb0c3e 0x1941db8b991976)) (q (w 0x257c64e406590de 0x29160c68b1093cf 0x16bc4398b990481 0xf941f588270c3e) (w 0x21bc1db806700c2 0x1432030c0650356 0xfa42238c33096a 0x29e4430406787ca)))))))) (q (q (q (q (q (q (q (w 0x291423f84751092 0x21242648a0a9093 0x22c05780ab10ba 0x1de43fa82f704be) (w 0xecc138828504f6 0x1c9a424c549076e 0x111c033801712ca 0x1cb442485d1037a)) (q (w 0x2cf4381895f0d0a 0x160c0cd886b0b82 0x16bc10682350fb2 0x15841f283b307d6) (w 0x21bc03088690a92 0xfac596406180ca 0x203c439406787d2 0xd9458085d08e4f))) (q (q (w 0x12d4678480f88be 0x111c432850d148a 0xf941f48cc10c2a 0x19c43b88490b7e) (w 0x15841db8727166a 0x21a4030852b00ca 0x1962df8ce880c3 0x209c424c61719d1)) (q (w 0xc5c1aa406180c2 0x21a603088ca90c3 0x1c9a435c0ab1765 0x1c9e13d87f510d2) (w 0x32ba4b2c0ab16fd 0x21a43fa8a2518e6 0x1f6414883b70766 0x1841f585ad046a)))) (q (q (q (w 0x21da434c86f07ca 0x2196432861500ce 0x2464434860b10e5 0x111c2e888770e6e) (w 0x2194522806500ce 0x1442434c7270a56 0x182c43b4a45869a 0x29142f9406780ce)) (q (w 0x29b2522c3e507d2 0x2745b387f5032e 0x291424b84b510ba 0x19c4398ced0f36) (w 0x1cdc396891911a6 0xedc1f483b30ba2 0x21a43bc87270a56 0x16b411a87d900ca))) (q (q (w 0x21bc1f2806107d6 0x111c22b860880cb 0x17ca033c3e707d2 0xece12b8497056a) (w 0x17ba1dbc0b11765 0x19443243e785ce 0x209c434877900ce 0x19e11d85ac80cb)) (q (w 0xfac41380650f76 0x196030886f07ca 0x7021f4c28d04b5 0xbac15540338066) (w 0x12f417885f28c13 0x16a442480648e4f 0xfac1f2806110de 0x1960cb825680c3))))) (q (q (q (q (w 0xf961bc8c1f0861 0x9a1f5c0ab1501 0xc142fa47798c9a 0x1f660ce8cd48f77) (w 0x1fd618b82e70555 0x209e621861310ed 0x10c2424c3170555 0xa541f5485d86f2)) (q (w 0xf3e01883ce87d7 0x145a432c28f04cd 0x2d5439648698ac2 0x21ce1b183a290df) (w 0x17d2030c82700c1 0xbc42f7482785de 0x2916057842890ef 0x1e6a536c3651471))) (q (q (w 0x2a0626184ad097e 0x1ea426084af1749 0x198c05f4b019106 0x36448a8252817f) (w 0x24562b68b688cc7 0x214a2a2c5450a31 0x26aa588c89d170e 0xd8c4ba4b2d8172)) (q (w 0x16d421284290116 0x2cc6178892892eb 0x2d5603081f30f55 0x1e6a5b4c4b1194d) (w 0xb3c3c94b998952 0x2c7259dcb3b0f52 0xb643e84bb3856a 0x22ba4d3c9a7106a)))) (q (q (q (w 0x30ce3f48c1f85b2 0x329a314c6291159 0x32be25c8c438952 0x1840f94ccd8bda) (w 0x22fe03088be83e7 0x25c2034c06100d1 0x1844d8497180c2 0x240e03089029363)) (q (w 0x280a487c061121d 0x1842674a0380c2 0x242e030890a899f 0x26ba570c06115c1) (w 0x18456749af80c2 0x25ae030896a959f 0x1ca2572c06115c9 0x1841dc472980c2))) (q (q (w 0x8be030822e8773 0x2d82533c06114cd 0x1845b84b6180c2 0x2436030890c96e3) (w 0x2f224ffc06113fd 0x1843984bc980c2 0x242603089088e63 0x32625f3c06117cd)) (q (w 0x18448e4c9980c2 0x27ce03089f2923b 0x331a47ac06111e9 0x1846454cc780c2) (w 0x336e0308cda9917 0x33724b0c06112c1 0x18445c4cdd80c2 0x22e64e888a280c3)))))) (q (q (q (q (q (w 0x33a656d8b0b0f59 0xee2675c3051251 0x17b465a8ced897e 0x33ce0118a8e99e3) (w 0x1f0467ac19d1125 0x33e6256865299ef 0x226267dc4bf16b9 0x31ec4ea4cfd93aa)) (q (w 0x11845364cff89c2 0x18b6244862c94db 0x2e8a680c37f0879 0x340e66b85f10962) (w 0x341644d84bd0f55 0x341e43d84bd0f39 0x34264498c9d1129 0x1a2364c6c912f1))) (q (q (w 0x180c2758d0b8b16 0x222a686cacf0c0a 0x2b02687c5c10b86 0x2a7654e8ac18c4e) (w 0x143c688c12d0165 0x11b425a89270be2 0x343c43f8d1389c2 0x92c2e088a70b82)) (q (w 0x187c54e86cf0192 0x289e3128a269a2b 0x12f454a82cd0f49 0x289c1fd850d092e) (w 0x2842e085b30b6a 0x11cc36784e11a2a 0x170468788a7153a 0x187c68a85c11622)))) (q (q (q (w 0x1f142e585c11062 0x139c67645cb8b82 0x1524237860512ea 0x2274673888b0646) (w 0x172c2e185c10496 0x26c0b6866292eb 0x214c67387a50046 0x92c2da846912ea)) (q (w 0x22542e589c10b82 0x1b3c2e088a70b82 0x21fc2e088950c3a 0x154c55546638b82) (w 0x2ca455f851892eb 0x1a6434b88f911b6 0x339c17e85c904a6 0x16cc2da88a7113a))) (q (q (w 0x118c05085c10496 0x225430e86630b96 0x2d6412945c98b82 0x16cc2da8ce70f4a) (w 0x198c2e480a10496 0x17262e088950b82 0x144a331c2c10f51 0x2edc6874a2788e6)) (q (w 0x17242e58aab8d9e 0x172e66885148b93 0x329a2e4c5c91339 0x2afe25f899d895a) (w 0x2c02588c2f10559 0x9ba580c4111502 0x41c1dc4b29865a 0x227c2a3885496b3))))) (q (q (q (q (w 0x237428f4bb795d6 0x33462c28c8c8a3f 0x1e4a68ac2fd17cd 0x207268bc8070582) (w 0x189c4184d19856e 0x223c16188129a37 0x1b3c6598a9c9a3b 0xadc3c84a9d8b92)) (q (w 0x20d268bcd17059a 0xb3c4034d199a32 0xb3e1258d190aee 0xadc40c832d13a9) (w 0x343c54e85c11062 0xf2c28845778d9e 0x346618288bf0b02 0x22925dfc463177d))) (q (q (w 0x344c45388310c42 0x343c2e0824b0192 0x2ada310ca9d0d9e 0xfec4ff850d094e) (w 0xdfc06286210aaa 0x1724236843d0882 0x2a743678d0f09c2 0x188631288a48b93)) (q (w 0x11cc270850d07f6 0x348630f88a69a3f 0x23e45368d1f10a5 0x2c3c4d68699092e) (w 0x172443f80a108c6 0x1b3c2e08831113a 0x16cc2da85771a1e 0x136c6534577953a)))) (q (q (q (w 0x2a7455585768b6b 0x2da43d5457784fa 0x269a2e4c5f119ae 0xb403449a783e6) (w 0x29b6567830a935b 0x1b8254ec4b10771 0x16aa555c069159e 0x2b2268fc5a9010a)) (q (w 0xcc4567837f121e 0x138423a89d5087e 0x130c6244ac98186 0x348e17785ee9893) (w 0x1802692c47113a5 0x30c4d54d2789ce 0x6240bc80689a53 0xc8c1488a429a57))) (q (q (w 0x34be27580689a5b 0x22aa05bc497016d 0x2262698c61f0c4a 0x1b22699c61f0c4e) (w 0x186c4464d358522 0x1f7a69cc88f1a6f 0x189c4434d3b8342 0x34bc3024d3d9056)) (q (w 0xe444fb80249a5f 0x34fe1498a228723 0x1f8c2bd83050bdd 0x2b0419186929a83) (w 0x15dc3c180c30d9e 0x343a560cd0f0b82 0x1b3c2bb87831592 0x15de2e08ac1112a))))))) (q (q (q (q (q (q (w 0x17162bb85c51009 0x95a4dec0b11379 0xae43e64ac1859a 0x1eba4dac9b50fd6) (w 0x18da687c2770502 0x7020b2c16502de 0x67c40b416f92d6 0x127c0538a6e8c6f)) (q (w 0x350e05c8b8e94df 0x1e5a09bc4b1026d 0x185c44d4d4586f2 0x1f7a6a4c6271a8f) (w 0x19ca6a5c81503e6 0x25da6a6c5d7048a 0x18544164d4f893e 0x1f9a6a8cd49106e))) (q (q (w 0x7cc3f14d5383e6 0x230446989669aab 0x355e66b8b6892cf 0x2a726acc2f10be2) (w 0xa3464a4d5b99ae 0x357e0618be29abb 0x303e1b28c0f0a39 0x226a6b0c0df17c5)) (q (w 0x23bc4424d638c4e 0x359e4ff81c89acb 0xa4c64a4d698aaa 0x35b64ff81c09ad7) (w 0x24da6b7c52f1125 0x14b43f44d718526 0x8bc0e04d73915a 0x35de1e0862a9aeb)))) (q (q (q (w 0x23de4038d1711ed 0x20525ecc53317b1 0x12b467d4d1783e6 0x35e61ff83a699f7) (w 0x1e8415b82cb1a95 0x68437d4d4b859a 0x15546bc4d7b86ca 0x10dc1bc884a9af3)) (q (w 0x17c425683b89afb 0x35f64fc8d7c9aff 0x359e4bf80c11acd 0xa4c4ff80c104d5) (w 0x360e2aa83a49b03 0x361613580dd04c1 0x95a6c3c1f3103d 0x7cc3f44d898342))) (q (q (w 0xe6e1cd837e9b17 0x25ea5dac0b91769 0xd9466f4d8d86ca 0xd943ea4cdf946a) (w 0xdac28e4d8f8fc2 0x4de08381369b23 0x33b21becbf106f9 0x12c45a54bf1895a)) (q (w 0x1542676cb390be2 0x257c28d4d93860a 0xbc409b4d9586c6 0x2f2e04b8bca826f) (w 0xdac4d480a917e9 0xc407840a98152 0x2fd629785229353 0x2f2a6cbc54713f5))))) (q (q (q (q (w 0x311a488c0971222 0x2c343bd4c478156 0x28e43b94b0d88d2 0x20e61b0835d1072) (w 0x1992541c0b91505 0x15fc2fa46659182 0x366e54e85f09b33 0x1e8a6cecb050991)) (q (w 0x335c6ce4d9f8342 0x251c5394d9d8be2 0x9d410981970682 0x340e1788d02928f) (w 0x368626284b116b9 0x1b5a16fc6a305bd 0x15fc5ae46518ca2 0x7f60fe85248d47))) (q (q (w 0x1b5e59d89a7059d 0x1024d3c2130e7d 0xa2c12f40418006 0x2cee6488d6c84bf) (w 0x6f2252c4a514ed 0x99a6b6c0230aa6 0xc445484da38516 0x46008865c9523)) (q (w 0x1f2232ec2830f0d 0x17dc6a44da58516 0x5c60b886589a93 0x369e203844d0835) (w 0x70a6d4c53313a1 0x112c42e4dab93fe 0x11d45994dad880e 0xc42aa8d669b5f)))) (q (q (q (w 0x24ee2aa893a9acf 0x128625083690831 0x25426d8c5611679 0x12e42f64db396de) (w 0x2ed65da826a9b6b 0x36de1bc8a470db2 0x1a26dcc3810745 0x2a662aa89ff1532)) (q (w 0x2d326d5c5551b55 0xf40d1801b001a 0x6e0b38bae801b 0x273a5a6cd550f49) (w 0x12f43dd4baf897a 0x355625483b88f77 0x36ee17585f119ae 0x1f526dec4b91b31))) (q (q (w 0x74c2c04dbf99b6 0x193438880269b83 0x112c523416582ca 0x59e0b381708c9b) (w 0x36da0b8c3791769 0x15ec6914a47880e 0x2d365a68818976b 0x311a252c5b70949)) (q (w 0x2e45574c478516 0x370e14582609b6f 0x34a110c22100d1 0x1a26e2c16b013a) (w 0x12e46aa4dc7818a 0x372e12382509b93 0x12e45cc4dcd812e 0x373e146898a9733)))))) (q (q (q (q (q (w 0x32ea6e8c3d306e5 0x13c45864cbb8af6 0x34a61488d28961b 0x35e2534c5c714d1) (w 0x171c6d64d79805e 0x172e25985ca9b5b 0x2442681cb311a05 0x15dc50d4911848e)) (q (w 0x33be1398cee9437 0x1026bec5c71af9 0x14cc660404180da 0x251e16589469ba7) (w 0x3462006c3670019 0x11245374d19897a 0x3e00780408893 0x203a020c5c11ba5))) (q (q (w 0x14c4607480f8a8e 0x3604c800c94df 0x26617882ef0f19 0xe82579caf3054d) (w 0xf0c0904c0f935a 0x2240084dd3883e 0x30c3c34011827e 0xa341334089911e)) (q (w 0x375e2b885169bab 0x24ee018847f1275 0x149a33fc67f0e39 0x235a00ac0150026) (w 0x336c2fa471d8a76 0x336e0a680c691af 0x130626084af0771 0x1eea6eccdd10269)))) (q (q (q (w 0xa4c6b347bb8af6 0x376e1bf8c4a9acf 0x39e07380db04c9 0x37441b983d103dd) (w 0x30fe61f84249bbb 0x1542532ca6504ad 0xc0c49445518602 0x296e1818a5a9bbf)) (q (w 0x1a0c6f0c19d13f9 0x17d2341c19d0a96 0x35e44ca4de387a2 0x8643e3499587f6) (w 0xdc61b883b88433 0x2fc42f84de5884a 0x37a65af8dc49bcf 0x214a6f5c0110235))) (q (q (w 0x14726f6c52f0a8e 0xc44c94def8342 0x37c62bc83b89327 0x76e64e81db1b19) (w 0x2b026f9c5550b5d 0x126c5e04ac1814e 0x145c1e284189783 0x37d61668802878b)) (q (w 0x1f326fbc4a9156d 0x264a6fcc78f0f76 0x21324c9c2990aaa 0x37d2426c44d08be) (w 0x15243ec4df585aa 0x20026fdc5611722 0x179c20f4df99bf2 0x2f0462885169bfb))))) (q (q (q (q (w 0x37fe2558ba498a3 0x7aa700c28b1b55 0xbc043412b8256 0x380e56d8a1683d7) (w 0x76e03781db18d5 0x285c3e781a1102d 0x206c3c887eb0f76 0x228c4ea889298d7)) (q (w 0x1d6c4974e059112 0x124c498475b9076 0x12ec023810e9077 0x7ae4ff81ea821f) (w 0x181430184e51a15 0xf7c61d885e9263 0x22fc25d88f29a17 0x1d6e42f875a9c0f))) (q (q (w 0x4f609e81431691 0x14a4292838906f5 0xe264ed858c8287 0x180a294c0b91651) (w 0x305c6d6458d8b1a 0x51c09e4b298c9a 0x51e1f08d0a827b 0x224a0d8c1b10a49)) (q (w 0x35542f84c1797b2 0x1fe46dd88129a17 0xee26aac9d5111e 0x38263028cd709ce) (w 0x1cb2705c89905d6 0x189c7054b47968e 0x383631387fa9c17 0x18244094e0b9c16)))) (q (q (q (w 0x382a304c88f0ff2 0x182463183110c3e 0x46a304c61f0622 0x35543044e0b893e) (w 0x32da304c3110c3e 0xc4467e4cb789ce 0x33f6313861f111e 0x35563d484bb1131)) (q (w 0x2ce42f886db0771 0x19d46f58dc49673 0x27439b84970c8e 0x15e43d085d10bda) (w 0xee418185c10a7a 0x3824273889500d6 0x181468688630f82 0x27546d189b70c4e))) (q (q (w 0x38226d1c3110626 0x27546d181730606 0x102420d4da38622 0xc444ea8e0c9bd7) (w 0x182667e86091b46 0x36d259cc3031671 0x2bc41dc8da38af2 0x34f619b8d3d1b6b)) (q (w 0x34f4704c6251119 0xc4467e86091a7b 0x2d7c5c7460988c6 0x14f42e8872b142a) (w 0x1cec24181eb0f92 0x2e9445384bb008e 0x10043028af109a6 0x1044498805d030a)))))))))) (q (q (q (q (q (w 0x383e45585c3085e 0xc440648e119a66 0x2d22709c61f089e 0x385630284d316be) (w 0x1ea470bc16b013a 0x113c20383111c26 0x1f22709c61f0b86 0x18947094e199752)) (q (w 0x356c4e34e138c12 0x26da70dc3031ab7 0xc4418189cb1672 0x387666b83b89673) (w 0x2d24395809d029d 0x2a0c4fc833b142a 0x113c203860509a6 0x3872541c3110b86))) (q (q (w 0x2a0a5a4c5f10db6 0x13142f64a839672 0x18944004b398af2 0x20046d18b4a9c3b) (w 0x2a0c1888af10c4a 0x2a0c70686091c26 0x182619c86091c26 0x294a541c4e70929)) (q (w 0x1822709c09d093e 0x189470846099522 0x9d418880c919fa 0x2a4630f84630c12) (w 0x33f40b584071c29 0x15dc1888a910f52 0x118c30480a104ea 0x35bc2e84a918c3e)))) (q (q (q (w 0x15dc336873519fb 0x38445af80d29c23 0x18240508275112a 0x19ca708c31113aa) (w 0xbc458e4e1f8bb2 0x38463138e109c43 0x1742294c52901a5 0x34f2515c0b91456)) (q (w 0xcec7088a910622 0xc4470a4a9188c6 0x2842278577080e 0x182630482751522) (w 0x684548c4151435 0x182619d86089a7b 0xee2708c5790f35 0x15fc2f64e158776))) (q (q (w 0x2ce41dc4e238972 0x1bc10980289c4b 0x79c0d0836e8053 0xc1c088800f0052) (w 0xadc125833703a6 0x17c466b8c42801f 0x48403680108053 0x191c33a8dc50236)) (q (w 0x22ba036c09d02d6 0x182430b861f199a 0xdbe2bc893c80df 0x151c2e888c514e1) (w 0x228c55d8859118b 0x22b42dac5b50ac2 0x1824457836f0c4a 0x1b3c23186170c3e))))) (q (q (w 0x224403780290bd6 0x182430b861f115e 0x1b406c40298506 0x358a036c09d0c8e) (w 0xa630b86090052 0x1be15a82bb0b91 0x46a1b7c7bb1159 0x226a2e4c16b013a)) (w 0x355c4e34caf995e 0x187c30488af0606 0xccd8c2e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,1785062519713071088108514704564229),(6,31435797881070761627820037),(7,8282732621410073788317796374745859938610339406602987090185559538046910468),(8,3173191286739557343248),(10,1612353544764841991),(13,119686534126683053747281926),(18,9740061028098951421956),(19,9740205143287027277828),(20,387356301560635417),(25,7379526388583622705296),(29,742796666782169733297973993489),(32,32644797613786116519206953),(33,25942680000359466098801101315672540797323817566212),(38,995364242830393397),(45,14942214005766452543494),(48,16980353181),(50,93089501971846010809688084),(51,8892402629995650359465),(52,11678236816),(54,39552914014340376713874713016945464397788279447577),(55,9372085469423772082235),(62,127555698237585),(68,1134990127547465752),(72,12544200349672429264915),(76,1139514622123278364),(84,250090487439994155861417541637),(91,12544781373947945590866),(95,1787976333079535634),(103,1217083241523612116457764746854408),(112,6789194545579070529687),(114,109961968525449),(115,104464410419349),(135,4564081964643139339966949778235537),(149,6936768500367770230933),(153,107598235323379625314517013),(155,9335038892430503157908),(158,2393542236974973463357995744436244),(161,886463599936557923090596937737),(163,12618536781614682906703),(164,126940679326662691903455254),(167,206718655463452),(177,703177749821822150881258446868),(178,2182351481458887303723199748881680485768550366542112563206),(179,118477608307068424572575750),(183,860288695240237192),(184,1022594087391321900550137200713),(185,1008892082800304153),(201,1008911880453062808),(202,105015843979419),(204,732891937394506636878170759173),(207,837725059920863261),(212,161631296618535),(216,886400735498763035593912164361),(221,732891938021731961982089986073),(232,65798611401359282513404559324264660998),(237,3969672858456849990580679957162054674584682505),(245,596749970494525567158262571148),(249,12550774941),(253,13208400238713585934383),(254,108203214782563847118512175),(257,124825649438156246720266278),(266,732894658104826098746225098777),(268,8855193795855399624744),(270,864785694038827049),(272,797232253143072912),(279,97318390276254),(283,1085498365838729361),(289,8855234388183685071007),(292,15385134061505196023827),(303,103366241099924),(310,104465953972377),(319,84628054292737532555853841),(343,869298094726307994),(344,954846690597576725),(359,1135012671696379957),(367,119688231222642483413745692),(372,102816686710957),(389,12752068761),(405,103366643671197),(410,1391671665398423588),(438,11953868503918762827780),(439,76776124611435284078248048),(440,119861063262405),(445,179226167279687),(446,30830265051111516765470724),(447,1638599),(448,1753287),(452,131957435891899),(456,54503702640835042062978554688285376516),(461,15637995657),(466,8560262144282467025032),(472,2271899778577775274351287710793772),(473,762647537465166942979297148948),(475,117110941851805),(476,1786060),(479,12544182333624451440660),(482,7221379649562506678158902690422852),(487,7969952799482157629577),(498,19608202276108986186811395246584791081),(499,139104060186811),(500,103366240968852),(501,869294245227503769),(503,12396716473473078755344),(513,1008921229187940496),(514,1080978823225868432),(518,32039744327098153717252100),(522,32644834507274263938359332),(526,4381456082568430915963916080717860),(548,12544222867120810532893),(556,102762421346442267177754649),(563,693275741144415474181533311001),(581,1022641234502095135462077472788),(582,126941712488478997090025498),(588,12544222869320035377172),(592,102762421305909871135793181),(594,3791295484243229327861710183860627337149382676),(608,14832803997),(611,139649520476204),(613,986392784616775837),(615,132503030833310),(616,1008875043323379757),(619,8032096675049588280127517135863814),(620,3903095936958541389244116110274574059726643223),(630,1008928926708973726),(631,1144036915530088606),(642,11363649242107258019859),(644,94565046779945),(655,1391671665263935524),(656,107598382910851808959569961),(660,693323497920292017676451258388),(662,13134590743870720876589),(667,2393604140324573219754021319417926),(674,13134590746619499847716),(680,1139543211641315501),(689,119687825596956837415600194),(699,974901),(707,13503584177088541573166),(708,13503584176538450182190),(710,140203840225454),(711,17047609518),(730,2832522711798044385701373849579286205553090616),(734,1945622117152866354),(738,139652339499127),(740,703177750744186392107418861593),(741,8302007727800557240468),(772,1148464638586249241),(780,98967321649204),(784,16106963009),(788,1144046255203950657),(789,25390246441303524050518020),(790,224506657002034076417916633246078179552722224089792516),(791,1769950938648330244),(792,1787965337157812228),(793,215425143324316050159313223684),(794,441055131074998500295708946842028263940121),(795,102258474131485),(796,1842008532686258180),(797,3991994022093162792972664185696610467493052422),(798,1878060425221546020),(799,3449141),(800,3481897),(801,3514653),(802,14351918195407746891782),(803,3547417),(804,8892199942721033724057),(806,12544240881519320178708),(807,3318025),(808,2760969),(809,1139531666501050568),(810,3732181264166080015189215277162516),(811,15237560108915654041650),(812,14462598659850004201478),(813,1139510221728120856),(814,1134990677303107641),(815,3481929),(816,117110606307485),(817,9297861642865298858037),(818,1032469801304868079467978063892),(821,3449113),(822,3514649),(823,113944505377854945593819144),(824,3416349),(825,1860053724232826930),(826,3547421),(827,3481959),(829,3252519),(831,3006759),(832,3449129),(833,2048704128861775915107948880535560),(834,3547433),(835,3481901),(836,3547437),(837,3481969),(839,3350833),(841,106115624018070),(842,4482927558662444386088048768786577),(845,933434598162037659675272847380),(847,3383611),(848,3416379),(849,9335119974268373672000),(850,31435797858563760620740644),(854,3547457),(855,3187015),(857,3219781),(858,3252549),(860,3187055),(862,3252551),(866,3514697),(867,3514711),(868,140200686092472),(869,14499618272979467206722),(870,14610298737421724516418),(871,2080887),(872,292185284589538910177780351012),(873,15053020595190753755202),(875,138551350501429),(877,140202565394622),(878,2535603290470436162648534027829268),(880,118210252177567),(882,117657945448533),(885,756690502862282780),(886,130306423758996),(887,14647012061241271173124),(888,1139514621720625180),(890,120409476784285),(891,140203706294487),(893,257522056795314166894040481812),(894,3449189),(895,13171538285659498971196),(898,15237542090120239046726),(900,3449191),(901,72845197015620544632070284),(904,13134550210373489074181),(905,123158725328985),(908,995408230208635053),(910,13422633063),(911,117661167190105),(912,1144024266716463193),(913,302088502672506680650905305108),(914,123159664853081),(915,1139540463197839517),(916,869297544030847129),(919,3449209),(920,106114550341789),(924,8892393620598513074321),(925,8892344074404938121361),(926,3416445),(927,732891031327367254858969456648),(929,7261699396540531560561814402818118),(930,3383679),(931,837764099160416317),(938,7121289985950198505625),(941,529870376669163829950157144080),(956,14647039066893768007684),(973,119860458913820),(989,1139543211976794269),(1004,6247249584408998081345936569999380),(1018,16980123835),(1028,117110136479901),(1029,1148524020469530800),(1031,35667296630261778424987684),(1043,1139540462862295213),(1052,12544740816812287483957),(1053,14966554779),(1060,12953551035),(1062,117661166674005),(1070,846786653983331405525146026057),(1072,869298094726381728),(1074,12953567401),(1076,1603411766451937348),(1077,106115020071065),(1079,1697914240901873700),(1081,8560226109437932273733),(1083,139104060137629),(1112,1966185),(1113,123159665344601),(1114,1603411766451937316),(1115,123159665246297),(1116,107603769459204374657343529),(1117,140203907334319),(1118,8301904132362797949085),(1119,123706736386205),(1120,3416373),(1121,3088693),(1122,35667296630263428497875000),(1123,8892402627797767757969),(1124,1139541012483276900),(1125,139104060186805),(1126,139104060448981),(1127,262470492037476332790507159556),(1128,13134590744420476690477),(1129,3416405),(1130,9408699769036628918428),(1131,1139531666635063469),(1132,31435797935129352131084308),(1133,3481957),(1134,2924853),(1135,1391671665465532452),(1136,12147957908),(1137,3383655),(1138,1616849447609204772),(1139,8191345281054069211292),(1140,7121298999747328475305),(1141,828759099802067089),(1142,1085468676608696465),(1143,117110337872025),(1144,14295670937),(1145,8892344075504718184593),(1146,15101305045),(1147,762629099502027143688200036372),(1148,3514709),(1149,2535603290470436036533449065406484),(1150,12544673261168609632338),(1151,1391677163023564856),(1152,8302034752697057673373),(1153,123708011561121),(1154,93091014622876103306788909),(1155,93089501971846011145265193),(1156,631422266524052340429020332193),(1157,9408924951217490362525),(1158,631422266118201452809273442464),(1159,123706736386201),(1160,26599504284292136235868179),(1161,17114579137),(1162,1603343596529229865),(1163,72846599242925462586622112),(1164,3547445),(1165,13134590744420476624937),(1166,7121298999747529744541),(1167,3088743),(1168,1062209984472086137430043992084),(1169,12348547095),(1170,103369946510346358534889557),(1171,1139534415213011092),(1172,139102516641949),(1173,1013428677709635732),(1174,14362804376),(1175,2150158270771006118235229424582662),(1176,1148550411231674512),(1177,8892402627796627103913),(1178,833265447134036008),(1179,119309360898197),(1180,8892344074404737130656),(1181,8892344063958369771673),(1182,139654083887169),(1183,833258850064269364),(1184,13909259411126936551492),(1185,13909241395078958186516),(1186,106115221594285),(1187,160950945412861018827674296340),(1188,1873562323152207928),(1189,797230050293841964),(1190,8892393620598513279152),(1191,12544177830023884120084),(1192,1531271707766587412),(1193,139104395690157),(1194,139101174431925),(1195,1135009364772757533),(1196,1148524020469555354),(1197,103366241099929),(1198,1044941228167471240),(1199,3416421),(1200,106114751733918),(1201,1139516820744904857),(1202,869298094323507353),(1203,1032469801304868081667202785300),(1204,106114617516182),(1205,12819243169),(1206,106115221414038),(1207,2924885),(1208,106115691405456),(1209,36558151411967068325396572690830499876),(1210,13422633001),(1211,31435465902749821683802141),(1212,17114710209),(1213,1603338098971279396),(1214,13909097262296548540436),(1215,11342651542),(1216,140200686059670),(1217,12349350047),(1218,117110136447129),(1219,3088681),(1220,9371783744745506840637),(1221,139100570427565),(1222,16980222149),(1223,16980279493),(1224,140200081875097),(1225,8892235966570518880409),(1226,40047557459940318993382022675451576472),(1227,14832795845),(1228,9335137996364538290345),(1229,16979435613),(1230,9372085521660507684990),(1231,139100369035412),(1232,139102986444973),(1233,139104395731117),(1234,12580949703387970306068),(1235,732891031327407791653662302216),(1236,65289410611503914898604180),(1237,106115422945430),(1238,905319193217540233),(1239,140200686117008),(1240,9408708775686396182672),(1241,8892235968219987648648),(1242,837768498280669245),(1243,16107962433),(1244,8892344074403931488409),(1245,9335137992515777699993),(1246,1139529467276206237),(1247,139102986444957),(1248,139102516682909),(1249,8302025737800751775897),(1250,1139510222869733529),(1251,139102986346653),(1252,139103321890973),(1253,139103321948317),(1254,140200350539951),(1255,139102986395805),(1256,13134568226422339772457),(1257,1139529467276009625),(1258,140202833797310),(1259,1085478023464296584),(1260,16980344941),(1261,12617998511),(1262,139100369002653),(1263,12617949353),(1264,139101174407337),(1265,106115490029737),(1266,139100368904345),(1267,15385071002865149583433),(1268,725165861937872960),(1269,9408924972659376513193),(1270,267426182052009765736313929769),(1271,94905362591999278646181930),(1272,12544182333623511703572),(1273,97318457319579),(1274,1032467685131204872661195202585),(1275,99135754527523827993837585),(1276,103367511432038939215175702),(1277,13134581738870691110980),(1278,11363487115820214427684),(1279,132503030800542),(1280,8892344075504449749137),(1281,132504104607902),(1282,1013430327178879174),(1283,131951864848412),(1284,8892402627797768020144),(1285,139102986444981),(1286,9335065929424987324616),(1287,106115422945461),(1288,139653010038880),(1289,106115490078874),(1290,3383639),(1291,93090424327065744601022489),(1292,1139531116543770772),(1293,31435318207184098948431908),(1294,13909376516813151330374),(1295,842258902493929500),(1296,7969961814927749578888),(1297,14429913241),(1298,11363460092572981370921),(1299,8302034750498034753696),(1300,7969822190145161576469),(1301,373893559013182589467457953812),(1302,119859250946199),(1303,8892393607402762928297),(1304,9334975845334053494932),(1305,13872483024816367542328),(1306,1693410090444988472),(1307,12961311744027297408760744597151334404),(1308,102761941677051505598177305),(1309,118210252054681),(1310,693273021061321334668216442900),(1311,693272114366956623696335413268),(1312,309521886043808464728631050300),(1313,118210252177561),(1314,990910679572979865),(1315,3732255552054745201495362677317652),(1316,812119194395164532798566768648),(1317,102762421346442267177951261),(1318,578520071465022289494125557460854664241193),(1319,107598567364772951415431204),(1320,118761685827737),(1321,3837337146331765342228),(1322,1697916440126726180),(1323,122610177753243),(1324,292185284589556928975141748756),(1325,1139527816062607517),(1326,13872483025366123192361),(1327,279805582444863566835836362772),(1328,9335011874132884627609),(1329,108203214782563847118708809),(1330,1785000614852978234564148115701768),(1331,106114751766686),(1332,13208332683068834390054),(1333,1143983578141761573),(1334,140199075192976),(1335,255046176864330879080394727460),(1336,13134568226422340100169),(1337,93089686457301145810575380),(1338,11363757331797856657428),(1339,12544339963460102823956),(1340,32644834507273716128882708),(1341,309517654655852345188011106340),(1342,101166882299913),(1343,10330559516384881221640),(1344,139103053717532),(1345,1148538865957134490),(1346,12953518255),(1347,8301994210404001357972),(1348,1139532766214004890),(1349,1139532214243139642),(1350,11363487115820214427668),(1351,1785000614852978297614542898888712),(1352,267426484283590772382398586916),(1353,9408924974858399776943),(1354,1866199586675567109017255218135060),(1355,139104395952333),(1356,8892235968219853430942),(1357,1085478023464296593),(1358,139103053643933),(1359,14429962393),(1360,15385147564608570368041),(1361,17114341560),(1362,123152349528105),(1363,123156577460320),(1364,140200685936793),(1365,1148536114828918928),(1366,131949784834093),(1367,103367511405016791560798230),(1368,106115422724250),(1369,1148524020201029792),(1370,77077913200373682660516000),(1371,8892375600152220139696),(1372,12953567385),(1373,8892344075504718635209),(1374,3088727),(1375,1144053408405823614),(1376,93090424349583742737874973),(1377,7969961814928219381896),(1378,122060287959193),(1379,2393581852567609330055356002770964),(1380,140202833797273),(1381,131954281259072),(1382,17114579119),(1383,17114325136),(1384,631417430341140521597363749033),(1385,13423149161),(1386,9408924968811891450057),(1387,13872483016569023561769),(1388,92366023761960),(1389,92362533871653),(1390,2535568626940742411780187318820900),(1391,1085495066498605225),(1392,9408924968811958378657),(1393,12550865071),(1394,12953575568),(1395,8560284664479895593158),(1396,995415928669397190),(1397,13422698601),(1398,17047617661),(1399,9298154428528259072029),(1400,140202833830078),(1401,427431210436071989050428427702855988035605),(1402,828754700681265192),(1403,11400574283493642108964),(1404,11363464594523139973161),(1405,1607849945137348664),(1406,13872483023716855914552),(1407,9408708775136103604384),(1408,121510330073116),(1409,8892344072205713907872),(1410,995415926924345531),(1411,131952670539881),(1412,1387144423317872676),(1413,94561557094437),(1414,116558433886297),(1415,93090424327065744601137177),(1416,1139515171880018074),(1417,576945347975997265131506966697),(1418,116559507693652),(1419,123158724812885),(1420,837755300986986549),(1421,8892402629996791210129),(1422,17114300603),(1423,123158188236864),(1424,756688303839027224),(1425,106115624067225),(1426,17047486577),(1427,65289410679062857581273236),(1428,31133566520765790011596820),(1429,16980344893),(1430,106115422945303),(1431,92369177747509),(1432,139102516633757),(1433,999917878962077849),(1434,1139541012483276844),(1435,9408852908468806017184),(1436,139104395829405),(1437,132503500562568),(1438,1603340847884836900),(1439,8892344074403931758745),(1440,1139543211641413805),(1441,1603389776219381796),(1442,954846687443263509),(1443,13909259411126936436756),(1444,140204712640700),(1445,119860459110452),(1446,56078985691164),(1447,1535784654316535844),(1448,267426484283590783378655854660),(1449,257522056795260124798828969992),(1450,1144017121300168732),(1451,13134568225872584024105),(1452,112162736677019),(1453,10330573028832560971783),(1454,119860459208768),(1455,1556503),(1456,1139516820946264224),(1457,257522056795314166893839196185),(1458,12953551029),(1459,16980123829),(1460,9372085521659903320190),(1461,65305546110558776927524043133746167844),(1462,1085497266528452713),(1463,12349513749),(1464,1085473625686319264),(1465,257522056057331805708234293268),(1466,2109620688360076532596793369985044),(1467,13134550210372683866117),(1468,2393596711475411629306548742307908),(1469,119860459012136),(1470,11363577191111498047513),(1471,106115490029716),(1472,1139514621720789020),(1473,139101174407316),(1474,1387141124380139545),(1475,3726625148993387438105),(1476,9335119974267567374380),(1477,93090424327067394069930009),(1478,8892344075504718520480),(1479,1540282755446382614),(1480,1139541005369638956),(1481,7047266345),(1482,860201),(1483,131956026736752),(1484,1139534415615197212),(1485,693273020434064475570141560849),(1486,8892344075504718553248),(1487,9335119974268373172288),(1488,1945614419632103460),(1489,119860996178004),(1490,138553096503420),(1491,17114341557),(1492,138546787459113),(1493,732891939054749633958316810245),(1494,84631817532119607540916232),(1495,139103321940125),(1496,9408974508407993761916),(1497,17114292285),(1498,139104395681965),(1499,16107765865),(1500,32040223973968166032490512),(1501,1531274456747122755),(1502,869298635421351964),(1503,116561655046169),(1504,12544348970109601751108),(1505,15385052987366054371333),(1506,122060219670551),(1507,89464606297072073175277604),(1508,9408708773487171707040),(1509,12544182333623511719955),(1510,626470506403655686489848053916),(1511,628946385854892998704788848712),(1512,12544200349122673451028),(1513,2109598406346506581414622848909320),(1514,98967321255961),(1515,8265010643660253265948),(1516,13134644787066249257001),(1517,8892199939423304261792),(1518,8892199942721302167709),(1519,13208945181965146710086),(1520,7121271971551957483677),(1521,12147957910),(1522,13134563722822712401961),(1523,106115489931421),(1524,693273020434064477219677478917),(1525,9408852907919050186912),(1526,990910679573168328),(1527,72846340934460285912645768),(1528,16980353237),(1529,7261360160768445546277880891228164),(1530,13208400242012121243718),(1531,7221072671868525058052233806249993),(1532,72846488485888830138253452),(1533,954866487444275252),(1534,108208269226468840554881094),(1535,13909408038711806238761),(1536,102763306745121806009704468),(1537,693275741697817783197606526996),(1538,84931392655893696445202454),(1539,117659892261016),(1540,864774695164485673),(1541,1144036915530088609),(1542,534850550051423522048869318800),(1543,534852968530387177594783252633),(1544,267426484283608802176017252420),(1545,16108085439),(1546,117658147291287),(1547,107602662650053603140935721),(1548,292182262422707962826025648148),(1549,7121289990348245016721),(1550,17114579055),(1551,9372080965823876210733),(1552,16980082781),(1553,93089501971846010205610009),(1554,139102919499964),(1555,1463706163987136516),(1556,16979304509),(1557,17114726622),(1558,13135149190224514818089),(1559,70125667485965818562945222),(1560,13171506753864769265734),(1561,9372080991117005791285),(1562,139104060088493),(1563,139104395632813),(1564,1139531116745236628),(1565,103367511432038939215175750),(1566,12953493677),(1567,107602515485989053500555365),(1568,118761685844118),(1569,9372085523860067811454),(1570,15384998937023700680772),(1571,815246651652546713),(1572,9335025395927688126617),(1573,118211795796121),(1574,1013428677709832349),(1575,1878060425221546052),(1576,266421884743309767549925436181408494066491794254774276),(1577,120960776314949),(1578,8301904131263823216797),(1579,309520676970401379561656131625),(1580,292186494105866033488359522340),(1581,1139543211977121965),(1582,4462664967279476049690038316212260),(1583,19948973304261589440970756),(1584,140203907358895),(1585,123157785092154),(1586,7969754636151153696904),(1587,869298094726381744),(1588,8892393620596902461585),(1589,3434659163717350308850830887111845358912897049),(1590,15906537669),(1591,17114292408),(1592,8892375593004522053808),(1593,12953542840),(1594,14362542137),(1595,17114267823),(1596,262470492037476334439774601220),(1597,140203840487615),(1598,122608298688671),(1599,2924887),(1600,99517144957015),(1601,9335038906727107461268),(1602,6936876266711146414487248933429257),(1603,6247608613620005558655665041539092),(1604,2535603290470288584192343247396889),(1605,9408708775686396313757),(1606,17114710203),(1607,9372031484511957418158),(1608,1507487),(1609,15385147574504645165116),(1610,139100771778741),(1611,1139540461855711389),(1612,968380035106193552),(1613,8560190076241323565208),(1614,13134568225872584286281),(1615,12953542825),(1616,1603411772693086309),(1617,102762421305909871135760404),(1618,13134568225872584187940),(1619,139652608131198),(1620,139102986395829),(1621,1607852145100079154),(1622,1144036915731415198),(1623,1144053408405110880),(1624,119860459044908),(1625,17114341545),(1626,139104060399829),(1627,9408979008708549238941),(1628,240186664894157130813128720413),(1629,1085497816955330684),(1630,9408924974860010389679),(1631,9408852908468738457753),(1632,292186494105857019140131627049),(1633,933434598162037657476048125972),(1634,2535603289261842402441629530554413),(1635,9408924951217557668000),(1636,13540261456164526620678),(1637,1603340847750488137),(1638,6678428466557961625625),(1639,1896080321289060408),(1640,17114292335),(1641,140200686092475),(1642,6247249584408998081345936569958420),(1643,16980222140),(1644,13171245515396144726036),(1645,117658549944471),(1646,869297544769118365),(1647,3800484189480675639332),(1648,105565196329001),(1649,139104328581292),(1650,8154415749262129758261),(1651,98962891939877),(1652,94569274712101),(1653,139102516519069),(1654,9335137972173403299892),(1655,32644797613773472336879657),(1656,16980476117),(1657,14622988718104872805183137945485516820),(1658,1008859096646230053),(1659,1008898681950609445),(1660,1139531116745236680),(1661,1139532216055365696),(1662,113647291716601551623225400),(1663,140203840512215),(1664,122060287959240),(1665,139100771557460),(1666,9372085521654668328988),(1667,9335047913369357680668),(1668,13135090646177802788937),(1669,139103322079420),(1670,140203907539088),(1671,98967321321529),(1672,851279296425296021),(1673,77078356066362034874646680),(1674,139101174309021),(1675,1008901434823671866),(1676,626470204172349419762400739485),(1677,12885737569),(1678,9298122885730224545845),(1679,1085498367919587473),(1680,16912269377),(1681,139104060137645),(1682,1139528917520195737),(1683,140203706245335),(1684,118210453528729),(1685,106114550341785),(1686,140202162528409),(1687,1148536115231572112),(1688,16913399873),(1689,16913268801),(1690,140200686092441),(1691,131955757654102),(1692,138554572980310),(1693,8264916019689566937125),(1694,267426484283590772382398586925),(1695,14429790361),(1696,1139543207412809772),(1697,1540314091997552725),(1698,7379400247656378327068),(1699,139653009899585),(1700,15033425985),(1701,1008859097451700277),(1702,15237582626913455136821),(1703,31435650370190558779318301),(1704,17047486656),(1705,1135009920971669548),(1706,9298154421375527026716),(1708,1144053406123663486),(1709,139100838863005),(1710,139100771754137),(1711,14429888665),(1712,119309159571605),(1713,139653010145345),(1714,9371774751291959394388),(1715,132504641413273),(1716,8892235968219517796488),(1717,1139513522210021529),(1718,89463204128345290686365721),(1719,123152349585504),(1720,119308354265237),(1721,881490083615948128473408380981),(1722,828757450534666376),(1723,32946327961800135745257476),(1724,8892303531561723437201),(1725,2109620689267213677713978904911892),(1726,846815067318801235305653002262),(1727,139102516773052),(1728,132503030800537),(1729,72845750580094885512421512),(1730,101167217713289),(1731,1144009423645032506),(1732,93091014622876103306747924),(1733,1144017120226426924),(1734,13134545706773861965860),(1735,900814489178906668),(1736,13134550210373489033221),(1737,1139543211641249949),(1738,15385471825980966084644),(1739,13134581738870489555012),(1740,1139531665762648237),(1741,139101912662173),(1742,76472823186837904404471964),(1743,702590681948135452),(1744,1139532214645792832),(1745,139104395993293),(1746,1135008823070654504),(1747,1531274456680013844),(1748,13134568225872583958569),(1749,1085478023464296606),(1750,12618036868861838139465),(1751,1013431976379072665),(1752,1603411766384828452),(1753,12544614731965572751428),(1754,1148557009375469758),(1755,103368729025234195102474310),(1756,8560253134884189012104),(1757,139103321940149),(1758,1139534414541717677),(1759,9335119974268909715500),(1760,131957301805101),(1761,12148088980),(1762,693273021504083733080027897878),(1763,118209178165392),(1764,16980386013),(1765,11363464596172608536595),(1766,11363577188362517651475),(1767,139100369035417),(1768,13423386765),(1769,56497950252993928405646996193990123540),(1770,12752167065),(1771,13134644787616005333060),(1772,66498299663731186489049236),(1773,118211795812505),(1774,109964384665773),(1775,139102516584605),(1776,93091014645395750912434217),(1777,1139531665762721980),(1778,990911779286196425),(1779,16980287676),(1780,693303849223254447508401922073),(1781,12544200351321898524692),(1782,13422633061),(1783,13134550210372348321837),(1784,139104396091610),(1785,8892402614602017669289),(1786,1135006066506440733),(1787,76473450466227646744887472),(1788,76472859936167973666258972),(1789,51180409874166416770512478086470377492),(1790,841837009667708115662812979220),(1791,9298172444575498739836),(1792,1085478023262970014),(1793,762621842220434803061346902041),(1794,855753205144617046),(1795,72846082666526405970600081),(1796,131955757334593),(1797,703179261901438377002587602964),(1798,123157382438964),(1799,2843688054826902184551543996218824912047611960),(1800,9335137999113988309020),(1801,31435650370190558779121689),(1802,1785933),(1803,347119585817799361459707794393865635733529),(1804,138549740404841),(1805,16980025501),(1806,131953475461172),(1807,15237542088469494849586),(1808,140204712616093),(1809,139103322087597),(1810,139104395935901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2280359,get4 s2280359 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2280359 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa5b4c4c516d1 0x33363048617199a 0x335c3138c431135 0x187c30488af0be2) (w 0xa7c3394d578c2e 0x1b8c33a85c90542 0x170c04e8bd10db2 0x21ca14fc029080e)) (q (w 0x155406c894f002e 0x216432388d307f6 0x174453c87370e5a 0x10bc45483810a5e) (w 0x22a2150c5c3089e 0xa842e4c7cb0082 0x226c2f688a30ac2 0x22b414f8497093e))) (q (q (w 0xc0440f87e90c4a 0x5ac04e8d5705d6 0x113c30f88af199a 0xa430486170506) (w 0x189c68285ec853f 0x182430b861f115e 0x2ec1c6800e90e7 0x28e41df85d1000a)) (q (w 0x1cb419d8a7f01a6 0x230433688f90d0e 0x2df412286990d2e 0xc1440f87e90626) (w 0x21cc2b08d5705e2 0x22bc43a87650f56 0x28409e88450c3e 0x113c2e1829f100a)))) (q (q (q (w 0x185c1418029080e 0x19a46f440058c12 0xc442f6849712ce 0x284227861f115e) (w 0xa7c40280050506 0x1630486170052 0x1a5c46d8b3d1151 0x1fa445181a1142e)) (q (w 0x22b400285610af6 0xa0c14f88050c4a 0x185c30f8609115e 0x12ec5ce40058672) (w 0x143a014c3b9001f 0x386209ecb8d0906 0x1cac2e8852b118e 0x134c2ff8433142a))) (q (q (w 0x23cc2558028853f 0x43e1da810e8053 0x22fc7038dff11e5 0x34c44ea8331159e) (w 0xa219ccd3309c2 0xcc445f8acf1762 0x2b3c45f810f0677 0x383c1998331065a)) (q (w 0x118c0648d310c4a 0x1ea46998339111e 0x1384014438d8c3e 0x223c5558d33117e) (w 0x1ea46408d3118ee 0x187c3e48da50192 0xd0406581bc8053 0x1cdc0cd86ad0d0a))))) (q (q (q (q (w 0xa7c5d485d11142 0x2b3c19d88bf001e 0x3242c88e0f0662 0x101c1098463000a) (w 0x34c419c888f0b86 0xbfc3f380291a66 0x3e1c6861f0f52 0xee2014c5391235)) (q (w 0x145426e80cb87ea 0x1384513429f8a1e 0x13a4302433987f6 0x383c4ea888e8677) (w 0x1644122881d065a 0x14e651a88a6871b 0xddc304c02f0745 0x134c272843100d2))) (q (q (w 0x369c1b184970a22 0xce44478407129e 0x215c1fd89eb117e 0x118c2e8852b0a72) (w 0x23e439685d11c32 0x1a4434c88c1142a 0x15dc064838d161e 0x200c69884630142)) (q (w 0x3c30f87a91a66 0x29c44cd841e801f 0x37da1c6c54706ca 0x27ac5558ad5047a) (w 0x36e229cc55507f6 0x1e6c5788acf005e 0x125c1b185ed0af2 0x14e43cf8da712a2)))) (q (q (q (w 0x14e61fd828b0aaa 0x1e6a343cb9915a9 0x15e40cd82130c5a 0x17c42f686f10ac2) (w 0x101c6d383bf092e 0x15245e186870f3e 0x36ec3c5879104fe 0x1e8c1c687970a72)) (q (w 0x118c4e487990f2a 0x1e9213fc95f11a6 0x1bc40cd8561167a 0x1e8c5cc85f10bda) (w 0x9fc0458dc30f16 0x257c39b86890c8e 0x3c4e4814f0e5a 0x9fe00789c9140e))) (q (q (w 0x1e8229cce1b001d 0x9fc29c862d8c4e 0x166c45f851084ff 0x137430085398b16) (w 0x12f42f68b391696 0x1bc61bc85368d0f 0x1e3c00786871c39 0x9fe13f8e0d04fe)) (q (w 0x31aa101c1cd0405 0x17b2343c24b16fa 0x180468c84bd0a72 0x272c4ea84e10662) (w 0x23ca29cc4bd0bda 0x36d456784dd030a 0x1e5625e8b390772 0x12962ec85db0949)))))) (q (q (q (q (q (w 0x91423184070ce6 0x2104436881b111a 0x15dc2ee85390f2a 0x23e45d784f10142) (w 0x9fc34386910d32 0x14e6312800f175e 0x17c43c88d9f0131 0x246424b8a1716fa)) (q (w 0x118c0a787370d36 0x14e413f80a1001e 0x137463d8af08133 0xee407d8a828a73) (w 0x225c2528b39054e 0x1774002862710c6 0x1a4434f82450142 0x2df434c88f91072))) (q (q (w 0x9fc00789cf18c6 0x324208809908c6 0x129432b88868f2b 0x20e43ca81470c4e) (w 0x1a4434c8a1511f2 0x273c6318b7d048a 0x3c2ee84110192 0x118c13f80a10aee)) (q (w 0x189400780610132 0x3e14180990c5a 0x76a04cc1a11435 0x2fc0e840bd817a) (w 0x234c20d80910812 0x19ac15281631b8a 0x1aa4355869f0ce2 0xc02140bf8d4e)))) (q (q (q (w 0xd0406c81210422 0x1ab4323867500da 0x10e2dd841b0dc6 0xa920a3c4e111cd) (w 0x74634f806d03ee 0xe8a0fbc4a9028d 0x2e4222427f931e 0x28d439b86471b8a)) (q (w 0x118c56a885706fe 0x1cda316c8a709c2 0x17440e8c72b03a2 0x1410687390a56) (w 0xd0232bc46302d6 0x5ac0028657017e 0x2fe0358463013a 0x2740b580050085))) (q (q (w 0x210c438876308c6 0x7e40a140438c3e 0x191c036834101b2 0x1b8c35e88e30d5a) (w 0x176c53b86cd0db2 0x125c02180bf0bb2 0x2740b580050c5a 0x210c438876308c6)) (q (w 0x229c2e0806b085e 0x215a021c3bb0c3e 0xf5456a88a1118a 0x170423180430ac2) (w 0x374a021c61f114e 0xd04354867111a6 0x5ac00280bf0cae 0x1ce205fc463013a))))) (q (q (q (q (w 0xd040fd820d0a56 0x1b8c47186ad00da 0x16ec20d806d8db2 0x118c04e816b000a) (w 0x1b453b41438b82 0x5ac0028143017e 0x1b62e08463013a 0x1f24239802f17dd)) (q (w 0x174451a853d10ae 0x140e840bf8b82 0x31b405f414382d6 0x50a05fc8a70822) (w 0x50e20d85bb14ee 0x1cb435688d30682 0x1b42cc80bf0e6e 0x10c5d28147092e))) (q (q (w 0xcb42c288a7103a 0x275437b8d0d0666 0x5ac0888005085e 0x21c43b18463013a) (w 0x10e007861f1086 0x385a036cacf1261 0x223c2e1840708c6 0x3c30f88ab0086)) (q (w 0x1aac5d48cce817f 0x8344ff83410f92 0x15540d887c8828f 0x14341a080d90906) (w 0x125c47186ad0c8e 0x1744529872b0e6e 0x16b429585850bfe 0x1420880c90e72)))) (q (q (q (w 0x170c231809d02d6 0x6c6200861f111e 0x1f2442b85550c11 0x1f9c297804114f2) (w 0x15841e8857d1142 0x174429788a083a3 0xd8c4a888d30e5a 0x166403d84830746)) (q (w 0x324300813d0a1a 0x223c2e184630822 0x125c5d8813d8802 0x1740a381b103a2) (w 0x1004002816b0b86 0x274231861f111e 0x4f4283808683a3 0x17fc0178d790072))) (q (q (w 0x16bc3e488570242 0x14ac29e853b0cea 0x7446d38a530dc6 0x229c1c080bf0362) (w 0x1740a38401013a 0x10c44785c300da 0x5ac231861f1156 0x7da021c005001e)) (q (w 0xee44ea832d0666 0x1ec13f40bf9b46 0x23cc30085990906 0x12a426e85ed0a1a) (w 0xe0403684010772 0x2fc6d184110192 0x2fe00781110086 0x3644a781fb0179))))))) (q (q (q (q (q (q (w 0x234c4af83411b8a 0x1cb447186ad0c8e 0x1584020872b0e6e 0x22c42f687e50ba2) (w 0x1425c8e23113e 0x118c007809d02d6 0x2f645285c310da 0x2f461584dd172d)) (q (w 0x10c05f8cff111a 0x19bc2e840438c4a 0x16c4043852b002e 0x132403483c907ae) (w 0x181436d858b09d6 0xf245b640bd8c06 0x1b6c44384c914a6 0x2f624b8411017a))) (q (q (w 0x1744427852b18d1 0x50a05fc5c1146a 0x2fc39688d31b4e 0x2f41968acf102a) (w 0x2740b585ed092e 0xcdc08880c90326 0x218c106800f1a66 0x4fc08c40bd8b82)) (q (w 0x2cf428b81d903b6 0x19d44af8dc501b2 0x174439b872d0c8e 0x224c02082110a5e) (w 0x2f42b0857b0fbe 0x189c43188950b82 0x2740b580050682 0x33f2007c00f1a66)))) (q (q (q (w 0x189c39788950b82 0x118c4db800f0d56 0x28ba007c2830086 0x274600404387fe) (w 0x2fe2c28704817b 0x310a08cc91f0ba1 0xe3209ec5f11b7a 0x174439688d312be)) (q (w 0x14bc2e8413f8a8e 0x2164367813e8287 0x368c62185f0828f 0x6441508bce8327) (w 0x226c064805f00c6 0x17ac64787ab013a 0x228c4e485b10ac2 0x1b3c0a141b19136))) (q (q (w 0xd04355872f1152 0x15540c981b1041a 0x2740a3838307f6 0x272445187ab02d6) (w 0x189c312889b115a 0x22bc2318005066e 0x50e30b800f0c3e 0x15240a3c6cf0ba1)) (q (w 0xd04355872f1146 0xc040b587e90426 0x22b44e481930f56 0x1f2c31386251136) (w 0x22bc23180050286 0x50e30b800f0c3e 0x6c66d185b50bd9 0x101c47c84a50b79))))) (q (q (q (q (w 0x224412286991232 0x2ebc0d8881f0d0e 0x211443a8111097a 0x28430f88af08c6) (w 0x20142bb86271136 0x185c31288ad0286 0x14bc45441b1801e 0x285c460872d0ba2)) (q (w 0x15544cc87e90342 0x228c09f885907f6 0x28430f88af08c6 0x20142bb86271136) (w 0x185c31288ad0286 0x6dc1a041d1801e 0x2a3c34d86ab0ba2 0x2df412284970c7e))) (q (q (w 0xbbc2bd881f0bda 0x7443e589470fd2 0x64c0d887ab02d6 0x189c44d8625115a) (w 0x50c40285770142 0x1430b861f115e 0x1cb2002c463001e 0x151c1b285d113ea)) (q (w 0x12007c57708c6 0x50e5d980058506 0x43c5d284dd1201 0x1b402e81850802) (w 0x50c30f8d331a62 0x1e42087c005056a 0x1ea20c9c2d5057a 0x50c0c9881d0576)))) (q (q (q (w 0x206a087c005021e 0x4446fc87bb056e 0x1fea0c9c9b503a6 0x6c63138815056e) (w 0x43c00282b51ab5 0x140c981b0836f 0x18940db8143021e 0x6c6312881a8327)) (q (w 0x140d882bb140d 0x1d1c08782b512a6 0x43e00281430326 0x43c00282d31b15) (w 0x272445741438c2e 0x358c30b810f0286 0x4f20a1c617021e 0x22bc16887e9056a))) (q (q (w 0x140a187ab05aa 0x18a209ec617021e 0x1fa416a88af186e 0x4f444d800505a2) (w 0x43c30b81430f56 0xaf403788ae827b 0x43c002813d103e 0x1524451406f8c2e)) (q (w 0x50e0d28630827b 0x189c312836f1135 0x6de6c387e88327 0xb2c15b81d18f56) (w 0x140378805059a 0x3292002c617021e 0x17fc479406f8342 0x1f411081c2821f)))))) (q (q (q (q (q (w 0x7661c0899480fb 0x2a220edc46d166d 0x7de26e8af1032a 0x10d20fdc4e71511) (w 0x161a108c35f06c2 0x3132110c3e31992 0x3694130427f88da 0x170408c8a688543)) (q (w 0x6740de411988aa 0xb4e1448266857b 0x170c1bc853b0a4d 0xdbe0c7806c86bf) (w 0x1da21c6c23b1566 0x1dc21ddc2830502 0xeee1dd87b3050a 0xa82252cb1f1069))) (q (q (w 0x34cc25242a18336 0x84c10c44a5876e 0x11ac02088308433 0x1cb2283c5731046) (w 0x115c2e88a871b2a 0x66c41585c30a0e 0x1ecc3b885730a92 0x229a283c835105e)) (q (w 0x215c543836312f6 0x1cb4342895f1ada 0x170c22b85d10e6e 0x223c2a482a10426) (w 0x187c45087c90f0e 0xa2c13880b10a0e 0xedc252827f051a 0xa8630f87e684ff)))) (q (q (q (w 0xedc13f84a58fa2 0x2c41308ddf1012 0x1f440cd87b284ff 0x15cc28c4507905e) (w 0x9f42358a1a8b6b 0x23ca316c5470c53 0x193232bc4dd0952 0x11542e8466b92de)) (q (w 0x19c61da85828cdf 0x1602343c46d0849 0x230c12b46a7876a 0x1c1630588348d7b) (w 0x174239cc46b15f9 0x130c3c9474788d2 0x1e56050809b1052 0x1e661338a9b159d))) (q (q (w 0x1cc241cc4dd0c01 0x93a157c2ed055e 0x210612281a1057e 0x9140cb8b2f1435) (w 0xbec17b876b0eda 0x1932439c769056a 0x30c45ab48bf969e 0x1e4a463c5770a66)) (q (w 0x15242e849019b42 0x247e6bb851c9237 0x1e4a47bcc0911ed 0x91404d880705e2) (w 0x24c615a824f04ae 0x522341c0230d05 0x18cc26b83150206 0xf7c1bd864502ce))))) (q (q (q (q (w 0x1abc35c85870a46 0xdb435886b30d6a 0xd7400f81a70c56 0x2f945d581b90782) (w 0x14b428e8015057a 0x9142bb853313da 0x238c31f82bf0342 0x1a5c46d86410d22)) (q (w 0x84c34180051082 0x79c1e1851a803f 0x4b449541038aea 0xa3c14981d88293) (w 0x145428681511b56 0x59e23c84b507f6 0x152412b88dd0a41 0x6840b387cb04f6))) (q (q (w 0x52415a8561100a 0x136c04585f10a2a 0x143426e87e91146 0xd8c466857b07f6) (w 0x52623c84b5084a 0x36ac1dd84570b91 0x2bc17b82590f12 0x14540a885f10292)) (q (w 0x136c44888a30ac2 0xfec28684dd0fd2 0x11e4466857b096a 0x11e46d183b91872) (w 0x22b431288368293 0x2cc0bd810a82cf 0x59c26e8beb1512 0xc041778ceb05f6)))) (q (q (q (w 0x52446685f10b02 0x379425a8479076a 0x1020b3c479096a 0x20c44178457050a) (w 0x76641587b30ee2 0x1f421e1c5411a79 0x23745ab44d78d46 0x18ce1658d888b93)) (q (w 0x19162bb85c30ff1 0x11e425a81670851 0x200c164878e82cf 0x1a0c58c86628d07) (w 0x1a0e589839e8cc7 0x43e4d7810f1635 0xd62357c5730dfd 0xc8434946b195ca))) (q (q (w 0x318469546b38182 0x3f407f8a368d6b 0x1ae62eb82a713de 0xd6c1a9818912e1) (w 0x1abe3578bd88dff 0xdd2495c5771a99 0x124c52b494787a6 0x28142738d50929f)) (q (w 0x23c6e54995887a 0x266e30e8834811f 0xdf212fc0b104bd 0xdf621984310176) (w 0xee24e4c1f31031 0x23d443f49cb97d6 0x2aec26d8370939f 0xb6c1618b4c93df)))))))) (q (q (q (q (q (q (q (w 0x281645389f585b2 0x222c42983391151 0x289e226845f0c2e 0x28be14988eb14d9) (w 0x238251bcacf04cd 0x18744534a398156 0x15841b1851a94af 0x2a1e30b88a89507)) (q (w 0x2aae45486171061 0x2aee21686ed06e5 0xee2589c5790c41 0x17b41758b1303ee) (w 0x225441884b50be2 0x3484555827f1a36 0x348441841f79062 0x2c664c783a09627))) (q (q (w 0x1b40c586570771 0x2c4c31288a51b46 0x1e0c5558d1b112a 0x20c40fb887f000a) (w 0x2aae144826083ef 0xbdc589c60b114d 0x2e9c4544b1b83ee 0x7da58dc1f71636)) (q (w 0x240a0fbcb1b16ca 0x2c6e1a983550456 0x258258fc4a31b4d 0x2d361ad83550642) (w 0x293a5a7c22b06a5 0x2b8456a466b8cd6 0x15243a34ad58672 0x2db60ab84ec95c3)))) (q (q (q (w 0x214a0ccc2170331 0x15242a387c51276 0x1f8c0d0889c9277 0x132c54f8b6c96fb) (w 0xcb41788b110c0a 0x11c62388428953f 0x48e157812303e1 0x1ac20f8c2c11031)) (q (w 0xb9c6334b118056 0x26ce01889b296db 0x2a6e1478a9b15c9 0xffc02f8555191d) (w 0x185455188a89733 0x2a8e3138831051e 0x2e7612281a10c59 0x18b25d4cb6d1031))) (q (q (w 0x2eae13e8547082a 0x34ba3aac2fd0ea9 0x12b459a4bb1935e 0x300614d86fe97df) (w 0x20c418e84f11b39 0x229a604ca570c4e 0x3026604861d1bce 0x335c1dc84911425)) (q (w 0x20c430788a70be2 0x183e60488a90c4e 0x20c430782e714ad 0x8fc4b8460f8c4e) (w 0x30ae18b83569813 0xee452b8579192d 0x183c31388310dea 0xd54604835a8c1f))))) (q (q (q (q (w 0x1cc44b88b4e9813 0x2d3e1728c090306 0x116c50d82bf1a81 0x189c41889c110fe) (w 0x183c40c8245033a 0x15240fb87ff04f6 0x295c55187c5113a 0x2a8c13d87c494af)) (q (w 0x10aa618c1f70ffe 0x3ec04581fb06e2 0x1c2c01c811d0242 0x31845d88d2b047e) (w 0x222c429887f1152 0x13dc27a87830c2a 0x111c229846508b6 0x1cb42a48a1b15c2))) (q (q (w 0x93c34c88c10c86 0xb0430e88a71862 0x20641228a570f4a 0x189c41885770c1e) (w 0x227455187c5033a 0x93a01cc1f70ffe 0x17c208ec2450586 0x188c45244f585ce)) (q (w 0x17c445340398072 0x7dc4fa87fe89ef 0x25c227bc2b509ee 0x8ce1ad83550466) (w 0x1b32307c4771585 0xbec69a46cd8286 0xa4c0158a3693eb 0x34ac071896894af)))) (q (q (q (w 0x2b0e17e8d349547 0x99a2dac1a10b69 0xbe46454c3195ca 0x31360d08cd49887) (w 0x1e0c0fb827d0ffd 0x2b8c481835898c7 0x1ffc5c58819062e 0x318c01c889503ee)) (q (w 0x31a63c180051062 0x1f8a635c38d1151 0x257c63488d1045a 0x174439b872d1232) (w 0x318c2bb88a51162 0x20c423181f70ffe 0x31a644e8783000a 0x7dc3ff82451751))) (q (q (w 0xe345cc8c309753 0x31a411d8039112a 0x7dc3ff800f10a6 0x1e0c002883118c6) (w 0xc640f84c69913a 0xd6c62a89030f4a 0x7dc3ff823b1636 0x7c615a8039112a)) (q (w 0xd6c0b08a7d14fd 0x1441881f70ffe 0x15b46264a7d8f06 0x191c53e822d0fc6) (w 0x22c42e887371232 0x31a415a81f1114a 0x1ffc0508c630aee 0x14418846303ee)))))) (q (q (q (q (q (w 0x342a0f8c89d0f06 0xe444a82fb1b7a 0x7c60f8887e94fb 0x229253fc18717c1) (w 0x2c6e30d860b18d6 0xd4c1738be1914e 0x225448182270632 0x2ad445443198072)) (q (w 0x2ad630d860b114a 0x2ad445384b509e9 0x7c401c88950632 0x1c7c57585d08633) (w 0x184c45481671a26 0x318c01c88950aee 0x227255ac1f70ffe 0x31364298aeb8e72))) (q (q (w 0x1cb455a88a51272 0xbf43d28b851182 0x22542bb84b50be2 0x1ffc63187830072) (w 0xc6440c81f103ee 0x2f8601c889517c2 0x2c6e01c8b1b1129 0x1e0c2bb81671899)) (q (w 0x22540fb87ff18c6 0x36ac4294c4d8072 0x91444e81a10c5a 0x12d45a087e302fa) (w 0x2c6c4538ab5114a 0x1e945c288c10e5a 0xe444a8be1030e 0x7c43c181f70ffe)))) (q (q (q (w 0x2caa18cc3191032 0x1ffc18c8a05096a 0x7c401c889503ee 0x1e943dd8b7c8633) (w 0xe444a8b8513fa 0x7dc3ff8c630f06 0x2c6e30b8c4c93fb 0x26c3f186331139)) (q (w 0x2ebc2f887a505de 0x1cdc48c89fd1032 0x7dc3ff86211636 0x225425a8c630f06) (w 0x20c40f889fd8072 0xc644188d210632 0x1f8c468889c83e3 0x153c0fb87ff14fa))) (q (q (w 0xc6431288308633 0x229c55a872d12be 0x2ebc3d243198c36 0x289453988190136) (w 0x1e0c01c8895032e 0x29ce0fb87ff18c6 0x2cac5398c5b0fc5 0x225425a8319114a)) (q (w 0x65c6114a738072 0x29f44e087e30f4a 0x7dc3ff8a731062 0x12d45958c630f06) (w 0x1a1a539c039112a 0x214c22b888b13de 0x22742a487390ba2 0x12d453988c10e5a))))) (q (q (q (q (w 0x1e0c01c88950aee 0x22940fb87ff18c6 0x222a4f7c7c50632 0x182c22b88a915aa) (w 0x15dc39c85d110a6 0x318c3c18039112a 0x1e92539c1f70ffe 0x47404d8819169e)) (q (w 0x29cc39b891904ae 0x187c67385491062 0x22946318783113a 0x281445387c50632) (w 0x7dc3ff81f113de 0x1f8c11a8a7e940b 0x318c5a78819144a 0x7c43e281f70ffe))) (q (q (w 0x259a539c039112a 0x285a4b3c2db0946 0x318c67386651852 0x1ffc05081f10f8a) (w 0x281443f846303ee 0x1cdc48c872d0f06 0x29cc30d88a494ff 0x29fc45389670f4a)) (q (w 0x318c39b872d1232 0x118c0fb87ff0142 0x281443f80051062 0x2e4c2e84a738f06) (w 0x281443f846314e6 0x1e0c2bb81f10f8a 0x7c60fb87ff18c6 0x1524502c28f0f89)))) (q (q (q (w 0x1441881f1113a 0x15dc460872d0ba2 0x1ffc631878308c6 0x372444a4a7383ee) (w 0x23443f14a7f8072 0x2ad60fb87ff05f6 0x158466a819d1409 0x1cb44af8ab50be6)) (q (w 0x15dc45288b10ba2 0x1ffc05081f118c6 0x14418846303ee 0x2ad644e8a730f06) (w 0x1f142b0854919a9 0x285c15a828f0be6 0x2ad45a087e30342 0x2840f88c63113a))) (q (q (w 0x20c423181f70ffe 0x29fc5398783000a 0x234c6fe88c494e7 0x1ce400783650e5a) (w 0x29fe23180a10aee 0x1cdc48c8a751391 0x229c39689670f4a 0x318c050846314e6)) (q (w 0x27263c181f70ffe 0x1f8c0d082d9142d 0x1ffc39b89191392 0x229c631878303ee) (w 0x2e324e4c89d14e6 0x240c50483570bfe 0xfec3e289eb0476 0x14ac45885491152))))))) (q (q (q (q (q (q (w 0x15dc4e485d10c16 0x20c42318039112a 0x29fc4298005009a 0x318c53988a7113a) (w 0x240e0fb87ff0f06 0x1a41dc83d903d5 0x1f144f584dd09ca 0x22a44a683fb171a)) (q (w 0x182c29588b10a92 0xe444a85770ba2 0x29fc429804d08c6 0x318c53988a7113a) (w 0xd241a581f70ffe 0x1441881f11206 0xb9440c41eb8f06 0x24644b38a750f4a))) (q (q (w 0x240c0f587370e5a 0x7dc3ff80a118c6 0x1e0c002883108c6 0x28120f5ca73114e) (w 0x15dc57543d9832e 0x7dc3ff8c630f06 0x2bc444a490390a6 0x32c288494d8072)) (q (w 0xda065c039112a 0x95a01bc087037e 0x1e943f1809b07b2 0x1a401b80470092) (w 0xfd42d885ad0b16 0x7dc3ff8c630f06 0x7ac43f893903e2 0x13941dc8039112a)))) (q (q (q (w 0xd2415a894d0196 0x7c401c8895121a 0x23043968902806f 0x7ac43f8939006e) (w 0x181a01bc039112a 0x6845d540cb922e 0x1ffc2be889d0fc6 0xee42b0878303ee)) (q (w 0xad401b80cb09ba 0x76c48688530e3e 0x22540f5887f1272 0x7ac4e740378072) (w 0xda065c039112a 0xe444a80cb06de 0x8242c740378646 0x22a44f78b128197))) (q (q (w 0xa3c0f5887f006e 0xc64502403783e2 0x21fc0f88037114a 0x187c418403783d6) (w 0x27f441841bf806e 0x21fc0df88a7006e 0x162c37b403783d6 0x1134487888b037f)) (q (w 0xdc01c8895144e 0x7c61128cbc83d7 0x16a411883fb15a5 0x144a18cc52b0b56) (w 0x168456984e508fe 0xe444a8231099e 0x24ec44e4349806e 0xd242d883fb06fe))))) (q (q (q (q (w 0x14ac0f8890f0632 0x1ffc2bb81eb0ba2 0x15ec466887f006e 0x1cb40fb8039112a) (w 0x21fc0538a8d1182 0x1eec2bd87a5119a 0x22543f181f70ffe 0x188430b88a90072)) (q (w 0xd2629c83b88633 0xdbe0fb82770ffd 0x162c2cd890f0a21 0xf6625484dd1072) (w 0x22542bc83b9150e 0x14e631080370072 0x286c22f88cd10fd 0x91401c88950a8e))) (q (q (w 0xc6444e81a1056e 0x7dc3ff881906de 0xc1c6e485f28def 0x74c19b80371376) (w 0x7dc40c836f0632 0xe444a86f710a6 0x203a18cc5390c42 0x26ec44e88530342)) (q (w 0x22540fb87ff0aee 0x1c9c2b080370072 0x35ea29cc039112a 0x270c44e88531bda) (w 0x62c32b83b90972 0x1e94053803700da 0x1ffc01c88950a72 0xc641b781eb03ee)))) (q (q (q (w 0x188443f86171152 0x368c1ec83b880db 0x229401b8039112a 0xe444a88cd0c4a) (w 0xd22036ca8700da 0x185c4548cd712a6 0xc6403687e305de 0x1b66908039112a)) (q (w 0x241a0f5c18b1401 0xc662b988df14f6 0x24ec42983390701 0xdc01c88950a8e) (w 0xf66148886086df 0x1bfc1aa823912e1 0x206211cc29b05ce 0x8b418d87e3057e))) (q (q (w 0x1ffc1ad835512c2 0xe444a818d03ee 0x1b4418829b056a 0x9ec50d431b806e) (w 0x188614883588a73 0x9b232bc4e50a1d 0x95a37bc961068a 0x1cdc24b891909ee)) (q (w 0x9ec0cb8ad714a6 0x1ffc2bb87c515a6 0x13de225838303ee 0x182c45488f5166d) (w 0x32fc4544727914e 0x7dc3ff860b009a 0xdc0368831031a 0x2b5a3c1c039112a)))))) (q (q (q (q (q (w 0x2b2445447bb88be 0xe444a88a50c26 0x7ac4d74819806e 0x20c445484e113aa) (w 0xe444a847500da 0x7ac5724839806e 0x225401b806d1062 0x2b9441841eb8072)) (q (w 0x144385486180da 0x14434a855a80a3 0x145464784b9097a 0x280c430805f0802) (w 0x20c40c681eb09c6 0x225423a81d300da 0x20e42fb80370072 0x1463c188a71032))) (q (q (w 0x6342718a030c41 0x225401b806d1062 0xdfc6d741eb8072 0x1440f5851307f6) (w 0x1b4418818d1032 0xdc01c889508ea 0x28344dc88a480a3 0x1a1c45483c70c26)) (q (w 0x63425a8cbf0a2a 0x225423a806d1062 0x21fc39380370072 0x20c40c6847500a2) (w 0xe444a803700da 0x2fac58183b880a3 0x186c45488a503d7 0x20c40c688a70c16)))) (q (q (q (w 0xe444a847b00da 0x2cfc3294687806e 0xdc23d806d1062 0x1c2e01c8895096a) (w 0x2a4404282711565 0x214c1e58455080a 0x184c45481670bda 0x1c2c45288b10ada)) (q (w 0x1a1c25a85151656 0x1b4418818d08f6 0x68401c8895006e 0x10160fb87ff113a) (w 0x20c40c689c30691 0x229430988a900da 0xd2601c8895006e 0x2d3448988d515a1))) (q (q (w 0x294c138827b0f8a 0x214c1a48497097a 0x22c430988a90cd6 0x1b4418818d114a) (w 0x74c01c8895006e 0x7dc3ff889d0342 0x144445840510fe 0x95411d8ba88693)) (q (w 0x9ec16b89190f8a 0x294c3d286e304e2 0x20c424b84bd1b4e 0x7dc3ff81a100da) (w 0x24ec445840510fe 0xdc02883810692 0x1a1e01c8895113a 0x8ec48c8ba904a9))))) (q (q (q (q (w 0x13dc371829b0636 0x1a1c59f88530c9a 0xdc01c88950692 0x22740d0806d1062) (w 0x101443f81f70ffe 0xe3218dc0511116 0x214c54884f704e2 0x22a44528b3f06de)) (q (w 0x15cc305861b009a 0x113418d88a705b2 0x144445840510fe 0xdc0368831031a) (w 0x22740d08039112a 0x22a2028c1f70ffe 0x11ec2e5860b1396 0xdc0368831031a))) (q (q (w 0x1440458039112a 0x249c202888a8637 0xe444a831b114e 0x26fa18dc0510116) (w 0x1b44188349897a 0x29c3d28039112a 0x1ffc028831b10fe 0xe343e2440583ee)) (q (w 0x9c413d88a9114a 0x214c407860b0c36 0x7dc3ff857708fe 0x20c401b8039112a) (w 0x9c41ac44f780da 0xdbc50189af1522 0x22a445286570e76 0x182c30d804d089a)))) (q (q (q (w 0x20c40c681f70ffe 0xe444a803700da 0x229c16c857309ee 0x1ffc0d0888b080a) (w 0xc6c43f889d03ee 0xc6c3c1887e86df 0xd24453436f86de 0x2254036883106de)) (q (w 0x21fc05387a50072 0x7dc3ff80510636 0x63423d81ea80a3 0x225401b806d1062) (w 0x229430588a90072 0x63414f41eb8c36 0x225401b806d1062 0x229430588a90072))) (q (q (w 0x2b4c529429f8c36 0x1e9414d80a70946 0x7dc3ff88bd06b2 0x2cfc02887e3046a) (w 0x32fc445861b114a 0xdc0368831031a 0xe444a860b1152 0xd620f5c1eb10fe)) (q (w 0x124087808701da 0x23cc26e83b90afa 0x225401b818d0802 0x8d430588a90072) (w 0x1443f1861b114a 0x12614f806d1062 0x26bc1ac827103d5 0x225401b818d0092))))))))) (q (q (q (q (q (q (q (q (w 0x8d430588a90072 0x1443f1861b114a 0x273a01bc06d1062 0x7dc3ff8037009a) (w 0xde0368039112a 0x1f8c01b8a7d114d 0xde036883100a2 0x286a01cc49b1bd5)) (q (w 0x23742964049832e 0xb844ac4051920a 0x16e42dd86dc80db 0x43e53b85e881db) (w 0x1a6431f88f90e82 0x29c16d80ed04aa 0xc9430340ed8946 0x134c2fe41eb8b16))) (q (q (w 0x15541ff860883ef 0xc6e04d8c02853f 0x2f0c01c8091119d 0x154c314403991a6) (w 0x24615f8245032e 0x1921a4c2bf1739 0x118c2e8406585ae 0x101616286b886df)) (q (w 0x2a5224dc4551465 0x29c251844d080e 0x172e14b8a6089ef 0x18261e883d50849) (w 0x8cc37f817914cd 0x1f944a58c428c53 0x31fc64e463f866e 0x195e1bc85c7155e)))) (q (q (q (w 0xda343c0af08e1 0xb0412a46b994de 0xbec69d8b728e17 0x3040344727856a) (w 0x1e0e3fa88148e77 0x34d23d2cd291165 0xad469a47c585ce 0x1f1440a8245049e)) (q (w 0x22ca3e2c27b1232 0x1f1439b85d11a5a 0x15dc44c86131136 0x33d42a7827b0efe) (w 0x1f8e54e85f28f8b 0x2d023ffc2fd192e 0x19433287df092e 0x24643968cf5014e))) (q (q (w 0x22d43ff48198e6e 0x9ec67a88190f42 0x1f8a3ffc72d12be 0x105c51885210ac2) (w 0x224c0d58aa70116 0x34a440a452185fa 0x1e823f1c253048a 0x22cc3f180a70a42)) (q (w 0x1cb448c895f0ffe 0x33d413d887b0e6e 0x6ac3bf8aa71126 0x14843d285d08a43) (w 0x9ec2bb81ab154e 0x104c49547a58efe 0x1e9440a803712f6 0x1f8c348869711b6))))) (q (q (q (q (w 0x224c44d87a1014e 0x1744459887b19ea 0x1dfc553827b0a42 0x2b92290c5770356) (w 0x1e961aa835b047e 0xbf44f487e38522 0x14863bf83370a42 0x8fc3ffc2911565)) (q (w 0x20c66308d2b1762 0x174440c8ac30f41 0x148441888b3154e 0x6ac13d87c5112e) (w 0x1dfc43d85771132 0x1f1616b8d888a43 0x25745cc8d2b0d61 0x20e611d829b0062))) (q (q (w 0x20e4427853b006d 0xb9c60048398a56 0xd4c18f8d2a90a7 0xd9439348618fc6) (w 0x2b945cc884f1126 0x9143aa87a1014e 0x8ec4308853102a 0x38413247278536)) (q (w 0x2aa441c872706b2 0x1c9e14d887b0476 0xa6c69580e112d1 0xd641918a1081c3) (w 0xa6c393889701c2 0x9b6190826c8e4f 0x1f0414d872712c2 0x148644c877f0a42)))) (q (q (q (w 0x244a393c2450f05 0x25841908b2518fa 0x1a623c1c28f112e 0xad40b08b0f1242) (w 0x118c050835306b2 0xc8c3c1828f04fa 0x21ec44c8727164a 0xda3c1c8970a42)) (q (w 0x25c415648398a5e 0x222e6b7803690ff 0x2e14460872d06de 0xa3c3d08b6d102a) (w 0x22643c1823b1a2a 0x148413e887b0aee 0x21ec553836e8f07 0xee418b84ca912b))) (q (q (w 0x9142f988150af2 0x1e84129849705fa 0x1cb440c89190cca 0x15dc67a88950e6e) (w 0x9f443d84630142 0x1f6444944cb8f82 0xecc33248198ac2 0xece39b89190e5a)) (q (w 0xeca44ac78319ed 0x1cdc48c88951032 0x132c44b854f06de 0x118c05085771132) (w 0x1f04290827d10f6 0x347c56744cb8f06 0x1de415e45218c06 0x16b42c3820d0e2e)))))) (q (q (q (q (q (w 0x148c2c28bc70aba 0x15841b183a106ee 0xdc59e897b0e22 0x15dc03583ff005a) (w 0x236c32088970efe 0x238c449855d9a1a 0x111c00286910d2e 0x2a942e88b1708be)) (q (w 0x9dc6a4889b112e 0x1e823bcc577105a 0x2a345608815153e 0x2a942e888b30ef2) (w 0x226c002877f04ee 0x21ec2bb882d1a92 0x20523bcc82d0c4a 0x246454682571766))) (q (q (w 0x9dc44c87790e6e 0x132c4168d491136 0x25ec01b477999ea 0x1a5c20b88db0f07) (w 0x2a9c0ce8de11436 0x9dc12282b71126 0x105e43d81ab105a 0xb2c65b88b31521)) (q (w 0x15ec2bc87df0772 0x67443b8561136e 0x226c13b8893154e 0x20540d5882d1a92) (w 0x1de405387a1082e 0x105e44c84cb10f6 0x1de6182857f1b35 0x236c40ccb3d006d)))) (q (q (q (w 0x68442088778d2e 0x22762b08277112b 0x1de644e87790fbd 0x224c3bc8e211029) (w 0x20b46a4889b1132 0x21ec05387a10996 0x1e8403085ec8ef3 0x22643bc887b014e)) (q (w 0x22764db882c8ef3 0x91440a832d1475 0x9dc34d8cfc914b 0x125c2bb882d006e) (w 0x2b9c71284c8914f 0x14bc2918377132a 0x1a442c288e31126 0x22942aa82510a42))) (q (q (w 0x229c22388b3162e 0xdc002877f0bda 0x226c44e8277056a 0x21ec2bb882d1a92) (w 0x352c416489d8bde 0x15ec4db48a78996 0x22d60d088189153 0x236c45487df1126)) (q (w 0x9dc45282510d2e 0x352444d80050efe 0x2a42452c56110f6 0x224c0d088a99072) (w 0x158413b857b0fbe 0x229c45288b3136e 0x105c3e08779113a 0x105e44c84cb105a))))) (q (q (q (q (w 0x132e5c288c30e71 0x31723bcc57b19e1 0x17b42b08a91088e 0x224c0d0852f17e2) (w 0x1de43ef82cb04ee 0x105c44c89b7006e 0x227604d8cf28ef3 0x1512452cd170f41)) (q (w 0xb04127454592be 0x268441648a7848a 0x105c44c877917e2 0x72c4b68960917b) (w 0x11f406f80e90aae 0x2a5c14d8425085a 0x3a65f883b9105a 0x16142ca8067112d))) (q (q (w 0x1b141bc8523071e 0x1c0444388b711c6 0xdc4bd8d3f0df2 0x684427854706c6) (w 0xdc41e883c71126 0x20b42bb80e90772 0xb9c6f340678fbe 0xee41e8842481d3)) (q (w 0x17442238cf117e2 0x9ec460872d0a9e 0x20522cac5770f82 0x1654074ca2501d2) (w 0x19c3e0827b0fbe 0x2a9c2e84595905a 0x40470a892e91ab 0x7340e787a101fa)))) (q (q (q (w 0x1f8c15382a505fa 0x1ac2eb8245057e 0x2b9444d88151a56 0xc441918317063e) (w 0x3a4348869f1572 0x1f0413d8595112e 0x1d7441e886300ce 0x1de44168899082e)) (q (w 0x3792033c8bd0fbe 0xe642d540fd97e2 0x3f438941cd8b5a 0x1cb446a8399888e) (w 0x9f42bb80e91182 0x3a641681ab0efe 0x15dc1cc888b0ba1 0x224a1ccc77f04fa))) (q (q (w 0x246464f88151082 0x1dfc13e83990e6e 0xd5411389f28733 0xb9c5b683171426) (w 0xe643e04595851e 0x19c3ef882d01d2 0x22f43bc84171132 0x3a60ca860480cf)) (q (w 0x2a4428d844718a5 0x224c44a88148733 0x17c42f682e70ac2 0xcec034488b895a) (w 0x222c3ef433b935e 0x1ac202488b905a 0x2a8c1ac831115ca 0x95404580a31872))))))) (q (q (q (q (q (q (w 0x1be4381869f1232 0x1e8440a8037167a 0x165444d82b50ac2 0x17c42f689c10e4e) (w 0x218c44b823b1552 0x684256875d107a 0x16042f647278fbe 0x1f0444987270b22)) (q (w 0x9c413e827b0efe 0x19c1da84ad1116 0x105c3bc882d117a 0x27843fd40679132) (w 0x3a220bc89900ce 0x15e41dc81fb09ce 0x226444b8bf10bda 0x1dfc002887b180e))) (q (q (w 0xc0c1758417105a 0x226403387fb04ba 0xa2c20b882d1a8e 0xda0fdc0670ff6) (w 0x189441647278b82 0x26da0fdc1fb082e 0x352444d8a2f1b02 0x7ec20b8779905a)) (q (w 0x1dfc002887a83f7 0x1fec44c89e504fe 0x2fc444c441780ce 0x22566d480369117) (w 0x257c44585ed0ac2 0x7ec3e088990d52 0xee427387248d53 0x17b42b085790082)))) (q (q (q (w 0xc4401b860517e2 0x21ec4db86a90682 0xa04064800502e6 0x22640fd87c10426) (w 0x351c20b87a105a2 0x5cc478877e82e7 0x2f8a354c0670ff6 0x17443958a151a86)) (q (w 0x592445c5c3089a 0x337c0d3834100d6 0x181401b8311159e 0x257c0de85490502) (w 0x1cdc39686ad0d0a 0x22cc44585d109a6 0x218c5f180c3110e 0x152410982810eba))) (q (q (w 0x21ec3bf82d10336 0x26b40b0860e82cb 0xc4419883330682 0x22cc58b86ab1486) (w 0x5940dc86d10d02 0x66c2a482130502 0x21ec3bf828d05a2 0x1e840b986a90e4e)) (q (w 0x19c3fd8d47082e 0x17420b2c1fb0f82 0x59444941739286 0xc044a989b682cb) (w 0x1fec44c81650fbe 0x2d9c3fd416580ce 0x594416889900ce 0x21840bc8a0280cf))))) (q (q (q (q (w 0x5e60ae835482cb 0x33120dcc19b149d 0x30460641fb8946 0x111c62088b6882f) (w 0x1e84398890a8d03 0x95c40a809b18c2 0x65c03382d9144a 0x1aae699882c8d53)) (q (w 0x224c4208815193e 0x1dfc13e80670bba 0x19c2b988b49117 0x222c34b88db1126) (w 0x20b443b86a89117 0x15cc305861f1136 0x225c0cb827d1126 0x222c03387c10c36))) (q (q (w 0xc8c55c877f0fbe 0x222e26880668d53 0x19c2ee86a90d55 0x2266305889a8d53) (w 0x2262354c0670d52 0x1aa43fd828d1302 0x21ac3fd48b580ce 0x280c559486b8d52)) (q (w 0x15bc30588971136 0x22cc25184070dba 0x22c06d80af10f6 0x30435487fb051a) (w 0xb7445a80c3110e 0x1f7c033886b0f42 0x1aa43fd828d04c2 0x2054637889a8adf)))) (q (q (q (w 0x19c2b785d50ba6 0x1aac35487fb051a 0x20b22b7c0670bba 0x175430f881505c2) (w 0x1bfa2e9c0670bd2 0x6244d745e985c2 0x334a36eccc706a6 0xbd44ef46ff85c2)) (q (w 0x22ce14a8a0e90d7 0x19c45ac61b112d 0x9841a18262916f 0x10a421583710db6) (w 0x379427389128687 0xc8c36d48bd8846 0x155435787c091bb 0x280c40a85b10baa))) (q (q (w 0x1fec41d84eb00da 0x19c16e81110d52 0x181445b80370fbe 0x13341f983d50646) (w 0x22f4212849711ba 0x111c39287130686 0x19c088856f0bba 0x1b645b86a90ff6)) (q (w 0xda1a1c29504c1 0x1c4e14284cd8082 0x1f7c2b7877f0f82 0x2aca036c89300da) (w 0x70456f855501ca 0x1fec14a88b70476 0x1fec03683430d52 0x182c033406d8d52)))))) (q (q (q (q (q (w 0x1b441dc89b0687 0x1b603387df09a2 0x1fec03683b70f41 0x2aac3fd406d8d52) (w 0x128c2e944d18d52 0x19c15a82f50f42 0x1f7c4af8c168ba7 0x19c14285d10e5a)) (q (w 0x21ec23187c10a7a 0x17042b7877f00da 0x1f7e44587de8adf 0x3424427855515bd) (w 0x1f7c2e987410dfa 0x1fec036887b116e 0xd6a036c56f0d52 0x70456f855501ca))) (q (q (w 0xa5445b823b09a2 0x1aa43fd806d0ade 0x1774699406d806e 0x134641680e580ce) (w 0x10e424a406d80da 0x4ae17c812a8873 0x39441682f917cd 0x15f45ac456f80da)) (q (w 0x1b417c8123055e 0xb8c669883a8247 0xabe03680e5105a 0x7ba2e9c2951289) (w 0x24645c246a980f2 0xbcc39b87fb0dfb 0xf3442781f50e72 0x19241dc877f07e6)))) (q (q (q (w 0x1aa44d780690676 0xdc0f885b10b82 0x15bc3d0806d045a 0x39441682af102a) (w 0x2e120f8c8931076 0x8b40f743f39186 0x7be072882d00da 0x23a21e6c3cd0805)) (q (w 0x7ba201c22d05e6 0x1a42c585ad079a 0x1fec265877f0c92 0x1b411689af0806) (w 0xabc40a856f0f42 0x224c41d80e5105a 0x155442780370b82 0x2aa43bf41ef83e2))) (q (q (w 0x20542b787a10996 0x394416883b055e 0x213c44980370b82 0x2f220f8c1f10aaa) (w 0xbcc14a81f500ee 0x8b40f781f10ff6 0x20ec072882d00da 0x7c66308bb083df)) (q (w 0x230439685d10e4a 0x14bc2e0877f170a 0x162c10541f5806e 0x1fec0fa864900d2) (w 0x1e8411689af0806 0x20b415788150ade 0x20ec036889301ca 0x72c2d1808683eb))))) (q (q (q (q (w 0x1b740c4802b03d2 0x15dc2654189845a 0x72c2e987fa8397 0x2a6442781890efe) (w 0x20542b787a100da 0x20ec072882d055e 0x17402f81ef1126 0xbc0e2418983ea)) (q (w 0x1dfc0e5884f0aaa 0x62414a829b0ff6 0x1e84036822d03ea 0x20b415788150ade) (w 0xda0c4c89301ca 0x62445a41cb9b62 0x30f4416418980ce 0x1b413e82830ff6))) (q (q (w 0x22620c4c77f0312 0x7a60c480671552 0x6260f487790311 0x7a6416894500d9) (w 0x1fea0f7cae505a5 0x1f0413d828103d2 0x15720f4c2710312 0x226c2238b1708be)) (q (w 0x238c396860b0ba2 0x221c34886971182 0x2a9c0ce897704ae 0x7a40c487c11126) (w 0x3242bb84a30b22 0x7d603382db014e 0x624231869b11a9 0x7d43bf857703d2)))) (q (q (q (w 0x21ec25182db014e 0x159401c41f580ce 0x1cf420f810f0782 0x17042e8872d11a6) (w 0x1d744498aa7006e 0x6243e08863107a 0x27423181e900ce 0x1b7201cc0670946)) (q (w 0x20b411a82f3052e 0x1dfc03680670c3e 0x21ec0fa87fb0072 0xd4a01cc0671132) (w 0xd0c44d831d0512 0xb5440a882d046a 0x1fec01c82b50592 0xe6033806d03ea))) (q (q (w 0x28453a81231029 0xa2419187fb17ba 0x1b411a81e900ce 0x1e846458005105a) (w 0x144168bd7046a 0x246403681d30072 0x14f42e0836f0e6e 0x7a43bf81890f82)) (q (w 0x43e01b883b10f6 0x27a40fac2350ffd 0x20ec03680e5105a 0xe608780390f42) (w 0x4aa087c5dd0d55 0xe445a412b869e 0xb0c452403980ce 0x30f4036420b85b6)))))))) (q (q (q (q (q (w 0xb561798b7e855f 0x19a1a1c2af1059 0x1ad40fa434f8c36 0x19c2ee883b0d56) (w 0xf361a7889700da 0x226c08d80fb12b1 0x236c5ab860b0bc2 0x95c34c86970c86)) (q (w 0x1fec3d0819d0136 0xd5c14481610246 0x7a418b82e306a6 0x8d40c487c100ce) (w 0x3ee036834f112e 0x18ec3d0809b02c5 0x34342c2806b0982 0x178444d842712f2))) (q (q (w 0x236c28e860b06c6 0x115c39288e30c86 0x1a4434c8697088e 0x91408e8a1b13da) (w 0x7a4431875d033a 0x19c1a788970072 0xe0c0c487c10a66 0x134407d88150b82)) (q (w 0x2f7207dc3cd0efe 0x1e8440a8123062e 0x1fec07d82db0586 0x19c268823505aa) (w 0x224c1a7889700da 0x1b4105806681f7 0x322c0958bdc8247 0x8d40e987a117ae)))) (q (q (q (w 0x4ae036834f112e 0x4ac0b1c1110165 0x19c305889b0646 0x36c349412b81f6) (w 0x4ac41d81f50646 0xd3c44b806d055e 0x3ee033810f01f6 0x1a0444380c30efd)) (q (w 0x7a424d87390ba2 0x213c0c487c10a66 0x95c460872d021f 0x7a42bb819d0246) (w 0x3ec44981890f82 0x3941a141238116 0x1aaa072c1230ff6 0x19c03685dd05aa))) (q (q (w 0x1704087406d81ca 0x148c668883a81cb 0x47440a85c1070e 0x1cb44af851d1232) (w 0x238c39b853300ce 0x1fec0ce80e50e56 0x224c07d884f00da 0x43e0c487c103d2)) (q (w 0x225c68683f90771 0x233c2448899069e 0x221c625877f0a0a 0x16c42c2852306f2) (w 0x43c0de820d0b56 0x2ddc2b085710aca 0x2464342895f16ae 0x1cac39b872d11c6))))) (q (q (q (w 0x1b43fd819d01ca 0x20f43ae85c10ab6 0x225c01c81e910c6 0x1f042998067069e) (w 0xdfc42788930312 0x6c10f403981f6 0xda00dc0730d1a 0xb8c31440398072)) (q (w 0x1b61228a1a80cf 0x1ce13e82770ee1 0x2072072c6cd0761 0x26742f840fb9aa6) (w 0x83432a410f99ae 0xf7c1f185228247 0x62622a885c8257 0xe320f4c46b1465))) (w 0x20b851e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(2,5704785945),(6,31435797881070761627820037),(7,30528513220557679190515737),(8,3173191286739557343248),(10,1612353544764841991),(13,8032111525190722883658955685568518),(15,20937430271885136277472212436948164633),(18,9740061028098951421956),(19,9740205143287027277828),(20,13134590743870720811049),(25,7379526388583622705296),(27,102),(28,1835104),(29,742796666782169733297973993489),(32,32644797613786116519206953),(33,8892393603552794452113),(36,257518126753252138585554264105),(38,995364242830393397),(40,279805582444863568485305172013),(45,14942214005766452543494),(48,16980353181),(50,93089354384378223936118804),(51,869297544769151129),(52,11678236816),(54,31435318207185748417224740),(55,107598382906348209667743789),(57,105563317280821),(62,1044936280230928542),(68,1134990127547465752),(71,11363464596172608577555),(72,2693490376279687766041),(76,257522056795201570306085240877),(84,250090487439994155861417541637),(91,12544781373947945590866),(94,12544348967910376710169),(95,15238087030073197387846),(101,17047609535),(103,1217083241523612116457764746854408),(112,869291496448467097),(114,1248990111843788979252152375211680836838637574),(115,104464410419349),(116,1148539963253686427),(118,37782916756040582982565917),(125,1134993426082119724),(126,1139530566989422793),(129,7221280614359363798183568682098724),(135,1144053407868747902),(140,31435871794170938729627686),(142,11363757331797856657444),(145,3732401624444580761121798727344148),(149,1612353544764842063),(153,107598235323379625314517013),(155,9335038892430503157908),(158,139646433304617),(159,626433326916719717050292305940),(161,119989614136321549866778630),(163,1693493104848076856),(164,9335137992516583366782),(167,206718655463452),(177,98966248267805),(178,8892199941622528745625),(179,1139534415078695038),(183,860288695240237192),(184,1022594087391321900550137200713),(185,292185284589669533260483854356),(188,8228117154968984879263),(196,103367511472574634396368969),(201,9372085495268469882945),(202,105015843979419),(204,732894659248524229666949767173),(207,837725059920863261),(212,161631296618535),(216,131953878114362),(219,1144000625471078444),(220,107598567364772951415431209),(221,732891938021731961982089986073),(223,1148550411231879343),(229,195728975372324),(230,8892402629995180646576),(232,1143983578477330460),(236,64684615655795272844836909),(237,9408852908468738891936),(244,13872483024815360770073),(245,1148550411030372527),(247,12953493648),(248,1148550410560610448),(249,12550774941),(250,9408924951216550838425),(251,115460643593078191449555006),(253,2535603289261842370909834196656157),(254,108203214782563847118512175),(257,1022571720197425513278413840422),(261,1148550411231699113),(264,12618104419557713666070),(266,732894658104826098746225098777),(268,1080956273908129837),(270,864785694038827049),(272,311994743918519630106273644550),(279,97318390276254),(281,7121289991998519222432),(283,1085498365838729361),(284,9334921798840795529369),(289,8855234388183685071007),(292,15385134061505196023827),(303,959370086871015581),(310,106115221414041),(319,14295670941),(335,8892235975917911220369),(336,138550008356908),(344,954846690597576725),(350,732891939054749636707565772808),(359,1135012671696379957),(361,12953567413),(367,119688231222642483413745692),(372,102816686710957),(389,12752068761),(396,20771297054829785731205547396012777508),(397,693275741697817796392014520342),(405,103366643671197),(410,1391671665398423588),(412,9408924968811555791008),(413,1148538314456154256),(420,3726571098101277630489),(431,1612345297286537254),(438,11953868503918762827780),(439,13872483025365921890329),(440,119861063262405),(445,179226167279687),(446,3813588059175486950821527250374838786208088068),(447,1638599),(448,1753287),(452,131957435891899),(456,54503702640835042062978554688285376516),(460,59155108469936661281791938555560763428),(461,15637995657),(466,8560262144282467025032),(473,7647094889566428519304065089568788),(475,117110941851805),(476,1786060),(477,105564391800889),(479,12544182333624451440660),(481,279807093602264189760564535341),(482,7221379649562506678158902690422852),(487,7969952799482157629577),(492,869298094726185113),(498,19608202276108986186811395246584791081),(499,139104060186811),(500,103366240968852),(501,869294245227503769),(503,12396716473473078755344),(505,1697889498668703769),(514,3501389872573015421419716306270022617006129156),(518,32039744327098153717252100),(522,32644834507274263938359332),(523,534850550051423522049271996560),(526,4381456082568430915963916080717860),(540,8117553800062038130839),(548,12544222867120810532893),(556,102762421346442267177754649),(563,693275741144415474181533311001),(568,990910129816936596),(581,1022641234502095135462077472788),(582,126941712488478997090025498),(588,12544222869320035377172),(589,13872483024816300433464),(592,102762421305909871135793181),(594,138551351410732),(611,139649520476204),(614,3984951631865897656361),(615,132503030833310),(619,9335119974268372779052),(620,3903095936958541389244116110274574059726643223),(630,1008928926708973726),(631,1144036915530088606),(634,139102986444987),(635,309511307094138426207479676957),(642,11363649242107258019859),(643,864785697729937445),(644,94565046779945),(655,1391671665263935524),(656,1148550412104466664),(660,693323497920292017676451258388),(662,13134590743870720876589),(667,2393604140324573219754021319417926),(668,31435318207182449479589924),(674,15385093523612065144868),(680,1139543211641315501),(689,119687825596956837415600194),(699,974901),(707,13503584177088541573166),(708,13503584176538450182190),(710,140203840225454),(711,17047609518),(714,139101174456489),(730,13134644787616005136429),(734,1945622117152866354),(738,139652339499127),(740,11400574282943886172201),(741,1139527816666587289),(745,106115020202153),(756,7121285486749423108249),(772,130306625151181),(775,7933005276386017091720),(780,98967321649204),(784,869299193499615385),(789,25390246441303524050518020),(790,30528070440149266311970841),(791,1769950938648330244),(792,1787965337157812228),(793,93091014645394101443600404),(794,441055131074998500295708946842028263940121),(795,102258474131485),(796,1842008532686258180),(798,1878060425221546020),(799,631421962705992785651628376108),(800,3481897),(802,14362771575),(803,3547417),(806,12544240881519320178708),(807,3318025),(808,2760969),(809,1139531666501050568),(811,267426182052135883570458206230),(812,14462598659850004201478),(813,1139510221728120856),(814,1134990677303107641),(815,3481929),(816,117110606307485),(817,9297996781646820909115),(818,1032469801304868079467978063892),(821,279804977465557526442846486548),(822,3514649),(823,13872483025366056247352),(824,138554371694764),(825,1860053724232826930),(826,3547421),(827,3481959),(829,3252519),(831,3006759),(833,65289669010057028515078313),(834,3547433),(835,990910129817165977),(836,3547437),(837,3481969),(839,3350833),(842,4482927558662444386088048768786577),(845,933434598162037659675272847380),(847,3383611),(848,3416379),(849,9335119974268373672000),(850,31435797858563760620740644),(851,131957301928108),(854,3547457),(855,309521885859327508242703425577),(856,869295894964732048),(857,12953313433),(860,30528771542542451175137316),(862,13909115278344526790676),(866,3514697),(867,3514711),(868,140200686092472),(869,14499618272979467206722),(871,2080887),(872,292185284589538910177780351012),(873,15053020595190753755202),(875,138551350501429),(877,140202565394622),(878,77077913200374232416387225),(880,118210252177567),(882,117657945448533),(885,756690502862282780),(886,130306423758996),(887,14647012061241271173124),(888,2393604140324573219754021453733961),(890,120409476784285),(891,7121294493948409356441),(893,257522056795314166894040481812),(894,1950091077801451545),(895,140200686084277),(898,138551351042112),(900,3449191),(901,93089465064845414636953620),(904,13134550210373489074181),(905,3984951631865159426073),(908,995408230208635053),(910,13422633063),(911,117661167190105),(912,1144024266716463193),(913,302088502672506680650905305108),(915,119),(916,869297544030847129),(919,3449209),(920,106114550341789),(924,13872483023715849142297),(925,95667780509840),(927,732891031327367254858969456648),(929,7261699396540531560561814402818118),(930,3383679),(931,13872483025366727196697),(938,9334921792793481552025),(941,529870376669163829950157144080),(961,195719848296484),(970,76472712416232191306178581),(972,1148550409621012649),(973,119860458913820),(978,1085473625686343840),(989,13872483014919756120105),(994,93091014604860054992822292),(1004,6247249584408998081345936569999380),(1009,1085473625686147225),(1018,16980123835),(1028,117110136479901),(1029,1148524020469530800),(1031,35667296630261778424987684),(1036,195720318328868),(1043,1139540462862295213),(1048,1148550410560610457),(1052,860261),(1056,11363649245406799765549),(1060,12953551035),(1062,117661166674005),(1065,9334921798841265365145),(1070,846786653983331405525146026057),(1072,8892199941622528868505),(1074,12953567401),(1076,1603411766451937348),(1077,106115020169373),(1079,1697914240901873700),(1081,5131927531706980541449084422545432),(1083,169881795076132),(1087,869298094726135952),(1098,1603340847750160425),(1102,14622988718104872805183137945485549593),(1107,11363460092572981297181),(1108,32644723768247633362460708),(1112,1966185),(1113,106115422920873),(1116,107603769459204374657343529),(1117,140203907334319),(1119,257522056758420681496205754388),(1120,3416373),(1121,3088693),(1122,35667296630263428497875000),(1123,33249445000048515221987369),(1124,1139541012483276900),(1125,139104060186805),(1126,139104060448981),(1127,262470492037476332790507159556),(1128,13134590744420476690477),(1129,3416405),(1131,1139531666635063469),(1132,31435797935129352131084308),(1133,3481957),(1136,12147957908),(1137,3383655),(1138,1616849447609204772),(1139,8191345281054069211292),(1141,828759099802067089),(1142,1085468676608696465),(1143,117110337872025),(1144,14295670937),(1147,6247457583120606757414899953246228),(1148,3514709),(1149,2535603290470436036533449065406484),(1150,12544673261168609632338),(1151,1391677163023564856),(1152,1139532214645030940),(1156,631422266524052340429020332193),(1159,123706736386201),(1160,26599504284292136235868179),(1161,17114579137),(1162,1603343596529229865),(1164,3547445),(1165,13872483023716855775273),(1166,7121298999747529744541),(1167,59152856852597611023977274347337334788),(1169,12348547095),(1170,103369946510346358534889557),(1172,139102516641949),(1173,1860056470595788853),(1174,14362804376),(1176,6247608613620005392018080983711769),(1177,8892402627796627103913),(1178,833265447134036008),(1179,119309360898197),(1182,139654083887169),(1183,833258850064269364),(1184,13909259411126936551492),(1186,106115221594285),(1187,14228693133),(1188,1873562323152207928),(1189,797230050293841964),(1191,14966800539),(1192,1531271707766587412),(1193,139104395690157),(1194,139101174431925),(1195,1135009364772757533),(1197,103366241099929),(1199,3416421),(1200,106114751733918),(1201,1139516820744904857),(1202,869298094323507353),(1203,1032479774942879900158669332500),(1204,106114617516182),(1205,12819243169),(1207,2924885),(1208,106115691405456),(1209,36558151411967068325396572690830499876),(1210,13422633001),(1211,31435465902749821683802141),(1212,17114710209),(1213,1603338098971279396),(1214,13909097262296548540436),(1215,11342651542),(1216,140200686059670),(1217,12349350047),(1218,117110136447129),(1219,3088681),(1220,9371783744745506840637),(1221,139100570427565),(1222,16980222149),(1223,16980279493),(1224,140200081875097),(1225,8892235966570518880409),(1227,14832795845),(1228,9335137996364538290345),(1229,138551350796352),(1231,139100369035412),(1233,139104395731117),(1234,12580949703387970306068),(1235,732891031327407791653662302216),(1236,65289410611503914898604180),(1237,106115422945430),(1238,905319193217540233),(1239,140200686117008),(1240,9408708775686396182672),(1241,8892235968219987648665),(1242,837768498280669245),(1246,1139529467276206237),(1247,139102986444957),(1248,139102516682909),(1250,1139510222869733529),(1251,139102986346653),(1254,140200350539951),(1256,13134568226422339772457),(1257,1139529467276009625),(1259,1085478023464296584),(1260,16980344941),(1261,12617998511),(1262,139100369002653),(1263,12617949353),(1264,139101174407337),(1265,106115490029737),(1266,139100368904345),(1267,15385071002865149583433),(1269,9408924972659376513193),(1270,267426182052009765736313929769),(1272,12544182333623511703572),(1274,1148557006153818265),(1275,99135754527523827993837585),(1276,103367511432038939215175702),(1277,13134581738870691110980),(1279,132503030800542),(1281,132504104607902),(1283,131951864848412),(1285,139102986444981),(1286,9335065929424987324616),(1287,106115422945461),(1289,106115490078874),(1290,3383639),(1291,93090424327065744601022489),(1292,1139531116543770772),(1293,31435318207184098948431908),(1294,13909376516813151330374),(1295,842258902493929500),(1296,7969961814927749578888),(1297,14429913241),(1298,11363460092572981370921),(1300,7969822190145161576469),(1301,373893559013182589467457953812),(1302,119859250946199),(1303,140199545086105),(1306,1693410090444988472),(1307,17114267792),(1308,12147990681),(1310,693273021061321334668216442900),(1311,693272114366956623696335413268),(1312,309521886043808464728631050300),(1313,118210252177561),(1314,990910679572979865),(1315,3732255552054745201495362677317652),(1316,812119194395164532798566768648),(1317,102762421346442267177951261),(1318,578520071465022289494125557460854664241193),(1320,118761685827737),(1321,3837337146331765342228),(1322,1697916440126726180),(1323,140199075192969),(1324,292185284589556928975141748756),(1325,1139527816062607517),(1326,13872483025366123192361),(1327,279805582444863566835836362772),(1329,108203214782563847118708809),(1330,1785000614852978234564148115701768),(1331,106114751766686),(1332,13208332683068834390054),(1333,1143983578141761573),(1334,140199075192976),(1335,255046176864330879080394727460),(1336,13134568226422340100169),(1338,11363757331797856657428),(1340,32644834507273716128882708),(1343,37782658488106155298431001),(1344,139103053717532),(1345,13135149241901763043364),(1346,12953518255),(1348,1139532766214004890),(1349,1139532214243139642),(1350,11363487115820214427668),(1351,1785000614852978297614542898888712),(1352,267426484283590772382398586916),(1353,9408924974858399776943),(1355,139104395952333),(1356,8892235968219853430942),(1357,1085478024068456617),(1360,15385147564608570368041),(1364,140200685936793),(1366,131949784834093),(1367,103367511405016791560798230),(1368,106115422724250),(1369,1148524020201029792),(1371,8892375600152220139696),(1373,1067474072261689492),(1374,3088727),(1375,1144053408405823614),(1376,93090424349583742737874973),(1378,122060287959193),(1379,2393581852567609330055356002770964),(1381,131954281259072),(1382,17114579119),(1383,17114325136),(1386,9408924968811555791041),(1387,13872483016569023561769),(1388,92366023761960),(1389,92362533871653),(1390,2535568626940742411780187318820900),(1392,113643380930293430313361433),(1393,12550865071),(1394,12953575568),(1395,8560284664479895593158),(1396,995415928669397190),(1398,17047617661),(1399,9298154428528259072029),(1401,427431210436071989050428427702855988035605),(1402,828754700681265192),(1403,11400574283493642108964),(1404,11363464594523139973161),(1405,1607849945137348664),(1406,13872483023716855914552),(1407,9408708775136103604384),(1408,121510330073116),(1410,995415926924345531),(1411,131952670539881),(1412,1387144423317872676),(1413,94561557094437),(1414,116558433886297),(1415,93090424327065744601137177),(1416,58337459990951436682993801),(1418,116559507693652),(1420,76472528038942621528801416),(1422,17114300603),(1423,12544348967910376710164),(1424,756688303839027224),(1425,106115624067225),(1427,65289410679062857581273236),(1428,31133566520765790011596820),(1430,106115422945303),(1431,92369177747509),(1432,139102516633757),(1433,999917878962077849),(1434,1139541012483276844),(1436,139104395829405),(1437,132503500562568),(1438,1603340847884836900),(1440,1139543211641413805),(1441,1603389776219381796),(1442,954846687443263509),(1443,13909259411126936436756),(1444,140204712640700),(1445,119860459110452),(1446,869298094524932256),(1447,1085473625619234973),(1448,267426484283590783378655854660),(1449,257522056795260124798828969992),(1450,1144017121300168732),(1451,13134568225872584024105),(1453,10330573028832560971783),(1454,119860459208768),(1455,1556503),(1456,1139516820946264224),(1457,257522056795314166893839196185),(1458,12953551029),(1459,16980123829),(1460,1144053408405364862),(1461,65305546110558776927524043133746167844),(1462,1139516821147680944),(1463,12349513749),(1464,1085473625686319264),(1465,257522056057331805708234293268),(1466,2109620688360076532596793369985044),(1467,13134550210372683866117),(1468,2393596711475411629306548742307908),(1469,119860459012136),(1472,1139514621720789020),(1473,139101174407316),(1474,1387141124380139545),(1475,3726625148993387438105),(1476,9335119974267567374380),(1477,93090424327067394069930009),(1479,1540282755446382614),(1480,1139541005369638956),(1482,860201),(1483,131956026736752),(1484,9372031467467379646609),(1485,693273020434064475570141560849),(1487,9335119974268373172288),(1488,1945614419632103460),(1489,119860996178004),(1490,138553096503420),(1491,17114341557),(1493,267425577109543161499457191961),(1494,84631817532119607540916232),(1496,1148536115432898704),(1498,139104395681965),(1499,16107765865),(1500,32040223973968166032490512),(1501,1531274456747122755),(1502,869298635421351964),(1503,116561655046169),(1504,12544348970109601751108),(1505,15385052987366054371333),(1506,122060219670551),(1507,89464606297072073175277604),(1509,12544182333623511719955),(1510,626470506403655686489848053916),(1511,628946385854892998704788848712),(1512,12544200349122673451028),(1513,2109598406346506581414622848909320),(1514,98967321255961),(1516,13134644787066249257001),(1517,8892199939423304261792),(1518,8892199942721302167709),(1519,13208945181965146710086),(1522,13134563722822712401961),(1524,693273020434064477219677478917),(1526,990910679573168328),(1527,9335119975919049900076),(1528,16980353237),(1529,7261360160768445546277880891228164),(1530,13208400242012121243718),(1531,7221072671868525058052233806249993),(1532,72846488485888830138253452),(1533,954866487444275252),(1534,108208269226468840554881094),(1535,13909408038711806238761),(1538,84931392655893696445202454),(1539,117659892261016),(1540,8892199941622730260640),(1541,1144036915530088609),(1542,534850550051423522048869318800),(1543,534852968530387177594783252633),(1544,267426484283608802176017252420),(1545,16108085439),(1546,117658147291287),(1548,292182262422707962826025648148),(1549,7121289990348245016721),(1550,17114579055),(1551,9372080965823876210733),(1552,16980082781),(1554,139102919499964),(1555,1463706163987136516),(1557,869298094726316192),(1558,13135149190224514818089),(1559,70125667485965818562945222),(1560,12953518224),(1561,9372080991117005791285),(1562,139104060088493),(1563,139104395632813),(1564,1139531116745236628),(1565,103367511432038939215175750),(1566,12953493677),(1567,107602515485989053500555365),(1570,15384998937023700680772),(1571,815246651652546713),(1572,9335025395927688126617),(1573,118211795796121),(1575,1878060425221546052),(1576,266421884743309767549925436181408494066491794254774276),(1579,309520676970401379561656131625),(1580,292186494105866033488359522340),(1582,4462664967279476049690038316212260),(1583,19948973304261589440970756),(1584,140203907358895),(1586,7969754636151153696904),(1587,869298094726381744),(1590,15906537669),(1591,17114292408),(1592,8892375593004522053808),(1593,12953542840),(1594,14362542137),(1595,17114267823),(1596,262470492037476334439774601220),(1601,9335038906727107461268),(1602,6936876266711146414487248933429257),(1603,6247608613620005558655665041539092),(1604,2535603290470288584192343247396889),(1606,17114710203),(1607,9372031484511957418158),(1608,1507487),(1609,15385147574504645165116),(1610,139100771778741),(1611,1139540461855711389),(1612,968380035106193552),(1613,8560190076241323565208),(1614,13134568225872584286281),(1615,12953542825),(1616,1603411772693086309),(1617,102762421305909871135760404),(1619,139652608131198),(1620,139102986395829),(1621,1607852145100079154),(1622,1144036915731415198),(1623,1144053408405110880),(1624,119860459044908),(1625,17114341545),(1626,139104060399829),(1628,240186664894157130813128720413),(1629,1085497816955330684),(1632,292186494105857019140131627049),(1633,933434598162037657476048125972),(1637,1603340847750488137),(1641,140200686092475),(1642,6247249584408998081345936569958420),(1643,16980222140),(1644,13171245515396144726036),(1645,117658549944471),(1646,869297544769118365),(1647,3800484189480675639332),(1648,105565196329001),(1649,139104328581292),(1650,8154415749262129758261),(1652,94569274712101),(1653,139102516519069),(1654,9335137972173403299892),(1655,32644797613773472336879657),(1656,16980476117),(1660,1139531116745236680),(1661,1139532216055365696),(1664,122060287959240),(1665,139100771557460),(1666,9372085521654668328988),(1667,9335047913369357680668),(1670,140203907539088),(1671,98967321321529),(1672,851279296425296021),(1674,139101174309021),(1678,9298122885730224545845),(1681,139104060137645),(1682,1139528917520195737),(1683,140203706245335),(1684,118210453528729),(1685,106114550341785),(1688,16913399873),(1691,131955757654102),(1692,138554572980310),(1695,14429790361),(1697,1540314091997552725),(1698,7379400247656378327068),(1703,31435650370190558779318301),(1706,9298154421375527026716),(1708,1144053406123663486),(1710,139100771754137),(1711,14429888665),(1712,119309159571605),(1714,9371774751291959394388),(1715,132504641413273),(1716,8892235968219517796488),(1717,1139513522210021529),(1718,89463204128345290686365721),(1720,119308354265237),(1721,881490083615948128473408380981),(1722,828757450534666376),(1723,32946327961800135745257476),(1726,846815067318801235305653002262),(1727,139102516773052),(1729,72845750580094885512421512),(1730,101167217713289),(1734,13134545706773861965860),(1735,900814489178906668),(1736,13134550210373489033221),(1737,1139543211641249949),(1739,13134581738870489555012),(1740,1139531665762648237),(1745,139104395993293),(1746,1135008823070654504),(1747,1531274456680013844),(1749,1085478023464296606),(1750,12618036868861838139465),(1753,12544614731965572751428),(1755,103368729025234195102474310),(1759,9335119974268909715500),(1760,131957301805101),(1761,12148088980),(1763,118209178165392),(1766,11363577188362517651475),(1767,139100369035417),(1768,13423386765),(1770,12752167065),(1771,13134644787616005333060),(1772,66498299663731186489049236),(1773,118211795812505),(1774,109964384665773),(1776,93091014645395750912434217),(1777,1139531665762721980),(1778,990911779286196425),(1779,16980287676),(1781,12544200351321898524692),(1783,13134550210372348321837),(1784,139104396091610),(1785,8892402614602017669289),(1786,1135006066506440733),(1789,51180409874166416770512478086470377492),(1792,1085478023262970014),(1793,762621842220434803061346902041),(1794,855753205144617046),(1796,131955757334593),(1797,703179261901438377002587602964),(1800,9335137999113988309020),(1801,31435650370190558779121689),(1806,131953475461172),(1807,15237542088469494849586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2280359 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217a157c60b10e1 0x59c43842d58936 0x184c423803910b6 0x7a43a3836f0c36) (w 0xd0e29a857704fa 0x216c42f84b503b5 0x20920edca350936 0x1894438887513ea)) (q (w 0x1f5c3bb861b0c26 0x1c1c4af852d0686 0x14bc09588e30e56 0x217a1a1c57710ce) (w 0x113401c884715aa 0x1f5a1a7c45b146a 0x268c2b0884700de 0x217a0a4c8cd0292))) (q (q (w 0x1d1c22987771062 0x1c1c4af81490072 0x174443a834f10b6 0x238c395834310da) (w 0x15dc433852f0256 0x20344848afe8293 0x674463811d0ac2 0x8d4191820b0f72)) (q (w 0x1f5a105c3e307be 0x187401c820b0b6a 0x246443a814910e2 0x21b4383895f0e1e) (w 0x14bc2bb812b0686 0x15841f3414990ce 0x210459e880d0417 0x257c38789190342)))) (q (q (q (w 0x14bc2bb812b0e0e 0x268c3eb434f90ce 0x21b40a482af069e 0xc442fe41498686) (w 0x20340c685d706b2 0xabc30a88530072 0x1ddc11d8aa910ea 0x9c413d827d0f72)) (q (w 0x1d2c1f083e30292 0x219c297812b0e12 0x5261a1886d0aee 0xce442d844d10bd) (w 0x21d40ed884702ce 0x217c0df890e83b7 0x6fe002844d0eee 0x368c4238a0d05a9))) (q (q (w 0x76c0df885b02ce 0x1744438803910ea 0x9dc30f86270c2e 0x238c3958149104a) (w 0x15dc433852f0256 0x126a0a4c34310da 0x216a0b3c189157a 0x238c09541bf800a)) (q (w 0xb56298812a83b7 0xf74298836516f1 0xda19cc3e307be 0x6fc3bb43438292) (w 0xd3e23c8038837f 0xe20c3c1870071 0x11ec01c4387896a 0xec627c8038871b))))) (q (q (q (q (w 0xe21e6c4bd0071 0x60401c4185830a 0xfe625b80388303 0xe21f8c3f10071) (w 0x12ec01c44038972 0x11ee259803888f3 0xe21fac3f50071 0x137401c44b389c2)) (q (w 0x12de26f8038896b 0xe225cc4e50071 0x13ec01c44bb89c6 0x130627e8038897b) (w 0xe21fdc3fb0071 0x140c01c43fd87fa 0x100620080388997 0xe21fbc3f70071))) (q (q (w 0x13fc01c44d18a16 0x11fe23f803889bb 0xe2239c4730071 0x11b401c447588ea) (w 0x137e280803888db 0xe20c6c18d0071 0x12a401c44a7894e 0x12ae25580388953)) (q (w 0xe226dc4db0071 0x5ec01c417d82fa 0x5de0bb803882f7 0xe20c7c18f0071) (w 0x145401c418b8316 0x138e286803889c3 0xe2272c50f0071 0x144c01c44f98a22)))) (q (q (q (w 0x13b627884ec8073 0x1322242c4f10909 0x13c424344c989e2 0x12062788480890f) (w 0x198a278c3871a0d 0x9cc6f044fb853a 0x13fe1478b4c89fb 0x126a08cc5310231)) (q (w 0x9e4233449b8b8e 0x14062e3885c88cf 0x3f2281c29110c1 0xa440b240fd869e) (w 0xf0e2b683c282cb 0x317a27bc2db09ed 0x171c0b3450b8026 0x7e139801e82cf))) (q (q (w 0x291a18cc1970631 0x171c0b8450d8b8e 0x143e25483b882e3 0x63427045118806) (w 0x172c42d451388fe 0x1456234845b0eee 0x282a299c3870be1 0x335c287455d8a22)) (q (w 0x15743f9450f8be2 0xe1c214455d8686 0x1fca2dac0af0adf 0xe1c50543438686) (w 0x18a657283528b97 0x2dc40be818f1406 0x2d42321c2710c77 0xa24364464986ca)))))) (q (q (q (q (q (w 0x13b41c6856e8cab 0x12cc3ad46639432 0x76e2e381da8d03 0x30ec42d80af0cc5) (w 0x5243f983e107be 0x198e01b885f0b8e 0xdc29d85c70255 0x1ddc066849a8d1b)) (q (w 0x171c1f084370cc6 0xe3c1b183930e56 0x11541ef81db0d82 0xf7401b853b10be) (w 0x1ba433b812a819b 0x217c2e3853b019a 0xda066c4b9006e 0xfec2d846638256))) (q (q (w 0x21b446489ff0d27 0x14f429a852f0f72 0x219a354c0370a56 0xe1c2f684251942) (w 0x1b1c61d885b069e 0x198c383870d12be 0xdc2e383e107be 0x216c2da87768d57)) (q (w 0x1fcc223844d08ae 0x1aa435580370292 0x12e442f80cd108e 0x5e427740cd896a) (w 0xa242f884a90982 0xdc0a487f305ee 0x185c4124179819a 0x336066887502f2)))) (q (q (q (w 0xa0c0ed872b0935 0xe3442387770a76 0x194a0bcc037069e 0x189443685b587f6) (w 0x138a355c38709c6 0x1aaa2dac3870b6a 0x5ec354417982f2 0x11fc27180390952)) (q (w 0x1a3442383fb0cc6 0x1ba433b862510da 0x101c22687770862 0xf7c0bc885b000a) (w 0x5e601b85c707c2 0x216c19cc3391771 0x28a460c4431908e 0x216c034844d02b2))) (q (q (w 0xe424b8387010a 0x171c1f083df1416 0x6341aa835b040a 0x5e4412829705ee) (w 0x56601b81490fe6 0x111c23f838d0861 0x16402b805502b2 0x171c1d783ad0756)) (q (w 0x172c3f94159806e 0x4aa218c0370292 0x2ee229ac0370a6a 0x190c1b786638a5e) (w 0x19dc395853510da 0x216c61d86e9142a 0x5643bb84570862 0x3340bc882505ee))))) (q (q (q (q (w 0x15c02a83e107be 0xebc1d683ab00b2 0x217c2e381490fe6 0x15433140cd806e) (w 0xeb41d5805900ae 0x19dc0958037075e 0x114c0accc3b0dd2 0xdc42f85c7019a)) (q (w 0x379a0bcc3df07c2 0xdc0a487f305ee 0x20920bcc17910b6 0x33606681790c4e) (w 0x10411f82711015 0x1f5c2b08bb110ce 0x21d44a988cb18c2 0x1454311886d0c2a))) (q (q (w 0x5243f9882505ee 0x189c3dc80cd006e 0x189c4f0882482f3 0xdc0a487f302f2) (w 0x17ca218c55d02f3 0x189441245158806 0x5e428845358862 0x11d423681be8abb)) (q (w 0x10c44128179019a 0xce622f8338837f 0x16402b805510b6 0x17041d783ad0756) (w 0x138c1fd8847006e 0x5e429a886d037e 0x10a405781908c87 0x10fc0a68643137a)))) (q (q (q (w 0x138c04183fb06fe 0xdc0a487f309ca 0x21b40df8431019a 0x21d20a6c1790a6a) (w 0x3340a684b30c2e 0x1574218882502f2 0x139404184e2819b 0x5e625383b8829b)) (q (w 0x186c43641bf88f6 0x3212218c0cd10e2 0x1c341c987390d8e 0x76c16a86c10e56) (w 0x170c1f083df07ba 0xb5601b81db8a8e 0x217c3bb884710ce 0x111c236838d069e))) (q (q (w 0xfd423d84e2887f 0x10c421f81790a6b 0x10fc218853517da 0x190e0bc84e28abb) (w 0x10fc29a855d07f6 0x63407b44318862 0x209405c80170eee 0x10dc1c981db04e2)) (q (w 0xf7422a849b0c3e 0x33443883e107be 0x1cac38686c70d8a 0x14bc2e0812b11c6) (w 0xf761428a3c83b7 0x16fc2e1868110e9 0xeac02c805700aa 0x21c221fc3af075a))))))) (q (q (q (q (q (q (w 0x26022aec0cd0c36 0x10dc2e880b904e2 0x10de1f083df08ae 0x3e41ac802d135d) (w 0x1ddc0578297031a 0x21d425c8a03086e 0x238c363872b055e 0xf7c01b85230e1a)) (q (w 0x10c421f80cd07c6 0x20921f1c55d10da 0x33443883e30c3e 0x211c0ed803687c7) (w 0x76e42f886707c6 0xd3c3bb82d5108d 0x217c0ed8447071a 0x182c43a41db90ce))) (q (q (w 0x33443881db0966 0xd0c43388390862 0x4ae297812a83b7 0x334438861d03b5) (w 0xb561fd839e83b7 0xd0e066861d10e1 0xf8e066861f10e1 0x1f5c1f18c3d1049)) (q (w 0x4ac383895f17b2 0x1fcc2e080cd10e2 0x1545dc80370292 0xeb41d5805900ae) (w 0xa2c511412b875e 0xdc0a487f307c7 0x258401781c08863 0xa2c1338c9115ca)))) (q (q (q (w 0xff40c78038886f 0x1441281ef087f 0x4ac3dc84310eee 0x5243f981db10b6) (w 0x211a095c473006e 0x216c2e0812b0672 0xeac1d6805703b6 0xdc1d7805500b2)) (q (w 0x15e23a8b3280ab 0x15425982af10e9 0x11340ac4055819a 0x76c42d805510be) (w 0xdc2e083df07c2 0x1660be806880ab 0x15a02ac34300a9 0x143e840578966))) (q (q (w 0xc8453340cd8ed6 0xe82095c35506b6 0x5943f1414987fa 0x596031824282b3) (w 0x76e3ce8b0f0ecd 0x7be40880a70f21 0x7ba121c18f15c9 0x7be1278257048a)) (q (w 0x1742157c3f509c1 0x25f41b7433988be 0x15402d43438142 0xeae02a865880b7) (w 0x1b2a1d6c0550da5 0x1545b543af80aa 0xf8602a8c7887bf 0x42206c0550819))))) (q (q (q (q (w 0x154467401180aa 0x157602a8c508863 0x10122b1c0550ac5 0x15400d440580aa) (w 0x15602a80e48037 0x3960c7823f06ad 0x19664af85611171 0xa142e8872d0766)) (q (w 0x2840cb857708c6 0x13344514663827a 0x201417b85ef0ac2 0x20dc23182850cc6) (w 0x268c3f44663800a 0x22b400288370cc6 0x1fa4691881e8cc7 0xa140328b851bf6))) (q (q (w 0x4f42e846818136 0xa1434088c10e5a 0x136c07e46818aee 0x2244354c4e30d1b) (w 0x1c8422b83fb070e 0x1aae064844708d2 0x91445185491435 0x1fa440f82b5032e)) (q (w 0x1eac6758d031252 0xa1445686ab0d02 0x2212340c663110a 0x14ca087c663021e) (w 0x14f40a346b58c4e 0x1b063058884828f 0x14d4363c4a7194d 0x329a365c3fb09c6)))) (q (q (q (w 0x1b2c26d8de508f6 0x1c84366caed1122 0x111c06486c10c16 0x1b4e22b846308d2) (w 0x2dc2363c47b0d8d 0xda384c2f5030e 0xa143698147828e 0x15dc6af88048da7)) (q (w 0x982387c5c31122 0x1aba392c0af052e 0x3ca39ec2b50baa 0x22123a0c0af052e) (w 0x115422f88911bb6 0x1d2e369878910b2 0x10bc07980c109dd 0x1b2c14886cd015e))) (q (q (w 0x2bb41fd84e1094e 0x183c27746cd831a 0xd6418f8321135a 0x201418c87e9046a) (w 0x138424b84a70d9a 0x5641fd86cb056a 0xa440c685cf15da 0x1b4c3c4861f106e)) (q (w 0x15243a584470c3a 0x2b9452143199146 0xa440c680f7005a 0x187c41b45cf8186) (w 0x113444885cf0c1f 0x111c3a58319110a 0xc6630e86d30f12 0x11fc44281fb10b1)))))) (q (q (q (q (q (w 0x1c9444246cb871a 0x1b36451885903f6 0x138424b86af006d 0x175436586cd07f6) (w 0xbd43f4881f0f56 0x201415a82f305c2 0x1744576827b02b2 0x187c41b818d0e1e)) (q (w 0x1e2445185490632 0x105a18cc61d0da6 0x12a45d1441780ba 0x1b3627885f08d97) (w 0x25c2392c45710f1 0xb8c1198353031e 0x1d2e25986048467 0xe2349c5550d25))) (q (q (w 0x15f45d1475b888e 0x1dde2ea88fa8ebb 0x17b43bcc4030d95 0x100426886b08eff) (w 0x1ac65918a0289a3 0xe9a3d0c4010071 0x335c36543a787f6 0x15e45d146cb8be2)) (q (w 0x5f40c780688f73 0x1f5e26785ac8f83 0x19523efc47309c5 0x187c414465585e6) (w 0x195630588850caa 0x2e8c2f886230951 0xc042bd857f1102 0x1f8e61a86551106)))) (q (q (q (w 0x19563f186551105 0x212a3f1c4b30879 0x12e430247f387f6 0x2d9c44147fb8666) (w 0x203631188808fff 0x220a40ac6251051 0x10c2412c61b0d96 0x209207fc0ff0202)) (q (w 0x13fa080c881101a 0x220a406cae5031e 0x205444082f70c36 0x1472080c1011102) (w 0x220a40ac1a306ce 0x182c3ff48258c16 0x20b630b88288fff 0x1a144d348318ffe))) (q (q (w 0x1ef43bd87370046 0x9c4145828d0936 0x5040e782209077 0x16ec2db82a7054a) (w 0x35f421a806b03fe 0xc4456785230572 0x285447188110172 0x31bc13582670d3e)) (q (w 0x1d6408c849b0e56 0x11541c1852f0b82 0x29b20a0c88506f2 0xa0c3de877b11da) (w 0x1f6c41d81410502 0x21f408085910caa 0x20a20a0c831110a 0x20c44428141174e))))) (q (q (q (q (w 0x63c0f58c988283 0xbdc441861d0966 0x314501880b1566 0x1ffc44242a59302) (w 0x21e408082a5054f 0xae641682a58282 0x17ac27380e90929 0x30c24340e98f72)) (q (w 0x12a42478ae9088a 0x2e8c3138402890f 0xbac07485ed090e 0xae4442825d0606) (w 0xe0c1bf81011106 0xa94414814110f2 0x3a615288290c3e 0x8c39c8987134d))) (q (q (w 0xa3441487bd0ef6 0x3a413882890516 0x170443e86550fb6 0x155411d8ab681d3) (w 0xd6c39e88108283 0xa5c32a87db0bd2 0x280c25c86c0854b 0x5043de8497054a)) (q (w 0x6342708039091e 0x3a4425847f07f6 0x1b2a0a0c87d0202 0x5060a0888305ee) (w 0x1a144af8bf70379 0x2e8a152c7370e5a 0x138424788830806 0x212c1fd847f0072)))) (q (q (q (w 0x20a430f810101d2 0x2b3c30142b98282 0x62c034858b090f 0x185c44282b902f6) (w 0x50608081411052 0xa5c50182f70db9 0x40444186271052 0xae60a0861d0282)) (q (w 0xae615c828d1321 0xae444286150281 0xae630a88848283 0x1b061ac817d1c01) (w 0x185c414823b15ca 0x3a442581010572 0x2e6215cc28b110a 0x40415c86dd847a))) (q (q (w 0xae63de80e91096 0x3a4425828b0f31 0xae615c87bd0202 0x15842b988cb1105) (w 0x21f432a87db0082 0x5043bd82b9050a 0x7ac02c80388e7b 0x1661fd84b3087e)) (q (w 0x7ae0be84bb0071 0x2c3443c8059054d 0x40439e844708ae 0x5043bd80e91096) (w 0x187c3bc888280b3 0xfec23984b309c6 0x15cc3bf8882854f 0x21e422b80410ac2)))))))) (q (q (q (q (q (q (q (w 0x40430b8885054e 0xa1443e80e91096 0x16441481410ef6 0x189c32a87db0572) (w 0x16601b80591052 0x2dc463389831405 0x13e2074c28905c2 0x12c44e34101892e)) (q (w 0xa9e0c280688283 0x1fca15cc6251101 0x60415e84e10716 0x1a5c3bd84470c82) (w 0x84c00f8a1b0d4a 0x1f6c43e8b0b144a 0x9143ce84f11b26 0x1643fb8277056e))) (q (q (w 0xfec1d0401f8a7a 0x17ca32ac3810717 0xcdc0e983070ef2 0xadc12289ed0ac2) (w 0x1cf602c87f71022 0xe842c589ad0ef5 0x21e41c087d708ae 0x1de427184b30972)) (q (w 0x14823f9c44707f6 0x212c2ad838517be 0x238c39e87db0fe6 0x1a94348856106c6) (w 0x67427e89ed1436 0xadc122857710fa 0x221402c87f704ee 0x1ef400f81110a7a)))) (q (q (q (w 0x189c30b861f1106 0x287200fc8110572 0x13f629d849b06f2 0x189c15c857b0efd) (w 0x2212290c61f1106 0x189c15c8401090e 0x27fc2d644878c2e 0x180425a84b90f72)) (q (w 0x220c31382b9090e 0x7c30b88850c3e 0x212c2aa82d4890f 0xd8c2918377070a) (w 0x286c35288e3088e 0x14bc42081a10d22 0x1f6c243858510fa 0xae4313801f0a42))) (q (q (w 0x204415b82450aee 0xdc02c87f704ee 0xae61c385ec803f 0xb2c54842d5910a) (w 0x64c2f987e90ac2 0x9dc3d58d0505e2 0xe1630f88af0c4e 0xe142b08ac105a9)) (q (w 0x187c4578627167a 0x2c2440f872d12be 0x9dc2e887371232 0x4f401b88a30aee) (w 0x189c65742d594d6 0x2cf21c2c61f115e 0x2b0434b88db13b2 0xe145e781810f56))))) (q (q (q (q (w 0x1e2413b8cdf089a 0xb5453585910d02 0x228c313861f115e 0xad462e4385806e) (w 0x22141c385f1090f 0x111c53588a3070a 0x189c13b813d05aa 0x336216ac61f115e)) (q (w 0x329c61c83990116 0x17c42b08579056a 0x22421c2c3870bda 0x1422687891a7e) (w 0x189c13b8385110a 0xb543e5861f115e 0x194a1c2c5cd088e 0x117c4428521870e))) (q (q (w 0x8c42bd869310b2 0x228c1c281a10fd2 0x187c4578627088e 0x95a1c2c2d50f96) (w 0x109404583630a3e 0x151c42c834f1872 0x1fa465381a11522 0xad42b085790af6)) (q (w 0x147e1c385f10bda 0x29c01b852f0df5 0xdd2340c1810f56 0x68434084e10806) (w 0x26641d487e906c6 0x22141fd85550062 0x3414053841e8d03 0x2a340cf46a5892e)))) (q (q (q (w 0x17cc3d582ef014e 0x37bc3f4857b0326 0x2464469895f0d4a 0xd942e887370e5a) (w 0x147c44285770a8e 0x189c30f88af070a 0x11fc340419384ee 0x143c4819310b2)) (q (w 0x189c13b851f110a 0xb543e5861f115e 0x95a0c9c8a3070a 0x313a005c00b0012) (w 0x10c216ac54706ca 0x107c204840b014a 0x22421c2c8d30832 0xa642e1851f9446))) (q (q (w 0x158465785ec8d03 0x224405c86568d4b 0x1a944518a2304d6 0x187c31388af006e) (w 0x2614442845f0532 0x17540fd87aa8d4b 0x207c15a82f50fd2 0x6342f4835b17b6)) (q (w 0x22bc576861d0476 0xa64352883712c6 0x261444288a30a8e 0x128c2f688ae8bd3) (w 0x15844c28885092e 0x15d42b384308d4b 0x1dfe23b8a208e7b 0x107c203808b1122)))))) (q (q (q (q (q (w 0x221414c86a50832 0x22ba352c031130a 0x311c3f48573138a 0x1a943d547f39146) (w 0xa643bf46a58fe6 0xddc6c1477f8062 0x2e43128aaf115a 0x11fc4b180f5106e)) (q (w 0x1064251849f115e 0xa643bf8891080e 0xc43408985110a 0x22c4a8851e81eb) (w 0xa6437c8a1501ea 0x17a442c8985110a 0x216435288a30a2e 0x279445740f58bd2))) (q (q (w 0x1eac1f588370c3e 0x20e445140f581ea 0x22ba07ac0f50533 0x1a064e283eb8c3a) (w 0x127c6d3808b1b85 0x11dc44886810f56 0x21644c2888508fe 0x189c41b44778bd2)) (q (w 0x1a961f589630d03 0x1dfe2aa83fb0751 0x18944578963106d 0x1dfc3f9c8ad15da) (w 0x3d41b184770d4a 0x3d62f488590062 0x145c2b9898f115d 0x228c4c2877f06c6)))) (q (q (q (w 0x264c3f482990062 0x11fa14cc7f30d4a 0x1b7c46d82990d4a 0x3d62f4885901ea) (w 0x3d422683e31121 0x88207ac985110a 0x5140ff89fb0b26 0x148c64e89f7071e)) (q (w 0x1b146d68aaf14d2 0x1cd450a88e312be 0xde41b2872b0e5a 0xa661fc87aa8443) (w 0x16bc2c780631b55 0x8ec145855507f6 0xa2c07a892c87c7 0x160a2c9c42f08ef))) (q (q (w 0x99c1a384e108f6 0x7ec442825d08da 0x177414588a30a8e 0x17a61f188590fd2) (w 0x10042d18c9b1931 0xf8c14580f50bd2 0xd6406585ac87c7 0xf8c618818f0802)) (q (w 0x8ec2e985931122 0x1754145861b115a 0x1eac40f89890c3a 0x2d9c41b43e3906e) (w 0x22bc64f83e28b27 0x20dc43588370b26 0x11da2c9c61f07c7 0x70c2aa865308da))))) (q (q (q (q (w 0xe1c31288ad0516 0x22143138593115e 0xf8c07a8789000a 0x1aac6e1808b0246) (w 0xad41418625115a 0x1eac0b5828b04ba 0x1e24002888513ba 0x164c45783e301ea)) (q (w 0x48e0c9893c81eb 0x128c231869b06dd 0x64e04d82db0aee 0x20da1f1c8390ba1) (w 0x150446844778246 0x17a609188048b47 0x20da352cb69138e 0xda352c6a51a2a))) (q (q (w 0x158441b86ab99de 0x228c2f885ed05fa 0x356440f89c7100a 0x1a943e547f396d2) (w 0x11fc27046a58fe6 0x30e41b847f38302 0x1fce1fd87f28fff 0x165a405c3690861)) (q (w 0x2d5440f45898b12 0x177416182db1866 0x6842b98baa8587 0x8ec40683529063) (w 0x25841a9483b851e 0xa3c27f880d02fa 0x20f60c68358901b 0x211e45583031001)))) (q (q (q (w 0x213e17582f7100d 0x206c3c8823b0ea9 0x1d563d8876f100e 0x2c9a42dc2271a55) (w 0xfec270485d88fe 0x120a430c34f10bf 0x218e27c84e507f6 0x5340bd8acd00d1)) (q (w 0x22b425484b509ca 0x21ae22f888090cf 0x21b63c280051101 0x21c60cb85531435) (w 0x21b243aca830bd9 0x2edc436c47f069e 0x189c13b84471436 0x62c1fe803890f7))) (q (q (w 0x221c567874a910f 0x12a45cb488b8966 0x62c27048938806 0x2e5c22b83f70f0a) (w 0x53425984b5111a 0x3f442a43f7888e 0x223422684551102 0x215244bc4b3096a)) (q (w 0xf2c1f882b910d6 0x349c104806890d7 0x1e14446817b0e96 0x22b43138005089a) (w 0xbbc08548998c2e 0x2a242c0812d0296 0x220444dccb51872 0x138c4358b971132))))))) (q (q (q (q (q (q (w 0x111c1fb889709ca 0x34c44498617115a 0xed444d43f78c4e 0x189c30b886690d7) (w 0x220400287851a62 0x34c444984e510d6 0x2b3c30248678c4e 0x2e5c1e585ec90d7)) (q (w 0x34c444984e310ce 0xfc41cf48678c4e 0xddc42a83630a56 0x30ec32689510ba2) (w 0x230450a88f90e5a 0x225e2bb86910d32 0x18cc40d82ef0fc9 0x4b40c84899951a))) (q (q (w 0x109c2708031005e 0xae44c683cb0752 0x22345cb88971102 0x134c25c84b3096a) (w 0x185c456833710ce 0x2c1c29586271126 0x230439685d1176e 0x9dc698889f1132)) (q (w 0x2edc43683f70aee 0x2264460872d0ba2 0x189c13b857707ee 0x21ea1fbc89f1a62) (w 0x1f9440d81a1048a 0x227c698830505e2 0xe343c24867856a 0x1e9c053809b1102)))) (q (q (q (w 0x219e1fb862710ce 0x1e9c053856f1101 0xfdc0458d310c4e 0x26a45db486d90ce) (w 0x2e3c50d80b9160e 0x134c259888d089a 0x143c2818109ca 0x1a4450a84291102)) (q (w 0x206c0d082451082 0xc141e682f10fca 0xfdc045886710da 0x34c43138277056a) (w 0xfde44f8617115a 0x17c2433c3fd00d1 0x34c4313886d9126 0x88401b43f787ee))) (q (q (w 0x74c183487b8ba2 0x62c0bd8068912f 0x1f8e23687e29133 0x17d244dc561187d) (w 0x74c35345f5870e 0x7040708b108d4f 0x185445648a58526 0x22ba45bc623116b)) (q (w 0x22f630988b995da 0x1fa4463c2bf14bd 0x22b4402881f1146 0x233e0cf8790919b) (w 0x2292070c85b01c1 0x38427f82930dee 0xc423f80f681c3 0x1c2e122870a8def))))) (q (q (q (q (w 0x22960c6838d01f1 0x2b9234ac69509c1 0x1e860c6883d0f42 0x155a463c245118d) (w 0x35cc40248d18802 0x237620084e091ab 0x13bc24788df95ca 0x28bc11e8a6c91d3)) (q (w 0x23ce2ab81c691db 0x2b8a47ac1ff0a15 0x185c44848fb8526 0x35d2481c0e11056) (w 0x2416015805d0526 0x2cec0708e091055 0x34fc481829314ae 0x241e30b88049207))) (q (q (w 0xa8e15185b90551 0xaa630b8a6d1009 0xe9e018847f074d 0x2014308856f1005) (w 0xa4c07c818b14da 0x378a2b7c627071a 0x109c47d8373060e 0xc41c680e1070e)) (q (w 0x18461498c768b73 0x16e4484c60b1005 0x15bc30888050c4e 0x23ec1da8a2c8b73) (w 0x109c6e88373026a 0xa4c0c083f901e6 0x10aa308c031071a 0x16e4031822f1bba)))) (q (q (q (w 0xc4313838d0c22 0x5ec079422f8ade 0xac11780690182 0x189c1c682930ade) (w 0x15be01582a8845f 0x72411ec23d1c39 0x726154856f0526 0x1a522dcc3fd11a1)) (q (w 0x7242dc838d047a 0x30406d8d750552 0x8bc056856f12fe 0x138206dc6270526) (w 0x21c07c8695025e 0x1d0a097c18b0056 0x195c37485610cee 0x35c407780b9086a))) (q (q (w 0x112c2988379025e 0x21c4a3829f0fe2 0x27fc20083810b8e 0xa4c3128801006e) (w 0x1fdc20387fd085e 0xac02e80db1206 0x241431382a90316 0x24dc13040db8552)) (q (w 0xd8c1c540ef851a 0x36ca097c97b0ab2 0x147c0e4c8d3051a 0x117c1b28ad70e5a) (w 0x36da117c281051a 0x62c0a480f706ee 0x22b207bc069135a 0xa346c286250caa)))))) (q (q (q (q (q (w 0x1cb40e483631abe 0x357c448844d0ba2 0xa04387822f10b2 0x189c3e580ef0a92) (w 0x3be1468d651146 0x72625a84a909f1 0x19c2117c555074d 0x29c4d2423d9432)) (q (w 0x236c28b42a98892 0x12dc27c438b8d2e 0x54e0a98494874f 0x112622785731911) (w 0xd641a98187061d 0x99466d83588897 0x2cc214444f851e 0x15942b880548adf))) (q (q (w 0x15960d08b7280ab 0xd622b8c6dd15c9 0xfe427245b98f82 0x1daa308c181071a) (w 0x12b4212465581c2 0x9f432a87ac8caf 0x173c3ea465584f6 0x113422f876b0fba)) (q (w 0x100c2548cb08cef 0x71c47685568d2b 0x185c3f48a6d0056 0x155e066828d0fa2) (w 0x170c2038d8f02e5 0x1f542a9828108be 0x15a387c2610116 0x1c3c3ee837f0c4e)))) (q (q (q (w 0x155c3d680cd051a 0x1f343e886170fd2 0x1c3e6ea80cc8aaf 0x72427084031961) (w 0x189c23f889907fa 0x1fa43878331159e 0x129406687d10c2e 0x1f322abc7cd0aae)) (q (w 0x1e643f2470f91e2 0xa2c30b86250fd2 0x65426d8a888e87 0xe1c3ee82671bca) (w 0x1e66223846908ae 0xdc29e8a2b04d5 0x22c3cc816b0506 0x296c3c68261192a))) (q (q (w 0x1f6c3a187ad0ed6 0x1e661fd84e28e87 0xe1c468c34f0851 0x1d0c35a82590c4e) (w 0x155c3ed87d10e1e 0x17ba35ac4a50f9a 0x1ad2387c5f117de 0x189c3f146b58e4e)) (q (w 0x96455d474386fe 0xe1c29982b9125a 0x1d0c064862711f7 0x1d0c478876a8e87) (w 0x241630b87e88e87 0x1f6c3e886b50e86 0x34022abc7cd0aae 0xa8235ac46d0966))))) (q (q (q (q (w 0x2cd2150c7d10aae 0x13e22abc605096a 0x1804544859b024a 0x1f941838b35096a) (w 0x189429982b9070e 0x129430b86270246 0xc1e150824b0fa2 0x8ba252c61f0fa1)) (q (w 0xda41e2422f8702 0x19cc2ed85d9075a 0x234c4af8dcd0c72 0x1cac39b872d1232) (w 0x1f4c3a888390ba2 0x1f4413b80a90aee 0x11341508245080e 0x21ea054c0cd1206))) (q (q (w 0x2a43f043c58a8e 0x1f3c4da83070fb6 0x1eb43e882a10496 0x46447a84fc8153) (w 0xa4c63789048233 0xc1e3d680a90fa2 0x1464123800b1aed 0x6a2005c24f0a3a)) (q (w 0x6a6291852703fe 0x18bc35d867906f6 0xae41968556849f 0x185c31381230c4a) (w 0x1f4425287e70aaf 0x3343ed80a90542 0x11b421240a9860e 0x113444587dc860f)))) (q (q (q (w 0xda252c44708b6 0x1f4413b85d999be 0x1f8415081ab19d2 0x230c56046798152) (w 0x1fcc252878d0ba2 0x33a42a486790faa 0x6ac13b85770fc2 0x18943f286270152)) (q (w 0x1f4415086170246 0x1f9c3138695019a 0x2e42066c7d10c3e 0xae43e785610d56) (w 0x1f9c06687db0aae 0x2a430f86270c4a 0x17b2054c7d10542 0x2cd465880cd897e))) (q (q (w 0x1f541478daa8543 0x1f744f684fd0f5a 0x32d427384e90ac2 0x1f3c12287e10542) (w 0x25e415a82e70b0a 0x15dc48980370e1e 0xa8605485910caa 0x12d4150861d0fcd)) (q (w 0x1f6c05483230c0a 0x1f7427e87d4894b 0x1d2c3e0847b10c2 0x31844bc8585006e) (w 0x2a419186550aee 0x1f9c2528cb10c3a 0x2962150c7db0542 0x10b4212808b088e))))))))) (q (q (q (q (q (q (q (q (w 0x15043e782450aee 0x14cc3f082b505ce 0x186c23d87e7131a 0x1f9405486550c46) (w 0x2b8c4b085b8894b 0x12922abc323051e 0x1512252c7db0542 0x186c3f345458ad2)) (q (w 0x15a42c08cb48ad3 0x2d222b4c7e51962 0x15a43ed467985ce 0x1fa2150c4a50542) (w 0x131a252c2a10c26 0xef41ca44c78542 0xfe443043bd8782 0xfcc0f44569830e))) (q (q (w 0x1dac01b87cf0f1a 0x15dc07085951a2a 0x22721f9c0a90caa 0x33a450d469588d6) (w 0x1a543b5818d08ca 0xad417e82450f1a 0xd641a987cf02c2 0x154c054865516da)) (q (w 0x9b405446958f5a 0x1a146748d6c84db 0x1dac2358ad70e6e 0x1a541068a0304da) (w 0x1f9405486550aee 0x9b63ea83f30f5a 0x26c2338dfb0571 0x246432389c10f1a)))) (q (q (q (w 0x1dac2358ad70e6e 0xfcc3d6826d0522 0x2a432a85770faa 0x136c22b87dc84db) (w 0xad42b08b351522 0xfec29985ed09c6 0x18543f28387069e 0x19543f08ce90a92)) (q (w 0x131c3f3826d0152 0x1f6c15087e9094a 0x63443043f38f5a 0xfcc3b58615070e) (w 0xa843f4826d0152 0x12943f284c70fce 0xd3c2b743f38fb6 0x345430a83870d2b))) (q (q (w 0x1f9c13683f301c2 0x92c3ed84a5098e 0x9b615087e90152 0x1e321f9c60b0fcd) (w 0x1f0443044a59382 0x182c3f38615070e 0x184c3f480a90fca 0x131e3f480a9063e)) (q (w 0xe343b58b850949 0xe1c3e0840109c2 0x246430987e50c2a 0x2b9418f873707e6) (w 0x1fa405483170f9e 0x1f842238afc894b 0xe1c2bb840109c2 0x184c3f2860b0fce))))) (q (q (q (q (w 0x1f5425286150f82 0x9b418f8ae5098e 0x2a432a82a10fd2 0xbdc5b8426d8fb6) (w 0x182c3e087e50fce 0x1fa418f86150c26 0xa863e680a90646 0x9b43e682d304da)) (q (w 0x5f4501426d8152 0x1f04501835a894b 0x1fa430986150fca 0x99c18f83210646) (w 0x7dc27c44c78152 0x16c42d785eb0b0a 0x1d1439685d10a56 0x29c12886911182))) (q (q (w 0xbf43f2878d0802 0x9141f986130c2a 0x16fc13680a90caa 0xd1c15082b50bae) (w 0x1fa43e784c7068a 0xc44191831715ca 0x19da0fbc0a904ce 0x2a4223846308b6)) (q (w 0x32b4270425184da 0xc845728085110e 0x173c1aa835b0646 0x3e2150c18d08fe) (w 0x17c01680f711fa 0xd4a1f9c40708fe 0x7da252c355094a 0xa140dd41f784a2)))) (q (q (q (w 0x14241b741bb8aa6 0xa3c3d6827104da 0x1f342bb82910ed6 0x131e05481f70512) (w 0x15842f283b30fcd 0x152466a82570cca 0x1cb448c87e11616 0x9c412884c70e6e)) (q (w 0x1dac050828f0f5a 0x7dc14487cd0522 0xd5a054c26d0152 0x11fc01c41f79406) (w 0x375c2ae425187f6 0x2cd42f9426d8816 0x14bc57d897a898f 0x154e05784268a13))) (q (q (w 0xdb4004800701b1 0xdb623684288013 0x139427084b910cd 0x55c276455d8f82) (w 0x10fc4d741578926 0x10fe23984b30e96 0x231211cc85b0471 0x126421844ed88d6)) (q (w 0x19560d0851a8bcb 0x26233bcc9f103d 0x266228882f0a8e 0x6842b68af71081) (w 0x31241b1882f0a8e 0x349404c882a88a3 0xd244174099848a 0xad404c87710d57)))))) (q (q (q (q (q (w 0xc0c3f682f1100e 0x1aac403409985fa 0xbf418187ed05e2 0x20ba355c0a91252) (w 0xe34228470f9082 0x2e7c15c44518ee2 0x2b41c68c3908a2 0x1fb404c86ab0ee2)) (q (w 0xbc418182fd100e 0x312204cc0a91252 0x6041c6894f1bb2 0x114605684c30c22) (w 0x2ce42f68c83173d 0xe0c4198073015a 0x2cc422846ab8986 0x1aac03983830c46))) (q (q (w 0x296c3f644518132 0x270404c827108a2 0x1dec13e8bfa8133 0x20a417e845181c2) (w 0x25943bd46ab84e2 0xbf413d82850fee 0x20a435587bd0e87 0x1d1668a88288d57)) (q (w 0xafc3a8c24510e1 0x340c365881108ca 0x1ef402c87f705fa 0x26441486ab0e8a) (w 0x184c44240998152 0x24644208811163a 0x1643fb852d0e06 0xdc41482fd10fa)))) (q (q (q (w 0x49c2f9452d8152 0xc5c50187b906ae 0xbf41958ab10dea 0x1cdc48c88411022) (w 0x49e43e80590fee 0x49c2e881591619 0x14bc02c87f70aee 0x49e44082fd10fa)) (q (w 0x13842b0844718b1 0xf340c383fb0be6 0x68401b852f024e 0x16443e87f70aee) (w 0x212c054852d1102 0x49e41482fd0132 0xbf43a184510f79 0x49e414812704e2))) (q (q (w 0x1952195c0410f5d 0x24a409344518a82 0x1956039870e8a5b 0x1cc355c509006d) (w 0x30e41b1844708fa 0x20bc0d085771432 0x17b45cf83030fda 0x1b2e17e84c30c46)) (q (w 0x1dc403984691151 0x15840d086cb015a 0xad426185ed105e 0x1b2e17e83030fda) (w 0x20cc46d85410731 0x321c43080730d2e 0x444045812d015a 0x201c12282b50986))))) (q (q (q (q (w 0x1b2c15c856105e2 0xbf418187ed0342 0x604138885c8deb 0x2be432a88410f66) (w 0xd8c22887031232 0x1bd461c8427173e 0x201c12282b50986 0xbf418187ed05e2)) (q (w 0x1b2c15c8561069e 0xbf441182fd105e 0x2a404c81270a5a 0x9ec2bb87ba824f) (w 0xa9e0bb82a688a3 0x15d40ef80ff023d 0x236c6c68c9d0346 0x107c37186df0cea))) (q (q (w 0x1062261c36508be 0xe12296c409093a 0x159c46983651776 0x193c33e43858aea) (w 0x7f2327c1a90722 0x102421841fd8402 0x622100c4190816 0x103c02d8435028a)) (q (w 0x540d4850b0cfa 0x17041bc852303fe 0x103e2a388148313 0x14ca21ac46d0879) (w 0x185c110450b85d6 0x195639588e3002a 0x11542e0833f0a11 0x16c0a28500867f)))) (q (q (q (w 0x62433e83610422 0x7fc00a84550352 0x66c1bc85c10a46 0x6a202dca690a8e) (w 0x189430b85870cfe 0x27dc361895f1b2e 0x29a429181ff00b6 0xde422a85c10a8e)) (q (w 0x19441c8405b8336 0x18942ba828307de 0x145c1c789f70936 0x238c4af86c50e56) (w 0x189c2a387070e1a 0x193a0a2c37908aa 0x197c395849b0506 0x51402d86e9142a))) (q (q (w 0x11542e085470336 0x1b14327405b86f2 0x1c04140828311c6 0x16c28e85090df2) (w 0xde422a85c10a8e 0x79c2af858680b7 0x185c19e871703c2 0x148c312867b03fe)) (q (w 0x238c34481a914d2 0x1be4381801d0006 0x103c19f8b530a12 0x17042a3805b0346) (w 0x35a001c37908aa 0x191c010839300ea 0x8639a86c50e6e 0x16e17182fb1039))))))) (q (q (q (q (q (q (w 0x1f1203ac8d51145 0x188c45641458136 0x68e14786c9101a 0x9f4460872d0e8d) (w 0x20c647852b170a 0xd4c3d5831f15ca 0x68c11d86a509fe 0x1e2440f88050aee)) (q (w 0xa3c36480e101ea 0x18da041cc9f101a 0x185404141a3970a 0x210405482fb101a) (w 0x9f40a787371232 0x1e3a0d4c0e10ece 0x17c20d4c1a913c2 0xc9c4b041e19502))) (q (q (w 0x2a20ffc35506b6 0x2e0417d878f1082 0x6a60d487a28423 0xcf613e80e10ecd) (w 0x6a60d4861b0f51 0x2a219fc2fb0151 0xd8615a82fb00a2 0xe4629e8ce11435)) (q (w 0x34ac192822706a5 0x2582113c29b03fe 0xb8c054429b8972 0x140625f8a968727) (w 0x148e3c782fd19d9 0x2a22afc14d10d5 0x2ff46d64637846a 0x171c1bc8a1511c6)))) (q (q (q (w 0x194613684188c9f 0x234c4af8bc304d9 0x2f4c1ca86c304db 0x8c2a5846106ca) (w 0x257c5e186508cbf 0x152c230836511a6 0x152e5b080a888c3 0x200a328c2e70a65)) (q (w 0x276c3e0467b8c3e 0x10fc402467d86ae 0x11a433d87ed1212 0x11ac3f884570ff2) (w 0x19fe1cb84e28cf7 0xe1c21284b3087a 0x10f6346843c8d97 0x1fe421283970d51))) (q (q (w 0xfec3544397870e 0x19ec1cb843c8d1b 0x118c3fb846b0fe2 0x111c23484570ff2) (w 0x10f644c8038872f 0x19ee2dc829b0c09 0x2d2c0e483fd0675 0x12e401c433b8f82)) (q (w 0x1574201833a8d53 0x1882374c47f0677 0x18860c686e90412 0x11fc31082070675) (w 0x2e941e6879a8677 0x18842018d548c43 0x1ba600287808c43 0x17f635087490bf9))))) (q (q (q (q (w 0x1882289c3fb0a25 0xb8c1ab46a18956 0x36c68746f5846a 0x1742383c2830eda) (w 0x10f2386c0370b82 0x17045fa443d87f6 0x1c5e04a873c8e1f 0xee428b83630cad)) (q (w 0x1d1623d83b88e87 0x15461c385510151 0x2fb23a4c98b0151 0x111c270886107ea) (w 0x1e364cf80a88ed7 0x2a20f9c1f30151 0x9c42dc4237846e 0x180c2c2858b09fa))) (q (q (w 0x1df450187ad8646 0xdc39384b30972 0x18743b883230c0a 0x100c54b47b98c3e) (w 0x244c25a87bb8772 0x1e041b285648f9b 0xbec3b780a9048a 0x14ec66b83e7056a)) (q (w 0x2d143bd80370af2 0x325c3b388cb0eda 0x23922b2c579019a 0x1c3c3bd83650342) (w 0x194c3b687810152 0x12145058b4106f2 0xee427386db0efa 0x25e42c287cd0aca)))) (q (q (q (w 0x14ec1c183231226 0x1f8c3bd4565806e 0x6840018cdf0efa 0x194e13b838306fe) (w 0x941ca83bd07dd 0x18bc03586d50c96 0x2f2c28b8d0d0286 0x234c4af86c50efa)) (q (w 0x67439687350442 0x117c66f8a35034a 0x2a42bd82b90ef6 0x1c9c3a687730ca6) (w 0xdc29d85910bee 0x15943b882770c4e 0x2a2012c7b90f0e 0x1c7c15a8a910342))) (q (q (w 0x1f8c29985610af6 0x941b2877b0572 0xe0c01b837f0a76 0x15943b882770c4e) (w 0x963c087b90f0e 0x1252110c5110bd9 0x5043028ca9032a 0x15e41dc84b50952)) (q (w 0x189c012876d0442 0x1ee43c385650ee2 0x65603d8038804b 0xef61d484730701) (w 0x16641dc84b50c01 0x14ee28885ed0af2 0xee425a859b0c01 0x31b41d145658af2)))))) (q (q (q (q (q (w 0xd3c239807b0702 0x943028775159e 0x159427181c90a76 0x17b42bc83b9096a) (w 0x203459740258a22 0x14ee0c78c308747 0x246420280a304a9 0x91437c87030d3e)) (q (w 0x1dec2b082b88147 0x1e040d08d8d00de 0x282c3b68b410152 0x1e2430b87710a22) (w 0x1ac0518037004a 0x1dcc1ac831115ca 0xbf43b382b50e9a 0x68428782e70ede))) (q (q (w 0x1db411d80a90f02 0x14445a08a0b04e2 0x943c486170ee2 0x14ec3b8406f8eea) (w 0x28e01287890c2e 0x28c1ac857100dd 0x185c3b8823b04e2 0x1a4a037c0250f12)) (q (w 0x1dc4051c23b0396 0x31743bd41cb8c2e 0x151c50d844708be 0x1a5c46d81cb0eea) (w 0x91415a806f1082 0x68428782e70ede 0x1db45a080a90f02 0x185c3b885111416)))) (q (q (q (w 0x1e0a037c0250f12 0x11443bd842506c6 0x152450d84470eea 0x1e040d08245056a) (w 0x2304396869711b6 0x2d040548769144a 0x2cbc28782e70ede 0x1444505876d00de)) (q (w 0x943c486170ee2 0x1dec32b80fc8397 0x25ec49583630826 0x111c46d81cb006e) (w 0x289450d86910d2e 0x1bc3b48b2f0a92 0x2d0405487810342 0xb9c3b78245056a))) (q (q (w 0x1444505876d0a1e 0x943c486170ee2 0x1be15f8050804b 0x1dc401286250f09) (w 0x72e2a6833881fb 0xda19cc4b31225 0x1dbc122878106c2 0x943c2850f05ce)) (q (w 0x1bb45a2436181fa 0x231c01b453b8116 0x1e1459785950ede 0xe8c17d80a9004a) (w 0x1d9a2a6c0fd06c2 0x17b45978d150a76 0x160407e83610a22 0xd841d182fb0a9a))))) (q (q (q (q (w 0x9428885ed01fa 0x13940be810a81fb 0x1e021b0c4db092a 0x136c27240fd81fa) (w 0x3f607e876c8a77 0x153607e86170cb5 0x143c17b86250ee1 0x96012878501fa)) (q (w 0x9207ecc370151 0x188c3c2450f8c4e 0x143c65987708acb 0x195e1478c308ca7) (w 0x1e2432dc6150049 0x35d405446538ca6 0xb9c439876e8db7 0x9144f680368ddb))) (q (q (w 0xb9c3b6876f165e 0x15846f382b505ee 0x194c3b4850f0ee2 0x194e3c08bf10bda) (w 0x185402181f10f11 0x1dd401b8b3d0ac2 0x1a5c47c88db1496 0xaa4385877d0d32)) (q (w 0x2a412280a70342 0xad417b82fb0eda 0x1e04329877b004a 0x1d9c64f876f0476) (w 0x10e28787711a2a 0xd4c572807b0381 0xa3c11d804309fe 0x1db2021c50f0ee2)))) (q (q (q (w 0x1d9a0f8cb2116ce 0x17cc1d980a700c2 0x1cb44af8b3d0ac2 0x9c414485d10eda) (w 0x1c9c32d87890d92 0x15243bd8025161a 0x1dc401b80618ed2 0x1da42a481f10dda)) (q (w 0x143c3b887810086 0x15940128653161a 0xc040544043804a 0xaa630b877083e3) (w 0xbec11a87191681 0x143e63087c0846b 0x159629a84a716b9 0x21e4442843f177d))) (q (q (w 0x194e23182fb0a66 0x20dc41186cb1051 0x11ac22386531056 0xe1c346465388c6) (w 0x1a366a2879e8cb7 0x13ba376c0590fed 0x21842718c3902f6 0xfec23f8387015e)) (q (w 0x1d3617382ac8e33 0x1343c987f31045 0x1dd65ed80a88ee7 0x1a8a3bec18d052e) (w 0xc0461a85f10952 0xc9c0b285b88d47 0xbec4d8478380c6 0x22aa17dc05d0f06)))))))) (q (q (q (q (q (q (w 0x2bc1b6478395da 0xe7403f80348f73 0x2b4270842701e2 0x135a01ac38d07f2) (w 0xe5c3b640f19872 0x1f3648187b2872f 0x240c3df8d290f61 0xdec2c3870e8f9f)) (q (w 0x8e611c88528fa3 0xfdc3e9c0e11065 0xfdc6e188008fab 0x1f5440047d38fa6) (w 0x1f4e3e980ab0fab 0x1f6e40083f71065 0x20cc1fb828b1001 0xf4c03c804e8fbb))) (q (q (w 0x1f7203cc42709c2 0xc9448e43d3851e 0xf4c419873105fa 0x211c12f88808fbb) (w 0x1f741fb80051002 0x97e3e987850bba 0x1e14002827f1101 0xf4c12e427f8fa6)) (q (w 0x31dc39847dd85ea 0x1cc61e9827f1066 0xfdc419861d030d 0x97c45587311002) (w 0xbe4191835084bf 0x97c1e980a91296 0xf4c0ff4351866e 0xa6c225473184be)))) (q (q (q (w 0xa6e30e83230c0a 0xd440e9873105ea 0x270445583d3053a 0x206c172884886a3) (w 0x9fc400435186a2 0x9fe1a8883307ee 0x220400287dd1065 0xd463e9878504fe)) (q (w 0x74c17e829b1155 0xd4466e863f03fe 0x9fc44080051066 0xf4c3e9878504be) (w 0x22d212fcaed03ff 0x2e44b4427f83fe 0xfc4027429b81a6 0x57442a813909f2))) (q (q (w 0x25844a5834902aa 0xd6c40d889f045a 0xf3466e891d1836 0x22ac17e827f030e) (w 0xf4c3e9878504be 0x1f74400415d866e 0x185c419415d82ba 0x5760ff88ad02ba)) (q (w 0x16041e883071259 0xc3406483870bda 0x261440041ff82ba 0x34c212fc83307ee) (w 0x97c3c281ff0602 0x7fe41983f71002 0x138212fcd311065 0x9ac06f80851126))))) (q (q (q (q (w 0x22645368dc3145e 0x1e14456825f18ee 0x7fc44080050c2e 0xa2c41983f71002) (w 0x277c41983f71002 0x189c41983f71002 0x230c1b740859066 0x7fe13e8b8501bf)) (q (w 0xa3c1918c770cf5 0x7fe2bb81fe84ff 0x20045d38b670f05 0x3843c288b103fe) (w 0x1e9c40d8881010a 0x11d4272435182ba 0x227c44d85ec87a3 0x11b43c185cd070e))) (q (q (w 0x10dc059444b911a 0x10de04280e102ba 0xd442e884570895 0x236c13e88ad0b7e) (w 0x2e14460872d0d2e 0x1e140ae87a71036 0x227a1a8c08501c2 0x2e14460872d0e72)) (q (w 0x1e140ae87a704fa 0x206c042885501c2 0x1e0a225c8ad0b7e 0x9fc225880113c2) (w 0x1e0a21bc085086e 0x21413f84371706 0x20044588350886f 0x9fe042827f086e)))) (q (q (q (w 0x16321a8c61d1155 0x1854456832318ee 0x216042827f051e 0x2141fb8c951001) (w 0x10de64f883284ff 0x9fe1e9808504fe 0xa0c4008a0f1065 0xf4e042827104fa)) (q (w 0x9fc12f88b30109 0x1f1455683348897 0x2c7445643358342 0x26c19a80a905c6) (w 0x9fc455889f07a6 0xfdc419815d0f4e 0x182c042844b1002 0x97a0aec27f1156))) (q (q (w 0x182c45685dd0dfe 0xba4054425f810a 0x1e1412f87d484ff 0xfdc21b425f82ba) (w 0x35ac40042e3810a 0x21412f88ab05c6 0x21601b815d0f0a 0x80a0aecc3d0151)) (q (w 0x2f1c10781a703fa 0x2e9c57641fd91c6 0x80e44080051066 0x22040028b671065) (w 0x20ca101c2031156 0x222a107cb670c4e 0xa3451b425f88fe 0x11342e882a507fa)))))) (q (q (q (q (q (w 0x11fc12f888d0702 0x8640cd8cdf10aa 0x22b443683010152 0x1e1444086170502) (w 0x2143e3853d0406 0x80e107889f0b82 0x80c41988931415 0x20ca101c037041e)) (q (w 0x22ac5768d31174e 0x2514054420f8406 0x97e0e983088433 0x2a2171c2f30151) (w 0xbb405442e985fe 0xbce17c80a885db 0x2a2118c2310151 0x15ec05442ef85de))) (q (q (w 0xbfe2be80a885f3 0xc32180c1d3061d 0x7b4054430983a6 0xc362bf80a883db) (w 0x902025c04b0151 0x74c027424183a6 0x8b611680a8809f 0x160a182c3050151)) (q (w 0x88c054430f83a6 0x89611280a88447 0x2a2022c0450151 0x133c05443359332) (w 0x10de39480a887a7 0x2a2225cb410151 0x74c10e44cf94ce 0x15ee5ee80a8843b)))) (q (q (q (w 0x2a22bec8090151 0x33ac054457f9976 0x160e4a980a88b03 0x2a22c6c1d31369) (w 0x373c05445cd904e 0x19ee4c980a88c7f 0x2a2394cd930151 0x268c054407d80fa)) (q (w 0x141e0e985068e63 0x19c23c1c8d70151 0x4ac054467183a6 0x19e03380a88257) (w 0x5920fac1f50151 0x2ed4054416583a6 0x8ce11980a88fa7 0x2a23eacd990151))) (q (q (w 0x74c46645d38ba6 0x1d763ae80a88fbb 0x1d23ebc7d70151 0x16c054407583a6) (w 0x2660e9809880b7 0x49a3f0c1d319c5 0x74c11e412783a6 0x1bd637a80a8847b)) (q (w 0x2a211ac2350151 0x1a8c05446538ca6 0x1e60e980788153 0x20ba0e9c365117d) (w 0x301406b46a38dd2 0x1a8e351887c81af 0x1ba620580950835 0x15dc3b880730e71))))) (q (q (q (q (w 0x108e21189968fcb 0x25414380010d39 0xa1e053809d014a 0x160620881270b01) (w 0x20dc3c480e10f95 0x1f1e04287c68d3b 0x298a3f3c24513d9 0x14441453f8a7e)) (q (w 0x22c47047e98f0e 0x20f447487a09013 0x1e860c684171406 0x3b2408c2ff16f5) (w 0xb7422440ed8ae6 0x7ee16e81fa8893 0x20564b8818f1811 0xfd429a8c0b09c1))) (q (q (w 0x206e2128373076a 0xdc2413c6a5115d 0xfe4271842709b6 0x111c045809b0f56) (w 0x221422b889107f6 0x324390846908c6 0x8cc14787ca908f 0x95c0d187c5033a)) (q (w 0x1f2429c8a304fa 0x6841b183770d06 0x161459e85170e1e 0x155434985af0ac2) (w 0x236c39683190f96 0x1a4434b88c111c6 0x15a450187ab10a6 0x111c091883703d6)))) (q (w 0xdc451852f07f6 0x118c44284571122 0x211c064872108d2 0x118c442865b115e) (w 0x32439084571122 0x3ec44708d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(1,31133566489232894897692717),(2,5704785945),(4,53839413121880952480991123080560771097),(5,484613267882874779290760421761296852353030),(6,31435797881070761627820037),(7,30528513220557679190515737),(8,387334858533429264),(10,1612353544764841991),(13,980482362844958496334863867910),(15,116560715481153),(16,7646725938703912680364658110152721),(18,139098422247448),(19,9740205143287027277828),(20,13134590743870720811049),(25,7379526388583622705296),(26,64381498721150032273391712),(27,102),(28,999917878492004448),(29,742796666782169733297973993489),(32,32644797613786116519206953),(33,16979787800),(34,86321394720812),(36,257518126753252138585554264105),(37,112710479093804),(38,995364242830393397),(39,112159850864685),(40,279805582444863568485305172013),(42,170159794863442958443141830302366125146118),(43,1148536115768270944),(44,14228562004),(45,869298640253304876),(48,42041135715435619511182061322308452376),(50,93089354384378223936118804),(51,869297544768987180),(52,11678236816),(54,31435318207185748417224740),(55,279805582444859064885677801517),(57,105563317280821),(58,107603769972654316073050157),(60,544758907138860143645020651565),(62,76775681443674965940805657),(65,1139516821214666878),(66,16107511920),(68,1134990127547465752),(71,11363464596172608577555),(72,2693490376279687766041),(76,9334759612622918123565),(81,881486153168282942410786078756),(84,9334917291937733541932),(91,12544781373947945590866),(94,12544348967910376710169),(95,15238087030073197387846),(101,17047609535),(102,139104060350669),(103,1217083241523612116457764746854408),(107,19607898005298982870083118720111263752),(109,810740851927425076),(111,11400619319488841973785),(112,12953395353),(114,8892199942722308677728),(115,104464410419349),(116,132504104689845),(118,309515538445300130192728293405),(119,9371761233346251702337),(120,626469296703167398003763314732),(122,139650124816510),(123,31242006252049084006628522184117103500211864133717),(125,1134993426082119724),(126,139104395632684),(127,262466260354309242285340016644),(128,999913477223743581),(129,7221280614359363798183568682098724),(135,76776124444776256321691673),(140,19608202276106870013130157546201563140),(142,11363757331797856657444),(145,139646432976949),(147,1139497023025184813),(149,869298094524858412),(151,484600808642291793779224088285675831164964),(153,107598235323379625314517013),(155,9335038892430503157908),(158,139646433304617),(159,626433326916719717050292305940),(160,139102919237789),(161,119989614136321549866778630),(162,93091014604860054992822297),(163,1693493103774072873),(164,65289410742128094764662880),(166,999920078052008032),(167,206718655463452),(169,999920078253449367),(171,122609909063777),(172,132504104698009),(174,12953493548),(177,98966248267805),(178,1080961228623568941),(179,3800452665383399792696),(183,860288695240237192),(184,124828379740948733373333577),(185,292185284589669533260483854356),(187,88521357631584),(188,121510330728544),(189,88521357598816),(190,106113677910112),(192,88521223381088),(194,88521223315552),(195,106113677893728),(196,3992298914096982637449737681395622615657349124),(197,88520954880096),(198,106113677860960),(199,106113677795424),(201,37782769168561251505381401),(202,8191327260605494141024),(204,732894659248524229666949767173),(207,837725059920863261),(209,1387210943368503321),(212,7121204406558403289116),(216,131953878114362),(219,1144000625471078444),(220,107598567364772951415431209),(221,10920801276951391404057),(223,14832803936),(228,9408979008708079255648),(229,13872483030313724354616),(230,8892402629995180646576),(232,1143983578477330460),(233,31435797944143149596442644),(236,64684615655795272844836909),(237,6247507091655086537228023666982940),(240,139102516641820),(244,13872483024815360770073),(246,129754989985836),(247,762635144131125214635050311716),(248,139100905971756),(249,12550643756),(250,9408924951215678365740),(251,8892199942722308800670),(253,309521885896220992542704246813),(254,562195653982816239419877584566285779673124),(255,3837305605739063255065),(256,56494339984084478408307034383961866244),(257,1139542661348630640),(261,139101174456429),(263,131955623895152),(264,51180409765250967644386457563011940380),(266,732894658104826098746225098777),(268,106115221594156),(270,864753254150807593),(272,16980476000),(273,106114751782956),(274,132503030849580),(275,1148524020469407897),(278,106114751733804),(279,8892294524360522408032),(280,132503030800428),(281,7121285486749086908460),(282,1139543210634780716),(283,1085498365838499884),(284,1139516821147558041),(286,8744743096367864512557),(288,7084346957107299483693),(289,106115691192416),(292,15385134061505196023827),(295,487303957653347347611106031544282845855748),(296,8892330553156937392224),(303,9298023808194401697837),(310,567611759321180185634636689938079377858566),(319,102816686710828),(323,210469756315978256719995379718),(332,9371941402068545962012),(333,5679552586774371879475837325746196),(335,8892235975917911220369),(336,7416460415725764550752),(337,11584834534455803985946),(338,513181702691900304932342930435099393859620),(339,95668317429856),(340,105563317854232),(343,8892321554207039815776),(344,954846690597576725),(348,139104060350560),(350,732891939054749636707565772808),(353,1143983582973763637),(359,1135012671696379957),(361,12953567413),(362,1878060425020088393),(367,119688231222642483413745692),(369,106115557138476),(372,103915996815404),(374,103916399468588),(375,139100906020908),(377,106115556941868),(380,139104396091436),(381,5172640919133724809370551555711072),(383,132507057627180),(384,9298010295745849294893),(386,139100905775148),(387,990910129817288800),(388,9298023808194401501229),(389,12752068761),(390,139104127393836),(391,138554371571757),(396,1693493106324774953),(397,693275741697817796392014520342),(405,3651249709155298177868987856486445),(410,9335137996364538257452),(412,140202162528352),(413,5172640918831788542911066860683316),(414,7121204406554645143580),(415,139101174472748),(417,292185284478858448484906074137),(420,3726571098101277630489),(423,119311307448416),(424,138554572144737),(431,1612345297286537254),(432,544759813944153041780696383584),(438,990910129816895584),(439,13872483025365921890329),(440,119861063262405),(445,179226167279687),(446,3813588059175486950821527250374838786208088068),(447,1638599),(448,1753287),(450,69288220313027234383694908344546598918),(451,139103053717600),(452,131957435891899),(453,1391671665465532484),(454,119311307055200),(456,3894668333448350210575628117549092),(457,106115557187628),(459,98966247776308),(460,59155108469936661281791938555560763428),(461,15637995657),(465,7121289972751159205941),(466,8560262144282467025032),(467,8117553795110544859232),(469,1765436344710070278),(470,1837526928123854914),(471,1769972933713297474),(472,122610379333728),(473,7647094889566428519304065089568788),(475,117110941851805),(476,1786060),(477,105564391800889),(478,70125372288516094969315424),(479,12544182333624451440660),(481,34155881042765919830843437),(482,2555875794438005787248491122589702),(486,139103053258848),(487,7969952799482157629577),(488,8191345278853301084256),(489,132503030710316),(492,869298094726185113),(494,84628054328766330044620820),(495,7971868421699069449160649796501540),(496,32039854976032446888329220),(497,1693418337856061496),(498,19608202276108986186811395246584791081),(499,139104060186811),(500,103366240968852),(501,139654889193569),(503,12396716473473078755344),(504,114912724066400),(505,31243388898249398576452173944491007221038190354517),(506,132505178579040),(507,131948912058421),(508,121510330343520),(509,132505178546272),(510,114912455172192),(512,132505178087520),(513,139103053652064),(514,427415755685924351888863206407067406483460),(518,3911101602428839051268),(519,1603336997580414981),(522,32644834507274263938359332),(523,65289373785574160406405273),(526,4381456082568430915963916080717860),(529,14832672917),(536,32039854976030797620887556),(538,999917329072046176),(539,869297543158374444),(540,8117553800062038130839),(542,72845971959038166925779040),(543,1148536115969925216),(548,309521885785477477703784570905),(549,1139543211641413676),(551,7896075762741187780760),(552,1693400194034868265),(556,102762421346442267177754649),(560,69288544831580892699687180014222254086),(563,84628386370166254490329113),(566,119311441764448),(568,990910129816936596),(569,119311441666144),(570,119311441272928),(571,139650862661685),(572,121509793472608),(573,121510330736736),(575,119310501748832),(576,977398781112287329),(578,977398780306587745),(579,4462664967282612009715907810467876),(581,1022641234502095135462077472788),(582,126941712488478997090025498),(588,12544222869320035377172),(589,1693410090579206200),(592,102762421305909871135793181),(594,8892199942722308997216),(595,121510733455456),(596,139103053766752),(597,121510732996704),(601,140202699579488),(602,140202699612256),(603,122610244640864),(604,140202699120736),(605,122609976205408),(606,122610379268192),(608,122610378874976),(609,9683596973184320242387442383595701802462825578502),(611,9335043413074439438380),(612,8154442781860312612961),(613,122609573568608),(614,3984951631865897656361),(615,106114751643692),(616,72845787460067835063435360),(619,9335119974268372779052),(620,3903095936958541389244116110274574059726643223),(621,122610245099616),(622,122610110832736),(623,122610110439520),(624,990910679237263456),(625,999920078052524128),(626,999920078052130912),(630,35667296630261778424987673),(631,1144036915530088606),(632,1139532208202743836),(634,139102986444987),(635,37782141979262745380798493),(636,999920077515260000),(637,1135006072613347387),(638,4353927053985152835640),(639,106115489931424),(640,139104395894989),(641,1085473625686278297),(642,11363649242107258019859),(643,864783491727204389),(644,35667112162822690261368868),(645,1139527816263934048),(646,455593068023513685355125088276),(647,1148550409083953248),(648,16980353120),(649,8892321545959897243744),(650,1139540461855670368),(655,1144015470690549846),(656,1139529467276361824),(657,9335137974922181509148),(660,693323497920292017676451258388),(662,12544195846072802246685),(665,139102516641888),(666,8892330561406831796320),(667,2393604140324573219754021319417926),(668,31435318207182449479589924),(669,8117553799512282366048),(671,108203214782563296289038377),(674,15385147569556372660260),(677,1139516820946157612),(678,1139494277132058648),(680,9335137985917365256236),(681,8117540287062857916569),(683,9408708775135633719392),(686,77077138540713075474284640),(687,1148539965535879264),(689,14610330273066020192322),(690,596754202472975679630581956672),(692,8892290020762505683040),(695,8117540287061783969944),(696,9372031467468520677545),(699,974901),(701,8892199942720429727788),(702,117110136348716),(703,1085497816954929196),(704,139102516387904),(705,139104395690028),(707,13503584177088541573166),(708,500956458844291995273170048441107347800110),(710,837768491099988013),(711,17047609518),(713,1144013822496850045),(714,139101174456489),(721,1603343596529295405),(730,9335137990867517349984),(732,7121298997547969658976),(734,1945622117152866354),(738,139652339499127),(740,11400574282943886172201),(741,1139527816666587232),(742,1139540462862295084),(743,7969961824276282810464),(745,106115020169260),(748,454910296508006436),(754,462801633251032095139109568760664647843844),(756,139650057355329),(762,1139540462392541280),(766,95207594317150802842206270),(772,130306625151181),(775,139650862661757),(776,999916225801953376),(780,98967321649204),(784,995415372738592796),(788,869298094524989584),(789,25390246441303524050518020),(790,30528070440149266311970841),(791,1769950938648330244),(792,1787965337157812228),(793,93091014645394101443600404),(794,441055131074998500295708946842028263940121),(795,132504104607788),(796,1842008532686258180),(797,8892199941622528909408),(798,1878060425221546020),(799,139100368871468),(800,3481897),(801,8191327263358501617760),(802,14362771575),(803,3547417),(804,267426484283590786127904710726),(806,12544240881519320178708),(807,124830999183119046094266441),(808,1139527816666636384),(809,626435744583896009720325308441),(810,62642262883220053145554774862628200513),(811,12953395344),(812,126039888708236923814387753),(813,76473450394164554611892320),(814,1134990677303107641),(815,20771236185315939186819436293623324678),(816,117110606307485),(817,76776124165545381031387161),(818,1032469801304868079467978063892),(821,279804977465557526442846486548),(822,3514649),(823,13872483025366056247352),(824,138554371694637),(825,1860053724232826930),(826,3547421),(827,1144020419566616634),(828,1148557006153957563),(829,8892235966570250313772),(830,7121298999747731128416),(831,67103500528892385185800288),(832,139650862661729),(834,3547433),(835,990910129817165977),(836,3547437),(837,3481969),(838,7896107269241981952028),(839,3350833),(841,8892393603552794452064),(842,66498779297102496496025696),(845,933434598162037659675272847380),(846,1143983578879950872),(847,3383611),(848,995381837633945628),(849,116561118691428),(850,139654956556414),(851,131957301927981),(852,9408812369471331360864),(853,4353886513340894085156),(854,3547457),(855,309521885859327508242703425577),(856,1085473625820504217),(857,12953313433),(858,1148536116775288928),(860,30528771542542451175137316),(862,13909115278344526790676),(864,4888558424713526682957513368084576),(866,3514697),(867,1144035815682195552),(868,140200686092472),(869,77078356025829638228484192),(870,1139514066260885532),(871,2080887),(872,292185284589538910177780351012),(873,1693493106256977945),(875,138551350501429),(877,828755250773033004),(878,1144046809993519249),(880,118210252177567),(882,117657945448533),(884,12544200349672429297683),(885,756690502862282780),(886,14227767348),(887,14647012061241271173124),(888,2393604140324573219754021453733961),(890,8892199942722241691692),(891,60755311598650549368701024),(893,257522056795314166894040481812),(894,1950091077801451545),(895,140200686084277),(898,138551351042112),(899,98960409042996),(900,1085473625216360544),(901,11363460090922572947476),(902,206715166064696),(903,1612349146651205702),(904,13134550210373489074181),(905,3984951631865159426073),(907,18112780188794346767235345877724872708),(908,5152358509833079487723889944109152),(910,13422633063),(911,117661167190105),(912,1144024266716463193),(913,302088502672506680650905305108),(914,963886874463207449),(915,119),(916,1139543211641118764),(919,3449209),(920,139104395730988),(924,13872483023715849142297),(925,95667780509840),(926,269901457261869364898015789060),(927,732891031327367254858969456648),(928,65289853441459620326613142),(929,881489780499234199744067469413),(930,121510666346592),(931,13872483025366727196697),(932,139100570427436),(933,140202162503776),(934,1139516821349032090),(936,217899512024309927377728020521),(938,626453879061373434131193757720),(941,999913477223743577),(942,8892398116500685881388),(949,8892321552554751950937),(953,40046887974511926287295614551308279836),(954,8892199939423304155180),(955,309517654212945821692049399828),(956,1139532215987470420),(958,8892199937772157141036),(959,72845750530552538885849184),(961,1139531666635063340),(966,139100368830508),(970,76472712416232191306178581),(972,8892330563606056345696),(973,119860458913820),(976,42207877461740340899468632246977765472),(978,1085473625686343840),(982,5172611194367276093200241219264585),(988,8117535783462223683680),(989,139104395935840),(992,106114550341728),(994,93091014604860054992822292),(995,16107044904),(998,864775246866546728),(999,869278846493868072),(1000,498232874737442811029871467561670750568494),(1001,139104395681836),(1002,1139531665762648108),(1003,8892402629995650072620),(1004,6247249584408998081345936569999380),(1005,131954281709680),(1006,5152326306768073277671526722019348),(1007,8191345278856522702944),(1008,139104328581165),(1009,1148536116775272544),(1010,113646111278102120487190581),(1011,267426182052009767385782722601),(1012,1135023664531472449),(1017,8892321545957481324640),(1018,16980123835),(1021,17114062944),(1023,9335025395928023998612),(1028,12147957781),(1029,2150185509078979910360284694364164),(1030,106115489931360),(1031,35667296630261778424987684),(1032,8892398116497732763688),(1034,72844901935284755134611552),(1036,195720318328868),(1037,628946385855145248670285889632),(1042,138552693219412),(1043,139648513851516),(1046,116561118486612),(1048,309515538445246090846027489305),(1052,860261),(1053,1085473625686220896),(1054,7121298997547969486944),(1056,11363649245406799765549),(1060,12953551035),(1062,117661166674005),(1063,1139514621720789050),(1065,419270082950403204549148420876774211264532),(1070,60755311598650549368684640),(1071,8892321554206771380320),(1072,8892321552557503938656),(1073,596754202436073183732005273696),(1074,12953567401),(1076,1603411766451937348),(1077,17114579088),(1079,1697914240901873700),(1080,217899512024296414929377140777),(1082,107603732989103520478961700),(1083,169881795076132),(1087,869298094726135952),(1091,8191327256757740380256),(1093,9408812373322373472352),(1098,1603340847750160425),(1099,7084401006900703100973),(1100,95668317397088),(1106,64382421166437909448949856),(1107,11363460092572981297181),(1108,32644723768247633362460708),(1112,1966185),(1115,17047617633),(1116,139654890127486),(1117,140203907334319),(1118,139654890127473),(1120,3416373),(1121,3088693),(1122,35667296630263428497875000),(1123,34155954888288459867660308),(1124,1139541012483276900),(1127,837755299376349237),(1128,990909029499961440),(1129,3416405),(1132,31435797935129352131084308),(1133,3481957),(1134,8892321554204019794016),(1135,72845898172057475181969504),(1136,12147957908),(1137,3383655),(1139,8191345281054069211292),(1141,828759099802067089),(1142,140203907162265),(1143,117110337872025),(1144,14295670937),(1145,1080973874081112200),(1146,4095474443931776860164),(1147,6247457583120606757414899953246228),(1148,3514709),(1149,76472454256465526928900192),(1151,1391677163023564856),(1152,1139532214645030940),(1153,11342651478),(1155,139650056855604),(1156,138550545735732),(1160,26599504284292136235868179),(1161,17114579137),(1162,1603343596529229865),(1164,3547445),(1165,13872483023716855775273),(1167,59152856852597611023977274347337334788),(1169,12348547095),(1170,103369946510346358534889557),(1173,1860056470595788853),(1176,6247608613620005392018080983711769),(1177,8892402627796627103913),(1178,833265447134036008),(1182,139654083887169),(1183,833258850064269364),(1184,13909259411126936551492),(1188,1873562323152207928),(1189,797230050293841964),(1191,14966800539),(1192,1531271707766587412),(1194,139101174431925),(1195,1135009364772757533),(1197,103366241099929),(1199,3416421),(1200,106114751733918),(1203,1032479774942879900158669332500),(1204,106114617516182),(1205,12819243169),(1207,2924885),(1209,36558151411967068325396572690830499876),(1210,13422633001),(1211,31435465902749821683802141),(1212,17114710209),(1213,1603338098971279396),(1218,117110136447129),(1219,3088681),(1223,16980279493),(1229,138551350796352),(1237,106115422945430),(1238,905319193217540233),(1241,8892235968219987648665),(1247,139102986444957),(1248,139102516682909),(1254,140200350539951),(1256,13134568226422339772457),(1257,1139529467276009625),(1259,1085478023464296584),(1260,16980344941),(1261,12617998511),(1263,12617949353),(1265,106115490029737),(1267,15385071002865149583433),(1269,9408924972659376513193),(1270,267426182052009765736313929769),(1272,12544182333623511703572),(1276,103367511432038939215175702),(1279,132503030800542),(1281,132504104607902),(1283,131951864848412),(1285,139102986444981),(1289,106115490078874),(1290,3383639),(1291,93090424327065744601022489),(1292,1139531116543770772),(1293,31435318207184098948431908),(1295,842258902493929500),(1297,14429913241),(1298,11363460092572981370921),(1306,1693410090444988472),(1307,17114267792),(1308,12147990681),(1311,693272114366956623696335413268),(1312,309521886043808464728631050300),(1313,118210252177561),(1314,990910679572979865),(1316,812119194395164532798566768648),(1318,578520071465022289494125557460854664241193),(1320,118761685827737),(1321,3837337146331765342228),(1322,1697916440126726180),(1326,13872483025366123192361),(1330,1785000614852978234564148115701768),(1332,13208332683068834390054),(1335,255046176864330879080394727460),(1336,13134568226422340100169),(1338,11363757331797856657428),(1340,32644834507273716128882708),(1343,37782658488106155298431001),(1344,139103053717532),(1346,12953518255),(1348,1139532766214004890),(1349,1139532214243139642),(1350,11363487115820214427668),(1351,1785000614852978297614542898888712),(1352,267426484283590772382398586916),(1353,9408924974858399776943),(1356,8892235968219853430942),(1357,1085478024068456617),(1360,15385147564608570368041),(1371,8892375600152220139696),(1375,1144053408405823614),(1376,93090424349583742737874973),(1378,122060287959193),(1379,2393581852567609330055356002770964),(1381,131954281259072),(1383,17114325136),(1387,13872483016569023561769),(1388,92366023761960),(1389,92362533871653),(1390,2535568626940742411780187318820900),(1392,113643380930293430313361433),(1394,12953575568),(1395,8560284664479895593158),(1398,17047617661),(1399,9298154428528259072029),(1401,427431210436071989050428427702855988035605),(1402,828754700681265192),(1408,121510330073116),(1410,995415926924345531),(1414,116558433886297),(1418,116559507693652),(1420,76472528038942621528801416),(1422,17114300603),(1423,12544348967910376710164),(1428,31133566520765790011596820),(1430,106115422945303),(1431,92369177747509),(1432,139102516633757),(1433,999917878962077849),(1434,1139541012483276844),(1437,132503500562568),(1438,1603340847884836900),(1441,1603389776219381796),(1442,954846687443263509),(1443,13909259411126936436756),(1445,119860459110452),(1447,1085473625619234973),(1451,13134568225872584024105),(1453,10330573028832560971783),(1454,119860459208768),(1455,1556503),(1457,257522056795314166893839196185),(1458,12953551029),(1459,16980123829),(1463,12349513749),(1464,1085473625686319264),(1466,2109620688360076532596793369985044),(1467,13134550210372683866117),(1469,119860459012136),(1472,1139514621720789020),(1473,139101174407316),(1474,1387141124380139545),(1475,3726625148993387438105),(1476,9335119974267567374380),(1477,93090424327067394069930009),(1479,1540282755446382614),(1482,860201),(1485,693273020434064475570141560849),(1487,9335119974268373172288),(1488,1945614419632103460),(1490,138553096503420),(1491,17114341557),(1493,267425577109543161499457191961),(1494,84631817532119607540916232),(1502,869298635421351964),(1503,116561655046169),(1504,12544348970109601751108),(1505,15385052987366054371333),(1506,122060219670551),(1510,626470506403655686489848053916),(1512,12544200349122673451028),(1514,98967321255961),(1522,13134563722822712401961),(1524,693273020434064477219677478917),(1526,990910679573168328),(1529,7261360160768445546277880891228164),(1532,72846488485888830138253452),(1535,13909408038711806238761),(1539,117659892261016),(1542,534850550051423522048869318800),(1543,534852968530387177594783252633),(1544,267426484283608802176017252420),(1545,16108085439),(1546,117658147291287),(1548,292182262422707962826025648148),(1550,17114579055),(1551,9372080965823876210733),(1552,16980082781),(1554,139102919499964),(1555,1463706163987136516),(1557,869298094726316192),(1558,13135149190224514818089),(1559,70125667485965818562945222),(1564,1139531116745236628),(1565,103367511432038939215175750),(1570,15384998937023700680772),(1573,118211795796121),(1575,1878060425221546052),(1579,309520676970401379561656131625),(1580,292186494105866033488359522340),(1584,140203907358895),(1586,7969754636151153696904),(1592,8892375593004522053808),(1593,12953542840),(1594,14362542137),(1606,17114710203),(1607,9372031484511957418158),(1608,1507487),(1609,15385147574504645165116),(1610,139100771778741),(1615,12953542825),(1617,102762421305909871135760404),(1619,139652608131198),(1620,139102986395829),(1621,1607852145100079154),(1622,1144036915731415198),(1626,139104060399829),(1628,240186664894157130813128720413),(1632,292186494105857019140131627049),(1633,933434598162037657476048125972),(1637,1603340847750488137),(1641,140200686092475),(1643,16980222140),(1647,3800484189480675639332),(1648,105565196329001),(1650,8154415749262129758261),(1656,16980476117),(1660,1139531116745236680),(1661,1139532216055365696),(1666,9372085521654668328988),(1671,98967321321529),(1672,851279296425296021),(1674,139101174309021),(1678,9298122885730224545845),(1685,106114550341785),(1688,16913399873),(1691,131955757654102),(1692,138554572980310),(1695,14429790361),(1697,1540314091997552725),(1703,31435650370190558779318301),(1710,139100771754137),(1711,14429888665),(1712,119309159571605),(1715,132504641413273),(1716,8892235968219517796488),(1718,89463204128345290686365721),(1727,139102516773052),(1730,101167217713289),(1734,13134545706773861965860),(1736,13134550210373489033221),(1746,1135008823070654504),(1747,1531274456680013844),(1749,1085478023464296606),(1750,12618036868861838139465),(1759,9335119974268909715500),(1760,131957301805101),(1761,12148088980),(1763,118209178165392),(1768,13423386765),(1773,118211795812505),(1778,990911779286196425),(1781,12544200351321898524692),(1784,139104396091610),(1785,8892402614602017669289),(1786,1135006066506440733),(1792,1085478023262970014),(1793,762621842220434803061346902041),(1794,855753205144617046),(1797,703179261901438377002587602964),(1800,9335137999113988309020),(1801,31435650370190558779121689),(1806,131953475461172),(1807,15237542088469494849586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2280359 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ae1a786c70849 0x22c04d8299084d 0x7ae1b881ea8533 0x35c50a86f309b1) (w 0x16ec12386670286 0x5c54780d914ca 0xe7c1d4829906ee 0xd3c2bb88450eca)) (q (w 0x50e1f188a281af 0x5c3e582310389 0x95c06c819d0342 0x191c48c807d04fa) (w 0x1eac2b4860e838b 0x50c39b81c50136 0x228c03e827d0aee 0xbe40d086aa838b))) (q (q (w 0xd8c0e288af196a 0x15dc0f5848901ae 0x228c1fd807d04fa 0x257c00540d79122) (w 0x1cb40ce81c59232 0x15542e887cb0e6e 0xe0c2bb87650a56 0x6740d2824e83d7)) (q (w 0x24644af808f0016 0x1cac39b872d11c6 0x10bc01b852f0ba2 0xe0c45181eb01ae) (w 0x9f42bb88450eca 0x20ea06bc41100fa 0x214c40f87ab05ca 0x17d20f5c27d14ea)))) (q (q (q (w 0x2a4445782e70ac2 0xd240d08831103e 0x214a127c54704fa 0x2bcc53a42998136) (w 0x207c18882450baa 0x61c17981f30af6 0x22bc14c87ab07f2 0x20dc12787310c6e)) (q (w 0x1cdc34f89190246 0x9f42bb87390e56 0x228c06b885900fa 0x68419a88ae81af) (w 0x8ec0508a1703d6 0x15541fd8005106e 0x9f4451800f10b2 0x230439683e283d7))) (q (q (w 0x9f42bb88a303d6 0x7ae06b888500fa 0x2e2c3d58197036d 0x1cb448c8967142e) (w 0x198c45786d30e6e 0x221405081eb0f96 0x1f413e859101ae 0x67435e8ae081af)) (q (w 0x1a943d5809b1146 0x9f42bb861d115e 0x1cb40a141b781ae 0x50e13e85771182) (w 0x1f40a18b850ced 0x1a943d581b70f96 0x35c1f580d70d02 0x1eac16b858280fb))))) (q (q (q (q (w 0xad416188af0d4a 0x178c08d407d80fa 0x69c0d78011167a 0x14f41bb88a30a4e) (w 0x11cc1fd80370742 0x216400b85b306c6 0x34c20d841f1122 0x2c7c51f8b9b01b2)) (q (w 0x118c142809d0946 0x19d4323872b11c6 0x1cb44af88d30e6e 0x164433188af0da6) (w 0x1f440280f50f96 0x4438487aa8023 0x20144428005106e 0xedc307401180fa))) (q (q (w 0x201400886a5115e 0x57430740d780fa 0x14ca0a1c07d100a 0x154445741b783e2) (w 0x1f440280110286 0xfc0e783ae8287 0x78c18a83130756 0x1a241a0803b03ce)) (q (w 0x12245d082130d5a 0xad441b819b194e 0x282c45185610af2 0xe1c15c8533103e) (w 0x21143b2850b027a 0x4407a87cb050a 0x35c3d5807d100a 0x15cc44a40118286)))) (q (q (q (w 0x257c0a1803b9146 0x4445786d30e5a 0x1f440280f50f96 0x35e5c188368023) (w 0x1f2c00884690e25 0x50e03e880501ea 0x142206bc62701ad 0x34a0f5c03706c6)) (q (w 0xdf2046c0bb011a 0x1cac28484d5142a 0x10342e8862b0862 0xa6623485c3011a) (w 0x14241b18abf0849 0x224423780370d9e 0x21143b288590532 0x159c2ba819b0a92))) (q (q (w 0x2fa42c88663110a 0x1a943d5801108d2 0xa140a18573115e 0x1f440280f50f96) (w 0xf7404580d68533 0x201407a87cb0532 0x22bc008846900fa 0x51a06bc1430ae6)) (q (w 0xa1406b866d0e6a 0x1f440280f50f96 0x35e451801108d2 0x1f2c2c881f1021d) (w 0x35c03e880501ea 0x2012008c01107d6 0x228c42c82b5049e 0x2184299876b1416)))))) (q (q (q (q (q (w 0x20dc0b083870e62 0x1a943d5816d02d6 0x20e40ff407d8022 0x20dc173881f01af) (w 0x4435287ab02d6 0x198c3e580f5100a 0x20ec2c8807d110a 0x1eac0b5883702da)) (q (w 0x198c3e580110d4a 0x228c2c8807d110a 0x13e426d848280fb 0x1bf43d5410f89c2) (w 0x20c439c82f30e6e 0xc5c42c8721103e 0x20ec14783590ae2 0x228c00881610192))) (q (q (w 0x2014161827d0aee 0x8ec03e88af0b26 0x50e03e88af0c1e 0x15241448aa10ee9) (w 0x1b4c39688a302c2 0x50c3e5861f106e 0x46008807d115e 0x4742b9809b03a1)) (q (w 0xb0c0ce851904ae 0x24644af8011100a 0x152436987370e5a 0x228c0a187cb050a) (w 0xfaa008c07d115e 0x11ea008c01100fa 0x1eda03ecb010c3a 0x327c3c841438a86)))) (q (q (q (w 0x8b411941478352 0x74610488988353 0x1e3c12286eb0685 0x1b2458e82890f22) (w 0x8ce3d1852f0b82 0xcfc11986130f55 0x1744396895f0052 0x14bc2e08463050a)) (q (w 0xd4a119c1ab0f46 0x152c695831f0446 0xcea127c291067e 0x53c17b827b0c46) (w 0x1eac39689790d92 0x93c014861312be 0x1e8c11987670522 0x1eac19c868c8053))) (q (q (w 0x15b430986230a6e 0x8ce3cb845f0b82 0x2e1c14ccb670f1d 0x1e5c119824f0ece) (w 0x1e2a014c7a30052 0x1e2a014c029028e 0x67414c4233993e 0x91415f8a1a8587)) (q (w 0xb0c5b3878f04f6 0x9141a143138f46 0x93c3c780610746 0x1854189833f01fa) (w 0x14bc2e084110586 0x1e4401487a70f46 0x123c3cd40618356 0xc4c489844b046a))))) (q (q (q (q (w 0x14bc03087ab0f22 0x18601487a70f46 0x1d9c3cf85cf0f2d 0x116c231844d08be) (w 0x1e2a030c061088e 0x68439842c381c2 0xa6413e82450686 0x1e4403082c30ece)) (q (w 0x1e9c3d1852f0b82 0x1043c540618052 0x325422d8271052a 0x1f4c2b0879b0952) (w 0x1e8c65483e719ae 0x18417380290f4e 0x257c1058b3c8053 0x1bac13d814f0e5a))) (q (q (w 0x1e3c03087a30f16 0xa60308c9f0052 0x18613d833d0f15 0x182c3c582270f55) (w 0xa743d48a250602 0x246412584fb03b6 0x914030814f0e6e 0x7d43d3420b8822)) (q (w 0x82c30587ab0c36 0x9140ed861d031a 0x1ea4125841109f6 0x53c39b89190052) (w 0x21243c841db80c2 0x76c3c8839303b6 0x82e28787a683eb 0x12e40cb85570f15)))) (q (q (q (w 0x24643b38863142e 0x1e9c030814f0e6e 0x1044105831d0e96 0x182c30d87ab143e) (w 0x1e440fa82d90c3a 0x1ea419b804d03b6 0x2e9c3c741db8052 0x182c3d581db03eb)) (q (w 0x1e4a014c0290f52 0x1a20edc0290c3e 0x234c3958a1507e6 0x134c6a1420b8e5a) (w 0xfcc567860504ca 0x1cb4469872b142a 0x1e9a113c44d0ff6 0x226431283311176))) (q (q (w 0x1e6c1f884e08533 0xcc430284b50c42 0x52405b84e0853b 0xa7403489ad07fa) (w 0xe0422684070532 0x1d9c23f888b0f3e 0x185c3d587fb000a 0x2de014879303b6)) (q (w 0xdfc02b864f0f3d 0x1e4a02bc0b70f2e 0x281a05bc0290c4e 0x1e4c002876711da) (w 0x234c02b41db8052 0xa040a7872b0e5a 0x2dc0ed878b0a7a 0x185c3d580050ece))))))) (q (q (q (q (q (q (w 0x1a4a014c0290f26 0xa401b40578462 0x177425486208053 0x176c405851c816f) (w 0xa662ba843083b7 0x7b214ec18d086d 0x38442f641ed8ac2 0x11b4365837e8587)) (q (w 0x11bc6f243138fc6 0xa0c60e84fc862b 0xe341a787670f2e 0xb0c3cf84b50b6a) (w 0x1ea43d384f10626 0xa43ce861f0c4a 0x189c01b85c10f26 0x185c3d542838f26))) (q (q (w 0x1b32141c7930506 0xa0c030878f05ee 0x182c3d442c38052 0x7d2161c2c3066b) (w 0xa0c16187ab00c2 0x2e0430e87a883eb 0x1e3c19b827104ba 0x1860fa828300c2)) (q (w 0x244a0fac8150949 0xb0e1418a030972 0xda19dc9130505 0x1f0443087970f5a) (w 0x12d43cd847b0586 0x170c014879d0506 0x318419d84b30f3e 0x1ea430e82c38506)))) (q (q (q (w 0x112c420878e8677 0x1e743d48b011416 0x1cdc48c82830052 0xcf63d18061029e) (w 0xcf21becbbd16c9 0xa0a19ec7910c3a 0x19e419d43a3974e 0xb0c19e8283063a)) (q (w 0xb0c30587aa8587 0xcf64f182828677 0xa43ce8b010be1 0xcec3d482110f52) (w 0x1cdc48c8283066e 0x8463d18061029e 0x1eac14182e70669 0xb0e10887910586))) (q (q (w 0xcd61618b650505 0x1e74582807d0f35 0x1e4414183170052 0x2d0a03ec2c30422) (w 0x6742a4872d12be 0x53c3d183350f1e 0x2cc21642c380c2 0x1e74148807d0586)) (q (w 0x31cc19a82830052 0x8cc14182110f22 0x1f614182110f22 0xa0a059c7c10de9) (w 0x51e03e87a7028e 0x1840a785450e59 0x1e2c3d1807d0f4e 0x1e9a0a3c1470dd6))))) (q (q (q (q (w 0x1e72108c07d0c46 0xa0c19f80290a66 0x168c0a387a90422 0x1840a7872d12be) (w 0xa63d1807d0f4e 0x257c19e89d10f15 0x1504030814f0e5a 0x1e9c2b680290f1e)) (q (w 0x1ea2030c7a300fa 0xa0c03082f70c1a 0xa43c7807d0f4e 0xa43c7828306fa) (w 0xa41d1878e80c3 0xd5a014c0610f56 0x6744534061899e 0xa543f5407d833e))) (q (q (w 0x8620a3c19f0f62 0xc64144854917fe 0x3ba0a7c8a3115e 0x15f401440ef81ea) (w 0x1e24008893c8423 0x61c01440ef81de 0x1f2c5b3814e8467 0x3be077883701ea)) (q (w 0x3d622d80a70931 0x119c234816d0011 0x1224653851501ea 0x15842b1856b0d6e) (w 0x1bbc28c851d0c72 0x1d940ce850504a6 0x26c2a7827b108a 0xda004c0ef100a)))) (q (q (q (w 0x3bc2f440f580ea 0x1a5c46d80f4829f 0x9e4008809b00ca 0x22f207ac0ef100a) (w 0x173c44842838b22 0x111c22f844d10b2 0x1a9c1e58ca68587 0x22141c382b909c2)) (q (w 0x228c1e184470586 0x9ec0c6859105ae 0x19219ac0ef100a 0x15dc05382c311fe) (w 0xcee077880504f6 0x164414188b70669 0x53c41b80f50f12 0x286c229851e8507))) (q (q (w 0x4f4173881f048a 0xb5c0cb861d115e 0x53c41b81590522 0x22b413d80f50f12) (w 0xcd607788050506 0xe1c280851317d9 0x257c01d433d871a 0xcf445783190e5a)) (q (w 0x221409e833a8077 0xa0c45683350076 0x53c41b80f50f12 0x201402687f28077) (w 0x32ac03a40f581de 0x175420380f5006e 0x173c40f8891048a 0x15dc150847f05ca)))))) (q (q (q (q (q (w 0x3bc40288370522 0xb0c3a84075915e 0x22e45a7881f04f6 0x3bc402807510b2) (w 0x20dc148803b0052 0x203c4514075829e 0xa842b0885904f6 0x15dc17e8d050be6)) (q (w 0xa4401480ef100a 0x3d460f807481eb 0x20dc0778805032e 0x4d203ac03b029e) (w 0x288c06084ef0926 0xd41c6861100f2 0x1d444280ad07f2 0x20dc0c381ab0522))) (q (q (w 0xd601d8029029e 0x1d645685811179 0xdbc2f986590e59 0x22f42a782fd1a0a) (w 0x444568075110a 0x15dc01a878904f2 0x53c41b80ef100a 0x209a01ac03b0052)) (q (w 0xec01480350c3a 0x22bc1278788806b 0x48c30e8011106e 0xd40778805116e) (w 0x257c5e180088077 0x1cb448c864711a6 0x174445188850e6e 0x22b445e854f0a66)))) (q (q (q (w 0xe4c01487890022 0xd42bb81f3053a 0x48c41b827b0076 0xd0a004c0ef100a) (w 0x228c442819d0a92 0xcfc12785330f12 0x3bc402827b0aee 0x2214053802880eb)) (q (w 0x24641c682f314ea 0x18dc39b87890a06 0x22bc57683190022 0x2440f824500ea) (w 0x9ec01d8035088e 0x3bc4028123106e 0x30c01687a080f3 0x22c57280f301f2))) (q (q (w 0xa440c68a75107a 0x18dc39b87891232 0x22bc57683190022 0xd40d5824500ea) (w 0x48c41b827b0076 0xb603c80ef100a 0x115c00886531171 0x207c14e80090f12)) (q (w 0xec0918837005a 0x260778805006a 0x1e2400888bd0f8d 0x11dc00487cb01c2) (w 0x11da016c0ef100a 0x3bc402802d0b2a 0xda01ac0090f96 0xd440f82450fba))))) (q (q (q (q (w 0xa404d880d067e 0x4407788051a2a 0x53c41b80e10f12 0xb601680090f96) (w 0x3e4079802b0e75 0xfe4014402b9132 0xee0f98028806b 0xcdc34e8011116d)) (q (w 0xb4340802d0012 0xb5c09380288013 0xb659880288023 0xe62008c2cb0021) (w 0x14ea03ac5ed0ac2 0xbcc01440798952 0x2b6056802881df 0x3d62708cad0071))) (q (q (w 0xa2091c0e10f91 0x135c2f741278302 0x1f1209ac5f10952 0x185c382413d814e) (w 0x151c0d0886e829f 0x2e7c2f9419786ca 0x24ac3aa82f1026e 0x14740e986f90116)) (q (w 0x65c22887cd080e 0x1fcc411854706ca 0x6840648181079a 0xa430b8833029e) (w 0x246a09bc0090c2a 0x1f320cbc57704f6 0xd9437d827b03a6 0x684411854708be)))) (q (q (q (w 0x10bc30a822e8507 0x29c14187b30f9a 0x230c3e2422f8c2e 0x8bc13d8197053b) (w 0xe6c528422f814e 0x192c03580268587 0x81415e862f0482 0x16f4137820d048e)) (q (w 0x1c3c2c285f90b5a 0x30c161812f06ee 0x25ec526836b0826 0x236c40c8561006e) (w 0x1a5c48c88e30c82 0x9ec2a487c50d22 0x6842bb80c90356 0x111c1c187571042))) (q (q (w 0x29c141845b07f6 0x185c117844d1056 0x4dc117844d0f9a 0x4de00486171066) (w 0x2dd412281d30f9d 0xb5c07087b70a8e 0x369c3df41d38342 0x11fc28985cf092e)) (q (w 0x1a6447c861501c2 0xb5c0d0825503a6 0x3b60d080ec845f 0x91446782e702b1) (w 0x90443b82548483 0xb5c05381110342 0x3da12ac0ed0f92 0xe2c23f8a1506c6)))))))) (q (q (q (q (q (q (q (w 0x19ac38587b70d22 0xb9c10387bf0f62 0xc8c4bc833906b2 0x240c686c905f6) (w 0xf0c13886130c46 0x15dc12a87c70a82 0x1f2416b80a70342 0x2cbc45440f781da)) (q (w 0x3de16b81a101ee 0x3dc3d98d0f1151 0x3de16b81a10496 0xae2103c4b50771) (w 0x2dea12ac533179a 0x36141dd4283894e 0xb0e1388d0f066e 0xbce13882611a1d))) (q (q (w 0xaba17dc44d0a19 0x108c1ba86270316 0xe942ac83ff0742 0x22c16182fb0f6e) (w 0x9c430b8009146e 0xeec17980af0f7a 0x10bc1c08d0f066e 0x9c457a87c3006e)) (q (w 0x1eda161c3370776 0x1cf431f42f395b2 0x29404a84a30f92 0x193466584190a5a) (w 0x101c3a787b506ca 0xe00180368633 0x18fc3e1833586ca 0x187c23f87c90f6e)))) (q (q (q (w 0xcdc1dd8d0f0c4e 0x1ef219cc7bf0586 0xeec138833911de 0x11d219ccd0f066e) (w 0xcdc1dd83390c4e 0x187c3e442c38586 0xcee30580088673 0x2ac6d3849f0051)) (q (w 0xe14665433d8116 0xdf630e87c886eb 0x20f21c2ca390051 0x2e9c19d438b9406) (w 0xbde3d982f70f92 0xc643b4433b8c3e 0x257c46987b7000a 0xb0c17985d10e5a))) (q (q (w 0xbdc3e1844d0b86 0xcec3e483030052 0x89c0c58a3685e7 0x20e42e885c3051a) (w 0x1da416182f30f86 0x2422685c3000a 0xe7a113c2f70c2e 0x103c38b42f3931e)) (q (w 0x1cb44af8ccb027e 0xc6622685c30ba2 0x89e17b8627044d 0x1efc0028d5f0ed1) (w 0x1eca113c2f7044e 0x185c004433b8c3e 0x11ac3db86cb0733 0x1f241c386870ed2))))) (q (q (q (q (w 0x89c3de84470c3e 0x115c52287688737 0x1ef41c3839b0f7e 0x187c3e48447044e) (w 0x187c3ff87c88737 0x11a43b480af0856 0xe6c23287b7088e 0xce21cdc2270f7a)) (q (w 0xe34236834f11f6 0xe7e31382270f7a 0x1d0a1d1c6250f8d 0x257c15c85610af2) (w 0x1c9c16185d10e5a 0xe8c3e188390736 0x1ef43138339073e 0x2e9c0044227844e))) (q (q (w 0x89e11382f68673 0xa217bc6610051 0x874419439b8162 0x444350421d8426) (w 0x1fb46728834873f 0xa41cf87f2874b 0x7c41443a99582 0x12a42018b5c803f)) (q (w 0xd3c47d88968757 0xcb400f85330626 0xbe41dc81c9054e 0x726567805f0af2) (w 0x724678832d003d 0x62c3bc84f88393 0x72656781c9071a 0x940c5851109f1)))) (q (q (q (w 0x62e56781c9000a 0x16442f688e7173d 0xa9c19683ab00ba 0x17c0c583ab09f2) (w 0x19220c5c605159e 0x100443541c98a62 0xec42f6418b8316 0x62c25a8df10316)) (q (w 0xc4e2e08c588317 0xee425a84a90abd 0xebe2bc818b8316 0x1ef21dbc52f0625) (w 0x17b21f5c7b3000a 0x62e1d7818b0806 0xebe03487c10d51 0x62a115c22b1525))) (q (q (w 0x7fc3d8418b9226 0x10541a1801087e7 0x170c22b827d1522 0x81c0c543ff8342) (w 0xee20c5c2210af2 0x2841d94207855e 0x122a206c46306de 0x159c28c440f813a)) (q (w 0x10ae11d8692883f 0x104e49584130a39 0xf861b4836b07c1 0x337a21bc09d17a1) (w 0xfcc3de446f8336 0x3644124829887e7 0xdbc396895f0082 0x11de47f81a28533)))))) (q (q (q (q (q (w 0x122e297853d0f85 0x185c4174499806e 0x1534039840c894b 0x242df81370342) (w 0x13c66af882a89b3 0x104a1e6c3cd0e51 0x7bc348869711b6 0x13640ce83cd0722)) (q (w 0x1fb43d9824504f6 0x164400f8617100e 0xe460c58009094a 0x129430b84d90fd9) (w 0x14bc2c8882d0012 0x104e0c58009094a 0x104c02b82ef0721 0x24252852f056a))) (q (q (w 0x103c14c43918316 0x1cac396856711a6 0x118c142836f0626 0x257c1ba42998a5e) (w 0x18c0c8431388be 0x104e0a5849486eb 0x141c0cb88c31261 0x20bc3f680730f66)) (q (w 0x644092849489b3 0x1eec25484df0826 0x118c26c44138102 0x4b461c86171052) (w 0x2044ff83d30322 0x52c0a88494825b 0x1534209812d09bf 0x1eec254818b0012)))) (q (q (q (w 0x138c2d385ec825b 0x1eec25482b30926 0x1fb409b88288827 0xe3427dc4a50c2e) (w 0x60411288970826 0x242c8812d1132 0x992096c96b0316 0xf92071c0e301d6)) (q (w 0x101c411803706ca 0x18f437340eb9056 0x3ac17983771876 0x15240cd882b089a) (w 0x16fc252861700b2 0x138c26984db148a 0x2264114822701c6 0x3f44b5818b0012))) (q (q (w 0x17b42d285a70ac2 0x38e3dd84a9025a 0x50407184df0321 0x2043dd84a9025a) (w 0x2063dd84a90be2 0x20a409b82f90bd9 0x38e25286170fda 0x243dd84a90b22)) (q (w 0x1482096c0250316 0x94096838d10c2 0x4b604087bb0952 0x12dc4ff861709b1) (w 0x1dac17c85a709f2 0x2404082b90a66 0x3243dd84a90316 0xe9c4ff4181825a))))) (q (q (q (q (w 0x118c41184d907f6 0x1fb44148073001e 0x32404082b50732 0x12a40c084a5025a) (w 0x8960c580090f76 0x17c2114cb1507fd 0x8963dd84a9044a 0x1cdc3f6891911ed)) (q (w 0x7c1b78617013a 0xeec1f582ef0a92 0xf3411885f30052 0x604252822505f2) (w 0x1eec254812d0192 0x4b60c580090b7e 0x3240c0c61703b1 0x158407e818b0012))) (q (q (w 0x13e425b89ff09b6 0x4b404085ed0b4e 0x162112c7bb0952 0x11fc252861701d6) (w 0x89c1128025071a 0x134c25b84db13fe 0x169c27084f9088e 0x20409685ed0be2)) (q (w 0x242df87bb0952 0x102c65140818316 0xfc1008431022a 0x6d40f181e7039e) (w 0x1b1447c8395003a 0x146c38187010d12 0xfec411836508be 0x15243ab882107da)))) (q (q (q (w 0x7940e78430803b 0x10640528095022a 0x1a2447c89510942 0x117c28d87030e02) (w 0x249201fc40706ca 0x134c28c86f9142a 0x208c23f84e301d7 0x357c415803f089a)) (q (w 0x16fc2448271003a 0x17b42b081410052 0x213c3ab8821056a 0x89c2a480fd0a0e) (w 0x243dd84a90be2 0x1134266401d8316 0x11fc27184db1056 0x74407882307f6))) (q (q (w 0x242df82270a0e 0x15842f880fd0316 0x763dd84a90bda 0x1254272814b0215) (w 0xc6208ac4db08ea 0x208c2a38a79050e 0x24fc08a882b1366 0x20843ab801d0356)) (q (w 0x1224252861700b2 0x92c040818b0012 0x5040148ca901fa 0x1eec25485ed0ac2) (w 0x1c6440d401d804a 0x9400e838d0f72 0x763dd84a90316 0x174208acc070a0d))))))) (q (q (q (q (q (q (w 0x14644af872d18ea 0x16fc4118547022a 0x185c00480c90e3e 0x45600484a50012) (w 0x64402f8a990301 0x138c21484b704b2 0x4541fd8861069e 0x50407e818b0012)) (q (w 0x12a42f885ed0ac2 0x45600e80c90f76 0x141c2a48a5506dd 0x242df82270776) (w 0x36ac411412d8192 0x52e14588d30c9a 0x15542d780cb04c9 0x2e453c882307f6))) (q (q (w 0x16fc0a586e713f2 0xa404e84630102 0x4b414584b70282 0x129402c86171056) (w 0x17b42b0801d022a 0x12a400480fd0be2 0x129441c818b0f76 0xdd2065c18b0012)) (q (w 0x4b62aa8c8f0dba 0xdbc39584150ce5 0x4b411385070a92 0x16fc09f882307f6) (w 0x17b42b080fd0102 0xa404e8463094a 0x218c20385d70282 0x17c4427882b0196)))) (q (q (q (w 0x62c00480590c2e 0x32408a87bb0952 0xfec096413f803a 0xdc594812d9046) (w 0x32c431813f0776 0x27425280c90102 0x20ac00e81410052 0x62c00480590c2e)) (q (w 0x32e08a87bb0952 0xdc2978a790259 0x12942f685610102 0x20ac0a08029013a) (w 0x62c00480590c2e 0x32c269811510c6 0x1eec254801d0192 0x191c04683e08103))) (q (q (w 0x105439587371c3e 0x141c2a4836f02e6 0x118c06482270776 0x2042038757013a) (w 0x32c269886302c2 0x16430b884f1056 0x16fc2448115094a 0x17c407e818b0012)) (q (w 0x17b42b081410052 0x7406487bb0952 0x1114062810a803b 0x32e654810a8103) (w 0x32c062815504dd 0x50400e84db092a 0x1fb200ec7bb0952 0x185c41140cb920e))))) (q (q (q (q (w 0x129406581a11756 0x64208ac009088e 0x452096c4e5029a 0x225c084812d08e6) (w 0x17c42b082f9056a 0x125400e818b0bda 0x3243dd84a909b6 0x185c00788228213)) (q (w 0x3240658073105a 0x4562398009094a 0x32c4118073001d 0x3e41682b50c2e) (w 0x125427281250be1 0x32e3dd84a909b6 0x208c2b0807309d9 0xad42c685f30fda))) (q (q (w 0x11cc08a84a5003e 0x1ca408380cb08da 0x242df80c90212 0x136c24a801d0316) (w 0x110200fc7bb0952 0x7c01280c308ea 0x38a00fc7bb09b6 0x138c1fd80cb99f2)) (q (w 0x243dd84a90b22 0x38e012801d0316 0x32e00485910195 0xae42f98391006d) (w 0x42600e87bb0952 0x39a08ac4fb0011 0x45412a84290652 0x3d444c810905f2)))) (q (q (q (w 0x12a42c880cb07f6 0x9400f801d0316 0x32e3dd80e3096e 0x32c39489d30229) (w 0x1eec2548591004a 0x1fb2065c01d0316 0x185c415883907fe 0x1294065801f003a)) (q (w 0x17b2071c18b0012 0x158407140e78952 0x42400740e38442 0x129407182f90be6) (w 0x62c00487bb0952 0x3e06580c9003a 0x33e42148d1110c1 0x32c064800f0a66))) (q (q (w 0x3e3dd84a9003a 0x2a22065c38d018d 0xe3460a80cb096e 0x38e0c583988197) (w 0x20ac411854707fd 0x1534071882f0fda 0xe341a7856105f2 0x62c004801d0572)) (q (w 0xffa071c00f003e 0x20ac11085611072 0x164409b854d003e 0x129400e87ed1052) (w 0x4560c5800901c6 0x175c1228723006d 0x208c05388cf06ca 0x17cc084802905de)))))) (q (q (q (q (q (w 0x20ac08a82f9079a 0x7c00e87ed1052 0x38c252800f088e 0x62c00487bb0952) (w 0x3e0c580090c2e 0x2f5411d89690b71 0x12a40078a0b04e2 0xe5c195401d8f76)) (q (w 0x27042b7401f8ffa 0x1eec254800f1416 0x42638e803681c7 0x68c460872d0ba2) (w 0x14cc17389c10052 0x3c0c580090b7e 0x62405d8020822b 0x29a450a85470232))) (q (q (w 0xde439c872b11c6 0x145c1b389d1006e 0x1ce42a3872d12be 0x1fbc3fe87f10ff2) (w 0x38c223834f022a 0x153415c85610896 0x282c0c580090b7e 0x863dd84a9001e)) (q (w 0x9c467c80cb04d5 0x282c34a87bb0042 0x3c3dd89c10952 0x11b432d8bec8043) (w 0x843dd84a9076a 0x144c1c68cf88043 0x3c3dd84a90042 0xbf402781388043)))) (q (q (q (w 0x9c418f883c809f 0x280c270840100d2 0x3c0c684e5096e 0xeb205dc7bb0952) (w 0x18e42508ccb0ace 0x29404a88d312be 0x151c2e881730e5a 0x1fc4226840706ca)) (q (w 0x1d4c3fe86ed0ff2 0x65c0e940cb8fde 0x19ba071c84d014e 0x212c43c81158a8e) (w 0x7bc460872d01c6 0xda071c0290342 0x2144444840702ce 0x2ec06580e310fa))) (q (q (w 0x171424482b505ce 0x13c01484d30316 0xed427084010926 0x634289807909ca) (w 0x3c2258a0b0042 0x12a42f887bb0952 0x3843e1404f8f76 0x1e616b824510e2)) (q (w 0x214403c84f5102d 0x112c02784470a26 0x1e63dd84a9001e 0x2a4458a897501ed) (w 0xb9c11c85f30ac2 0x8ba05dc1a105ae 0x151c42580e3814e 0x67c1228a1b12ea))))) (q (q (q (q (w 0xb5c03c81a10176 0x84225818b0012 0x1eec254800f0a26 0x1224065804f088e) (w 0x171428980210896 0x282c0c5804f08ea 0x1e63dd84a9001e 0x2ee00782e703e9)) (q (w 0xfc0cd80e10f5d 0x1d4c3f784890ac2 0x11d43fc80210dda 0x144c3f88547009e) (w 0x2ec3f582c50ffa 0x112c505807904e2 0x17b43dd84a9001e 0x38a027c7bb0952))) (q (q (w 0xa43e187bd0482 0x1e4027827b01c2 0x3c225818b0012 0xa401087bb0952) (w 0x1eec254800f137e 0x12a44df800e809f 0x8a443c40798f76 0x285a065c7f710fa)) (q (w 0xb5c56d80df81be 0x32c01b801f0916 0x12a40078a0b0896 0x13c2a680210f76) (w 0xa40c580090b7e 0x1fda065c56100f2 0x1c92071c09d0136 0x15c4227412588c6)))) (q (q (q (w 0x13c007818b0476 0x2f52065c0cb025b 0x12a40078a0b025a 0x24027854d0f76) (w 0x175c14c412d8316 0x1bb43d787eb0336 0x68c5ad87ef0ffa 0x174439b89190c8e)) (q (w 0x17cc17380370916 0x49409680cb0856 0xa407185bf0896 0x24027854d00f2) (w 0x3c50580210316 0x1f7a065c7bb0952 0x12a41fd80cb09b6 0x156c2d840cb8f76))) (q (q (w 0x1ff453887f0825b 0x4dc16b8e02826f 0x1fdc03287bc826f 0x1cb448c895f026e) (w 0x2efc07185d10e6e 0x4fe0658108826f 0xa6a0a0cbd5026d 0x38c2e887370c8e)) (q (w 0x202071cbbf1416 0xdfc07182710176 0x1534505844b0282 0xa40c580090b7e) (w 0x58426d849500f2 0x84027810f0f82 0x3c06587bb0952 0x1eec25489d9027e))))))))) (q (q (q (q (q (q (q (q (w 0x2c5407b87c28177 0xa3c09b861912ea 0xd8421d84d1003a 0x16fc505844b0102) (w 0x32c5df80790052 0x62c004804f0a9a 0x12a426d84950042 0x8842d385610f76)) (q (w 0x2ec200800f15ca 0x50200ec00f0fea 0x158401b871d089e 0x12a40078a0b0896) (w 0x13c2a680210f76 0xa40c580090b7e 0x88400e80cb00f2 0xd3425b886280f3))) (q (q (w 0x3c3dd84a91406 0x1e2040c04f0042 0x74040800f15ca 0x10040c780f480f3) (w 0x120c007818b00ba 0x84065804f003a 0x12a403c85f0803b 0xf4200ec01d0f76)) (q (w 0xdc41d0402189b6 0x153c024404f8702 0x1e63f488348093 0x1f140d0857310ed) (w 0x223c37f83971112 0x26c18e874b0ca2 0x9f41c982e50052 0x1d2c09286ff072e)))) (q (q (q (w 0x3242348457063a 0x8ac1d7408199a6 0x34e42b080e507f6 0xfe4014809b0eee) (w 0x223c4098447092e 0x115c0408d1d04fa 0x1c7c09284690a66 0x318469b40bb8192)) (q (w 0x2ec2ae8533111e 0x4942348457088e 0x157205dc0c90e3e 0x111c05d83250e8a) (w 0x32438f812508d2 0x11a40df81248177 0x111c21281248197 0x1c7c1b8812481c7))) (q (q (w 0x42a071c0e30192 0x12d421484950162 0x111c2ae806301c6 0x32438f808108d2) (w 0x8aa058c0cb024a 0x61c1808d3905fe 0x2ec1dc83f109c2 0x32c2ae80810bba)) (q (w 0x32438f80b1072e 0x2ee223845708d2 0x2ec25a87991a6d 0x115c38f8469088e) (w 0x222205dc0cb0192 0x223401b82b500a2 0x223c0c585330ca6 0xe5c13e82450176))))) (q (q (q (q (w 0x32409288130162 0x11a42fb833708ae 0xfc41dc40518102 0x10fc028408189c6) (w 0x1ad45df40b188d2 0x14623480510162 0x32438f84b30731 0x184c42a40b188d2)) (q (w 0x2423483b50f76 0x182c42b40bb80a2 0x14602880090176 0x1c7c234837f0869) (w 0x208c0588bbf0192 0x111c5f6405180a2 0x1440bc8051177e 0x7d2028c469177e))) (q (q (w 0x12bc01440b185c2 0x32e00e88568177 0x1f6a071c39f0051 0x12c401440e5841e) (w 0x3de144863a81eb 0x43e23984db0071 0x2b941a284010b61 0x4ee09d8028826f)) (q (w 0x1854305801d1141 0x19604d8064827f 0x26c05080990051 0x50607087808133) (w 0x220a5c4b30011 0x744414155865a 0x189407286270c3e 0xbb40144167866e)))) (q (q (q (w 0x60613b870682f3 0x4820c3c9cd0011 0x31c20c4c09d02da 0xf407f418b87ea) (w 0xb3a01ec11b0242 0xa4165833703e6 0xb2c0f9411b859a 0x6c2090c2cd0052)) (q (w 0x4841658a8b0e52 0x46c15b82cd0052 0x48625f87d48237 0x6c61dc830d0199) (w 0x17b417c862507ed 0x2e920d8c1b1095a 0x1e6429a81b5894e 0x187c4478d310966))) (q (q (w 0x74e30f88a0839f 0x11ac22b81cf00a1 0x6c40b341e3888e 0x14a40d141b1800a) (w 0xf8c39b89190c8e 0x59c13a857703c6 0x240b5809b000a 0x18941fb800f0c2e)) (q (w 0x74c0f1c3370c4e 0x227c313800e83a7 0x78c19b81d30c4a 0x2284007889e83a7) (w 0xcdc30f86250c4e 0xf4c2bf8a9283c7 0x218425c84b5054e 0xfe41a783fb0f32)))))) (q (q (q (q (q (w 0x1f8c08c888e83cb 0x210c2bb885706fe 0x1cdc48c808f006e 0x18b439c819d034a) (w 0x91469881e510ae 0x59c13a811b0aee 0x6c40e98029000a 0xa407d861f0732)) (q (w 0x189c30f81b103a6 0x12ec220408f83c6 0x13f400540c5818a 0xdc646852f0b0a) (w 0x142bb86170012 0x210440e87630342 0xfdc313800f0c3e 0x9d40f183370c4a))) (q (q (w 0x1cb44af811b011e 0x11b40f5842681f7 0x187c2bb80fb111e 0x140b383f90342) (w 0x189c00781d30052 0x22c19b862507ee 0x23c13a81e30c66 0x78c13a857707c6)) (q (w 0x21844f582a6811f 0x1f24295800907f6 0x65c2e8861710ae 0x23c460872d0e72) (w 0xfe430f82750aee 0x74c014800502ce 0x18941fb8627001e 0xe62047c33703c6)))) (q (q (q (w 0x11ac22b8857039e 0x189c007808f088e 0xcdc30f862507ee 0x22007c00502ce) (w 0xa9c014408f896a 0x74101880081f7 0x6c61c685528233 0x68c22b827d11fd)) (q (w 0x20aa0e7c5771162 0x31120e9c7ed07fe 0x7241c786c30bc2 0x1c74226836506f2) (w 0x20ac4178823080e 0x27fc2ad41c9906a 0x1f320f2c5ad0b52 0x59c41441e799c2))) (q (q (w 0x7ae14082c282cf 0x1e52028c46b00a1 0x11fc44341ef801e 0x7d623f85ce83e7) (w 0x2892100c01d0405 0x9e4032420384f6 0x79e0c081e680cb 0x29fa110c2851ad9)) (q (w 0x29c4b3422584fa 0x8ae1428ae08453 0xf720f4c5c103d1 0x9f40c9422f88d6) (w 0x8e614882a08327 0xaa120c47f0879 0x171c29f402b8526 0x62624f818884ab))))) (q (q (q (q (w 0x2eaa037c24500dd 0x171c27e425988d6 0x12613d804884cb 0x24c213ac45f1189) (w 0x9ec3ec4277801e 0xa6622b8652850f 0x103214dc5c70ca9 0x226410542a18aee)) (q (w 0xa9e16284c28417 0x2215bc5ff0011 0xc8c00442c38b16 0xb3618e80088597) (w 0x22167c4eb0011 0xccc00442e189ce 0xbce198800885db 0x2218cc3250011))) (q (q (w 0xcbc004431d864e 0xc9627480088647 0x22193c4b90011 0x180c00443298c0e) (w 0xcb630280088657 0x13ba004c6010011 0x17dc2c7432f8bee 0x41608280288663)) (q (w 0xa2094c1290051 0x13140144107820e 0x12e02580288667 0xa2023c0470051) (w 0xbd401440ab8156 0xbf617e802885eb 0xa2181c3030051 0xbc401442e585ca)))) (q (q (q (w 0x5fe0bf802885e3 0xa20c1c1830051 0x11401441318262 0x5d60ba8028808b) (w 0xa21a2c4ab0051 0x614014434d88f2 0x5de0bb8028830b 0xa2182c3050051)) (q (w 0x4e401442e985d2 0x42e088810a8053 0x2d2086c1110219 0x44418040b58222) (w 0x64608881908273 0xc22180c1110991 0x44444b43098222 0x138c04783708223))) (q (q (w 0x554403436187f6 0x1614132803686cf 0xd3c26e812c86eb 0xe3e161832a825b) (w 0xa7a1c8c9ff1be5 0xa7e4ff85550316 0xa7c017818b0779 0x15541fd806913fe)) (q (w 0x6141a284f8805f 0xa7e1a68b5c8317 0x1a21ccc18b09f2 0x13940a6839f82ee) (w 0xeb61798068874f 0x134c0a58dad1055 0x24609832c875f 0xaae0aa82aa876b))))))) (q (q (q (q (q (q (w 0xaaa1dec2f304cd 0x33ec2f8417982f2 0xbc442088068557 0x33ec2f643cd860a) (w 0x59a1eec16707a3 0x18245f643e18556 0x55e0ab832c87c7 0x109a1f2c15504cd)) (q (w 0xcaa1f8c0ad006a 0x2ec21443f582aa 0xfde04783b48177 0x1134272814b1055) (w 0xd421443f9888e 0x102e251897687ff 0x266c0f780990b99 0x201c12b8a170016))) (q (q (w 0x1cb4122891912be 0x6741158a1b0e6e 0x9ec2bb87570a92 0x71439641ef88d2) (w 0x27c412941c58e6e 0x1102206c8c111a6 0x1b6a209c46d0296 0xd9a21dc0c101ba)) (q (w 0xdc41788c70c26 0xd9e05787ed0116 0x9ac06e8b3b11e5 0x99a06ec3830526) (w 0x71c2aa883306ce 0xa4c06e88230062 0x20cc00e883481bb 0x37421d826a838f)))) (q (q (q (w 0xec40340dd8526 0x10ee17e85f286cf 0xcce17e83330be5 0x502083c1071425) (w 0x28620a0c7c304fa 0x54a21ec4ad10ea 0xb2c195415382b6 0x223c2a48a52887f)) (q (w 0x111630587c91142 0x3da227c0ab04b5 0x2f54142846b844e 0x120e17a80f688f3) (w 0xcb2244c3d50771 0x19c4171448b8596 0x743b683bb01ee 0xeea249c489165e))) (q (q (w 0x124e249847988f2 0xe34094849115dd 0xcba094c03902be 0x1256247815f9446) (w 0xe2227c2f5089d 0x166c44c88e11ac2 0x182c196800905e6 0x2d74247801d106a)) (q (w 0xf543d98ce1094b 0x2bba255c1eb0926 0x743be844f0ce2 0x182c165444f87aa) (w 0x169c0608128895b 0x200c256883d0716 0x6341ea801d089e 0xcbc165412982b2))))) (q (q (q (q (w 0x3cc0ad80c30716 0x123c1d88aef0262 0x6341ea801d0252 0x57c01c40f382b2) (w 0xb2c57283210802 0xc9a094c38d031a 0x30401c87411212 0x4a441e838b0b4e)) (q (w 0x7407984a7071a 0x125401c40f3831a 0xb2c57283210802 0x9ec0794129831a) (w 0x3ce24984ab04e2 0x1ebc02682830f79 0x12ac07987c908d6 0x3ce1ea801d03d6))) (q (q (w 0x27fc47541318616 0x53c17982ed00d2 0x3cc0708271003a 0xb0c19441318262) (w 0xb2c1ac85b90982 0x5f46d58032829f 0xce11d8359031e 0x9f4401830f0ee9)) (q (w 0xf54138860b0f0e 0xd1c00e823b029e 0x20ec13881310066 0x197441a403381e6) (w 0x57e24783b882b7 0x182c004428387aa 0xd1c2cc81c2868f 0x9c41ea830f0462)))) (q (q (q (w 0x74098803302b6 0x24ca019c0f30506 0x1a2079c55507f6 0xd6a098c31d0632) (w 0x1fa20adc23305ea 0x175464941c38c3e 0xdbc403872d0592 0xcb42e0852f02aa)) (q (w 0x1dc441a860b006e 0xd1402c86a30386 0x125c1dc848f094e 0x7401983d50ac2) (w 0xa0c1ea84a48507 0x111c0af80388593 0x1cb44f3885682bf 0x14bc24785d10482))) (q (q (w 0x57c30f88a10afe 0xb0c01b88990b82 0xf542b080590c2e 0xa0c00e859b0066) (w 0x57e14188f10592 0x57c07bc2e301ed 0x57e00e83d5061e 0xa0e15480050e09)) (q (w 0x18da154c4a70911 0x3da164c5af061e 0xb8e1ea801d061e 0x228444784570081) (w 0x52c21a43198f0e 0xd1e0d08adc863b 0x17421d8c14b0011 0x113e2e184071282)))))) (q (q (q (q (q (w 0x1cb42e885b31821 0x151c22f8365189e 0x11ae42b88a11106 0x1bb4249c3651821) (w 0x21a224ac5b30aee 0x123c24544a592be 0x59c28c81a10eba 0x257c25283650dda)) (q (w 0x125c24a85d10e5a 0xca224ac0330ac2 0xe42cd84010262 0x21e40b3818d0296) (w 0x14422a845f0ef6 0x12561548495088e 0x57c3f8861f0099 0x125c2b0803308d6))) (q (q (w 0xaa424a884b003a 0x12962478008892b 0x4241ea84950772 0x36b42698008892b) (w 0x17443958a15006e 0xcc1d888890b86 0x21f4428810908be 0x1cb2084c4950552)) (q (w 0x1ff451a83450452 0x4240af80370772 0x1254428887d08be 0x125c00e82a908d6) (w 0x42601983d50ac2 0x1222114c2f30655 0xfec55b42a9894a 0xaa42ce85990212)))) (q (q (q (w 0x57c24583a48913 0x122424784a7003a 0x129c12081c30552 0xaa41618489091e) (w 0xcc4084c01d0212 0x2e14159881c8387 0x14bc09f42a99232 0xdc15487370ba2)) (q (w 0x57c40181c30412 0xd1424885bf003a 0xcc08484630c16 0x106c0d78bf2827f) (w 0x234c5e1816101b2 0xedc08788e30c8e 0x111439587370e5a 0x14ac01b85d11142))) (q (q (w 0x1d8c1fd83830b7e 0x118c305801d0f92 0x27409f80f30592 0xf542b08497003a) (w 0xfec1a281090066 0x134171876c81b3 0x7414180d90f0e 0x7441281090c2e)) (q (w 0x11aa06cc4a70212 0x125c00e80d90c16 0x129c08480330ac2 0x125c00e846a81b3) (w 0x182c25380330ac2 0x63412840338212 0x123c00e88350066 0x182c06c81090c2e))))) (q (q (q (q (w 0xce1ea83b90212 0x36614886b30715 0x2522079c47b0369 0x43e2a3845f0626) (w 0x20d4198820905a5 0x103c40e413f8c2e 0x1acc07484310f0e 0x200c09f85ad1406)) (q (w 0x2464469813d0dd2 0xdac39587370e5a 0x14242e885670aea 0x170442187630082) (w 0x66c30b88350a5e 0x7d4447413f8f92 0x118c226878702bf 0x185c41a842b027e))) (q (q (w 0xdc00e8033092e 0xca209fc0e307f6 0x90416185ad040a 0x11343c3888f0296) (w 0x6be1fd801d08c6 0x1c3c23f83770549 0x1c5404e85870f0e 0x69c218862f1bd6)) (q (w 0x1c445f286d10aea 0x8343e4819b0082 0x16442d485ad0aaa 0x238c1fd88430ec6) (w 0x234c374895f0e56 0x170429785d10e5a 0x6bc00e80e3006e 0x70e24b8033027e)))) (q (q (q (w 0x223a102cae7185d 0x11fc2398787086e 0x20d4144814e84a3 0x1f240cd82a50426) (w 0x94410285550b3e 0x70c2c2870f06ee 0x2464469813d1006 0x1cac39b872d11c6)) (q (w 0x38c09f81af0ba2 0x14bc2e08033092e 0x10441fd8037003a 0x49c0a5803881c7) (w 0x7441a80790c2e 0x4fe0798882827b 0x4fa0d7c01d01c6 0xdc3e4885708de))) (q (q (w 0x6bc00e878708f2 0x4fe00e878708f2 0xa4409b84170715 0x11bc441838d02b2) (w 0xdc0d788570ab6 0x63400e87c90066 0x4a41c54137827e 0x6be0c684170253)) (q (w 0x220c44784070d71 0x6bc223838d08ea 0x9c40cd849710ae 0x7409f87c9026e) (w 0x280c197814e835f 0x7d401c86b3091e 0x9c40d783fb08fe 0x4de09f818d026e)))))))) (q (q (q (q (q (q (w 0x16b4247832f056d 0x4ea09fc0330072 0xe04152414f9ba2 0x70e1cd83fe835f) (w 0x17c2090c1211afd 0xbc42f84205860a 0x53e0a783f084a3 0x2e1418d8b2d1039)) (q (w 0x384147878704fa 0xa962bb8a5c8507 0x66c1b2852d007d 0xb2c1ac403f8ada) (w 0xb2611f83588553 0xa1439c89870e7d 0x52c19642f18046 0x1db412285388627))) (q (q (w 0x23c24543d58ede 0x106e0f3807287ff 0xee221bc3110655 0x11162f88cd701ea) (w 0x9a2235c0ab0f19 0xcf4130426982aa 0x122630d889e84c3 0xd4c1aa82230f81)) (q (w 0x12560c180688447 0x5d40c184cf0c51 0xce441741758256 0x2fb2252c60b03c6) (w 0x12be236814b0a6a 0x12c643f810500d1 0x7da068c01701a1 0xe2a082c1050466)))) (q (q (q (w 0x13820fbc329064e 0x2554450413f827e 0xa240f1882f094a 0x88a252c1e3105e) (w 0x39a095c12b0486 0x123c2f640e78c2a 0x16c2073c0e70916 0x227c29582cf1406)) (q (w 0x1a6c31185d11112 0x91405385771972 0x116c25287fd0582 0x50613d81408447) (w 0xf2425287fd0446 0x122c2f684970806 0xee419983e7102e 0x184c44f422381ce))) (q (q (w 0x88e1118615003a 0xee411180cd10f9 0x2dc21d40cd81ce 0x88e127878081cf) (w 0x86254818d0041 0x11142488a130345 0xee425287fd0be2 0x1cdc48c80cd061a)) (q (w 0x309443e822306de 0x3342bb830d0772 0x12943fe827b056a 0xf62111c7c30932) (w 0xb5c15a878102fe 0x1ff411182bf102e 0x309c31a4243894a 0x232410b82150332))))) (q (q (q (q (w 0x234c20683bf020e 0x1cb42dd82470d0a 0x118c1b783430e6e 0xafc40b82430142) (w 0x88c0088adb05ae 0x1d7c15a827b0932 0x12943fe8577107e 0x1a6a083c7c3019a)) (q (w 0x1264231836f1842 0x93c3c082b104f2 0xc341dc8c2510fa 0x12943fe8577067e) (w 0x66608387c3019a 0xa441aa86130595 0x63210ac159113e 0x56444f82150c46))) (q (q (w 0x165c2c2843e842b 0x227c1f682170c26 0x158400e818d09c2 0x286c22380cd0bd6) (w 0x126456d8107048a 0x80c34b868b04f6 0x1ff410a82e7102e 0x85e0cc87c3094a)) (q (w 0x232424582e11111 0x85c311861508a6 0xb9c40b82451436 0x33413d8499042a) (w 0x66456d81070f86 0x37a10ac4a50ffa 0x14cc43e40df8aee 0x1f0c13c849901be)))) (q (q (q (w 0x66456d82150f02 0x85e25287fd020e 0x115c245814b1111 0x205c12280490c26) (w 0x7444f821705ce 0x8543c08199020e 0x12625287c30ffa 0x246440b80650059)) (q (w 0x1d1c50d8737048a 0x37c43e804908d2 0x8543c082790932 0x1f0c083819915b6) (w 0x12625287fd0aee 0x2034024410781c2 0x52c0e788888333 0x1ff408387810916))) (q (q (w 0xb9c17e801d094a 0x7444f86130332 0x1d1c54c871c8333 0x1cb401b82c3064a) (w 0x188c460889f1192 0x10fc04182fd0346 0x9f464f828f0916 0x1ff42bb81070f02)) (q (w 0x6642528049019a 0xee2024c1990c2a 0xe241fa40cd811e 0x5ec085410785de) (w 0x78c417417b89ca 0x942024c0490333 0x2b40a741cf816e 0x22820a7c035071a)))))) (w 0x8564178049095a 0x8541ab86370911 0x228441780ef0466 0x10ac1e30092))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1823994134176776196),(1,3726634156193649008685),(2,5704785945),(4,15973728382),(5,484613267882874779290760421761296852353030),(6,31435797881070761627820037),(7,4362510361),(8,1139456889307177005),(10,1612353544764841991),(13,980482362844958496334863867910),(14,16980516960),(15,445709194635457357185089437741),(16,9335038907825880506464),(18,139098422247448),(19,9740205143287027277828),(20,8117414157133414498332),(21,7969777159096690180192),(22,139102516633628),(23,72845344702170822647988320),(25,132507057758304),(26,121510329843740),(27,102),(28,999917878492004448),(29,12549718044),(30,3166850113202586542089211780778515587288694790),(31,2084278501717225214163832548916776694263719730583416578054),(32,32644797613786116519206953),(33,16979787800),(34,79724055724060),(35,112709673787420),(36,2072676),(37,112709404557340),(38,995364242830393397),(39,65894427126324564753719432),(40,13422501913),(42,170159794863442958443141830302366125146118),(43,8892393603552324091948),(44,14228562004),(45,869298640253304876),(48,7121298999745919041580),(50,11363433064927097757721),(51,869297544768987180),(52,11678236816),(54,31435318207185748417224740),(55,34155954888288460069052461),(57,105563317280821),(58,59155777806816476639676136679276978212),(60,1135023667216056444),(62,93094150754016218652680221),(64,8191345280506327015520),(65,1139516821214666878),(66,16107511920),(68,1134990127547465752),(70,693273021577830163784080236563),(71,122610244370528),(72,2693490376279687766041),(76,76467251603519573124653077),(81,881486153168282942410786078756),(84,9334917291937733541932),(85,99516071190556),(86,117108257234972),(88,8892199941072773095520),(89,72844901930780604878290988),(90,116558434312221),(91,139103052759068),(93,986407079945338908),(94,12544348967910376710169),(95,15238087030073197387846),(98,118761685508192),(101,1085477469681352776),(102,122609237737568),(103,1217083241523612116457764746854408),(104,84629862177234599719125012),(107,3726625141296805945369),(108,1085473625820307552),(109,810740851927425076),(110,7859177759447725547584),(111,31435207526719656691007513),(112,12953395353),(113,4888607944730514393334533597888557),(114,131955623985264),(115,1139540461049610268),(116,132504104689845),(117,37055962638058095970408647241763561508),(118,37782658501623551048917021),(119,106115556016156),(120,626469296703167398003763314732),(121,1135028616427438176),(122,139103053766684),(123,1085473625215860780),(125,95668316930076),(126,139104395632684),(127,262466260354309242285340016644),(128,999913477223743581),(129,7221280614359363798183568682098724),(130,596745436616959225913372573724),(131,1139542659670458412),(132,1085497817156272224),(133,102265185853469),(134,119857371897885),(135,2393574424927262883263869060620294),(136,7084401006900702191645),(138,13872483023716788805688),(140,1139527261474258996),(141,4362575925),(142,11363757331797856657444),(144,139102516641836),(145,1135013219238117416),(146,117661971980313),(147,88520954478620),(148,596753900056949736499563405408),(149,869298094524334124),(150,596758433787135810726085853280),(151,484600808642291793779224088285675831164964),(152,106115691053182),(153,107598235323379625314517013),(154,9334917295786024239148),(155,596753899208286886129065263149),(156,9298010295745848385565),(157,8117414157133011845148),(158,4888595569564609017077898903552028),(159,4888595569262229911651664591568992),(160,106109583433781),(161,7379454296350673117224),(162,93091014604860054992822297),(163,58337533818422737926160413),(164,65289410742128094764662880),(165,122609975935072),(166,999920078052008032),(167,64382679438873188518068252),(169,120960977199255),(170,12819325054),(171,963874784264831073),(172,132504104698009),(173,7121271974300937355292),(174,12953493548),(175,76169743096118118290554966),(177,98966248267805),(178,1080961228623568941),(179,14228652116),(183,860288695240237192),(184,124828379740948733373333577),(185,292185284589669533260483854356),(186,869298094523908124),(187,88521357131804),(188,102812793274396),(189,549711876332618841255456800797),(190,106113677910112),(191,106113677860892),(192,12080128057),(193,106113677795356),(194,88520417607708),(195,103366643802238),(196,85837312243827926678839308),(197,8191340771404375916572),(198,106113677860960),(199,106113677795424),(200,7084274890716094791709),(201,4612154439521435623449),(202,8191327260605494141024),(203,1693408991134523433),(204,1572964),(207,837725059920863261),(209,1387210943368503321),(212,7121285486748617146412),(215,513181702813612094621497313013603370344484),(216,8117526766917120106592),(218,9298154425778942476384),(219,1139527815860584492),(220,107598567364772951415431209),(221,10920801276951391404057),(223,14832803936),(225,972894629647876124),(226,62641978922052218318776114353837211654),(227,864759305693036608),(228,623986464710743418452834910272),(229,13872483030313724354616),(230,8892402629995180646576),(231,139100771057692),(232,1076465325107781728),(233,42041176277776526670487456679408803865),(236,64684615655795272844836909),(237,3969700081877356585755876967087375140551442436),(240,139102516641820),(241,819265),(242,8892402629995650416798),(243,864790094769995833),(244,1693410089639542809),(245,11274821689),(246,103365905063980),(247,4787124065965835707960163939196953),(248,139100905971756),(249,999909628463685728),(250,968384433756512352),(251,596759037143119360483698655328),(253,309521885896220992542704246813),(254,562195653982816239419877584566285779673124),(255,3837305605739063255065),(256,1139527266104901728),(257,1387141124380270633),(258,139102985224220),(259,8892321555307289641056),(261,513179209902563516877869396443401156223061),(263,131955623895152),(264,117110135423004),(266,54982024200220),(268,106115221594156),(270,1080969466973888553),(272,10920801280799883427865),(274,4612140928723895885849),(275,103915996905512),(276,15973343358),(277,13872483023717459632153),(278,106114751733804),(279,10330505466592283009044),(280,132503030800428),(281,106113677393948),(282,1139543210634780716),(283,1085498365838499884),(284,905329640591269984),(286,8744743096367864512557),(288,8892330553157876916320),(292,15385134061505196023827),(295,139101174177836),(298,13208364209365737611305),(300,32644723700693638750437401),(303,9298023808194401697837),(304,102765483884298256668876885),(306,495452589698654264),(308,102816686456958),(310,567611759321180185634636689938079377858566),(314,4353918045686252249144),(315,762647535842285810057084174361),(319,102816686710828),(321,51180957536388400280701338057833881629),(323,762603709034301523601597472788),(332,76469207102526366897504281),(333,7646725943238417602669485000040513),(334,113944984993212408256503828),(335,8154442770857947824156),(336,626468990339065286310060392473),(337,11584834534455803985946),(338,1693410640401965097),(339,1182079708640664092088310837836760895400869894),(340,869295894964732030),(341,1139527816599535680),(343,8892321554207039815776),(347,131406606360702),(348,139104060350560),(350,732891939054749636707565772808),(353,132507191599230),(356,8892199942722040365201),(357,12953575550),(358,106115691405438),(359,122609976205438),(361,12953567413),(362,1878060425020088393),(367,119688231222642483413745692),(368,122610245099646),(369,8892398118148679049312),(370,106115557187612),(372,103915995889692),(374,12819095678),(375,139100906020908),(376,35667038249723614080606233),(377,12819226750),(378,106115557138460),(379,117110606307356),(380,139104396091436),(381,55614388186463523029196820),(382,139101174472732),(383,132507057627180),(384,8154442781860312129565),(385,139100905971740),(386,139100904849436),(387,990910129817288800),(388,9298023808194400591901),(389,12752068761),(391,138554371571757),(393,118210251702368),(394,990911779219087561),(396,5111697104400791513923941120188457),(397,693275741697817796392014520342),(398,968391031161602144),(401,105015911243902),(403,122606217838688),(404,130856783429758),(405,15973466238),(406,14899724414),(407,1004422578033639551),(408,16040444031),(410,3726634162791054319661),(412,12953493630),(413,105564391579688),(414,102765373077730825821937749),(415,139101174472748),(417,292185284478858448484906074137),(418,121510732496924),(419,2535568626940742411780187318820909),(420,3726571098101277630489),(422,121509792972828),(423,119311307448416),(424,138554572144737),(431,1612345297286537254),(432,596753597825584914183282999392),(435,864726316719898652),(438,990910129816895584),(439,13872483025365921890329),(440,119861063262405),(442,131397478588472),(445,179226167279687),(446,138549740183592),(447,1638599),(448,1753287),(450,12147957788),(451,139103053717600),(453,72844901930778954537574496),(454,119311307055200),(455,132503903264894),(456,8892402614602017611934),(457,106115557187628),(459,98966247776308),(460,549708248669599182738178965532),(461,117110136283164),(463,783714855512965148),(465,16106659880),(466,9298154425228381814848),(467,8191345279403995955228),(468,419267923117112385043798390878508885123108),(469,1139532214645293120),(470,105013964832894),(471,6937136263739480949524884024270912),(472,130856313143392),(473,7647094889566428519304065089568788),(474,16107946110),(475,3984960646214125551652),(476,1786060),(477,105564391800889),(478,12349464702),(481,34155881042765919830843437),(482,2555875794438005787248491122589702),(486,6247608613620005558655665444397084),(487,7969952799482157629577),(488,1139540462392574016),(489,132503030710316),(490,3772973890636371900226147958685720),(494,1139540460982403136),(495,7971868421699069449160649796501540),(496,1139516271458156608),(497,1067474072463122632),(498,12550865022),(500,103366240968852),(501,954868685393428505),(503,12396716473473078755344),(504,7969952814325564178460),(505,524942797906187729081251110937),(506,15973441662),(507,131956093206624),(508,544751651628434433078637273152),(509,132505178546272),(510,114912455172192),(511,120409476284512),(512,132505178087520),(514,427415755685924351888863206407067406483460),(517,37782769177584393880248349),(519,1022641234502095135462077472793),(521,968391027940376672),(522,32644834507274263938359332),(523,65289373785574160406405273),(525,864790090273464373),(526,4381456082568430915963916080717860),(527,13134563722822712401956),(529,14832672917),(533,8892393603553935302752),(536,32039854976030797620887556),(538,999917329072046176),(539,15972941887),(540,8117553800062038130839),(542,881489780609914633399730741284),(543,15973490814),(548,309521885785477477703784570905),(549,1139543211641413676),(551,31435465907254522769080376),(552,1693400194034868265),(556,102762421346442267177754649),(560,69288544831580892699687180014222254086),(563,84628386370166254490329113),(565,1139510221795065884),(566,119311441764448),(567,31133566480225694837481513),(568,990910129816936596),(569,119311441666144),(570,119311441272928),(571,460549361763159208711805968409),(572,8892087331834728751129),(573,121510330736736),(575,119310501748832),(576,977398781112287329),(577,1085473625215860764),(578,977398780306587745),(579,4462664967282612009715907810467876),(581,14899748990),(582,126941712488478997090025498),(585,267426484283608802176017252425),(586,869290396399943708),(589,1693410090579206200),(592,102762421305909871135793181),(594,1482852),(595,121510733455456),(596,139103053766752),(597,72846525383873428143734841),(599,72845898167564871274578016),(600,7121289991997847896092),(603,122610244640864),(606,122610379268192),(608,122610378874976),(611,9335043413074439438380),(613,122609573568608),(614,3984951631865897656361),(615,106114751643692),(619,9335119974268372779052),(621,122610245099616),(624,990910679237263456),(625,999920078052524128),(626,999920078052130912),(632,864790644525809728),(635,37782141979262745380798493),(636,999920077515260000),(639,106115489931424),(640,139104395894989),(642,11363649242107258019859),(643,864783491727204389),(644,35667112162822690261368868),(648,16980353120),(649,8892321545959897243744),(657,9335137974922181509148),(665,139102516641888),(666,8892330561406831796320),(677,1139516820946157612),(690,596754202472975679630581956672),(699,974901),(703,1085497816954929196),(708,500956458844291995273170048441107347800110),(732,7121298997547969658976),(740,11400574282943886172201),(741,1139527816666587232),(745,106115020169260),(748,454910296508006436),(754,462801633251032095139109568760664647843844),(766,95207594317150802842206270),(789,25390246441303524050518020),(791,1769950938648330244),(792,1787965337157812228),(795,132504104607788),(799,139100368871468),(800,3481897),(801,8191327263358501617760),(802,14362771575),(803,3547417),(806,12544240881519320178708),(811,12953395344),(815,20771236185315939186819436293623324678),(818,1032469801304868079467978063892),(824,138554371694637),(825,1860053724232826930),(826,3547421),(829,8892235966570250313772),(830,7121298999747731128416),(831,67103500528892385185800288),(834,3547433),(836,3547437),(837,3481969),(839,3350833),(841,8892393603552794452064),(847,3383611),(851,131957301927981),(854,3547457),(855,309521885859327508242703425577),(856,1085473625820504217),(857,12953313433),(864,4888558424713526682957513368084576),(866,3514697),(875,138551350501429),(877,828755250773033004),(880,118210252177567),(882,117657945448533),(884,12544200349672429297683),(886,14227767348),(887,14647012061241271173124),(888,2393604140324573219754021453733961),(890,8892199942722241691692),(891,60755311598650549368701024),(893,257522056795314166894040481812),(899,98960409042996),(902,206715166064696),(903,1612349146651205702),(904,13134550210373489074181),(911,117661167190105),(915,119),(919,3449209),(924,13872483023715849142297),(930,121510666346592),(931,13872483025366727196697),(932,139100570427436),(934,1139516821349032090),(941,999913477223743577),(953,40046887974511926287295614551308279836),(959,72845750530552538885849184),(961,1139531666635063340),(972,8892330563606056345696),(978,1085473625686343840),(992,106114550341728),(995,16107044904),(998,864775246866546728),(1000,498232874737442811029871467561670750568494),(1003,8892402629995650072620),(1005,131954281709680),(1008,139104328581165),(1010,113646111278102120487190581),(1011,267426182052009767385782722601),(1028,12147957781),(1031,35667296630261778424987684),(1032,8892398116497732763688),(1036,195720318328868),(1052,860261),(1053,1085473625686220896),(1054,7121298997547969486944),(1056,11363649245406799765549),(1063,1139514621720789050),(1070,60755311598650549368684640),(1071,8892321554206771380320),(1072,8892321552557503938656),(1073,596754202436073183732005273696),(1074,12953567401),(1079,1697914240901873700),(1100,95668317397088),(1106,64382421166437909448949856),(1108,32644723768247633362460708),(1112,1966185),(1120,3416373),(1128,990909029499961440),(1129,3416405),(1132,31435797935129352131084308),(1133,3481957),(1134,8892321554204019794016),(1135,72845898172057475181969504),(1136,12147957908),(1137,3383655),(1143,117110337872025),(1144,14295670937),(1146,4095474443931776860164),(1148,3514709),(1152,1139532214645030940),(1153,11342651478),(1156,138550545735732),(1160,26599504284292136235868179),(1162,1603343596529229865),(1164,3547445),(1167,59152856852597611023977274347337334788),(1169,12348547095),(1170,103369946510346358534889557),(1178,833265447134036008),(1189,797230050293841964),(1191,14966800539),(1195,1135009364772757533),(1197,103366241099929),(1199,3416421),(1200,106114751733918),(1204,106114617516182),(1207,2924885),(1209,36558151411967068325396572690830499876),(1211,31435465902749821683802141),(1213,1603338098971279396),(1218,117110136447129),(1223,16980279493),(1229,138551350796352),(1237,106115422945430),(1238,905319193217540233),(1241,8892235968219987648665),(1259,1085478023464296584),(1260,16980344941),(1261,12617998511),(1263,12617949353),(1270,267426182052009765736313929769),(1279,132503030800542),(1289,106115490078874),(1290,3383639),(1293,31435318207184098948431908),(1297,14429913241),(1312,309521886043808464728631050300),(1313,118210252177561),(1314,990910679572979865),(1316,812119194395164532798566768648),(1318,578520071465022289494125557460854664241193),(1321,3837337146331765342228),(1335,255046176864330879080394727460),(1340,32644834507273716128882708),(1344,139103053717532),(1346,12953518255),(1348,1139532766214004890),(1350,11363487115820214427668),(1352,267426484283590772382398586916),(1356,8892235968219853430942),(1357,1085478024068456617),(1360,15385147564608570368041),(1376,93090424349583742737874973),(1378,122060287959193),(1379,2393581852567609330055356002770964),(1381,131954281259072),(1387,13872483016569023561769),(1389,92362533871653),(1390,2535568626940742411780187318820900),(1394,12953575568),(1414,116558433886297),(1420,76472528038942621528801416),(1431,92369177747509),(1433,999917878962077849),(1434,1139541012483276844),(1438,1603340847884836900),(1442,954846687443263509),(1443,13909259411126936436756),(1445,119860459110452),(1451,13134568225872584024105),(1453,10330573028832560971783),(1454,119860459208768),(1455,1556503),(1457,257522056795314166893839196185),(1463,12349513749),(1464,1085473625686319264),(1467,13134550210372683866117),(1469,119860459012136),(1472,1139514621720789020),(1474,1387141124380139545),(1476,9335119974267567374380),(1479,1540282755446382614),(1482,860201),(1487,9335119974268373172288),(1490,138553096503420),(1494,84631817532119607540916232),(1504,12544348970109601751108),(1505,15385052987366054371333),(1506,122060219670551),(1514,98967321255961),(1522,13134563722822712401961),(1524,693273020434064477219677478917),(1526,990910679573168328),(1532,72846488485888830138253452),(1539,117659892261016),(1542,534850550051423522048869318800),(1543,534852968530387177594783252633),(1544,267426484283608802176017252420),(1546,117658147291287),(1548,292182262422707962826025648148),(1554,139102919499964),(1557,869298094726316192),(1558,13135149190224514818089),(1565,103367511432038939215175750),(1573,118211795796121),(1579,309520676970401379561656131625),(1586,7969754636151153696904),(1608,1507487),(1617,102762421305909871135760404),(1621,1607852145100079154),(1626,139104060399829),(1632,292186494105857019140131627049),(1633,933434598162037657476048125972),(1648,105565196329001),(1660,1139531116745236680),(1661,1139532216055365696),(1685,106114550341785),(1688,16913399873),(1692,138554572980310),(1695,14429790361),(1703,31435650370190558779318301),(1710,139100771754137),(1711,14429888665),(1715,132504641413273),(1716,8892235968219517796488),(1734,13134545706773861965860),(1746,1135008823070654504),(1749,1085478023464296606),(1750,12618036868861838139465),(1759,9335119974268909715500),(1760,131957301805101),(1761,12148088980),(1763,118209178165392),(1773,118211795812505),(1781,12544200351321898524692),(1786,1135006066506440733),(1792,1085478023262970014),(1794,855753205144617046),(1797,703179261901438377002587602964),(1801,31435650370190558779121689),(1806,131953475461172),(1807,15237542088469494849586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2280359 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85e024861d1141 0xa441aa4215842a 0x12940a087fc8447 0x13941e380cc8283) (w 0xe3401a83f109c2 0xb941aa424382fe 0x1e02123c233059a 0x2e5444f80df01b2)) (q (w 0x228416c887d0c36 0x1ff456d87c30092 0x6641658215094a 0x4160828a1284a3) (w 0x2144048881705ca 0x1e0430d889f10c2 0xb2c1288243006a 0x1ff43e181990466))) (q (q (w 0x85402488a1094a 0x2584193832c842b 0x8cc165828f06b2 0xac179830a8487) (w 0x9e6056838d04a3 0x85610a82430331 0x5fc14886b106b1 0x85c10a42438596)) (q (w 0x12430588a0842b 0x5044174215842a 0x50610a84a50302 0x303a10ac0c30825) (w 0xb0c193808f06e2 0x11fc0aa83f5065a 0xc9c12042b187f6 0xbfc06684e2861b)))) (q (q (q (w 0x33631b85ad0066 0x1bd2192c2911079 0x191c0d1822f02c2 0x14456b87371232) (w 0x186c44f857710a2 0x26c02488a104f6 0xcce0a084a50ffa 0x81e1dc847b040d)) (q (w 0x33404782c30f82 0xccc1a783fb065a 0xc943c0819310fa 0x6641658b950c6e) (w 0x5043e1861b113e 0x12943fe80491142 0x4e406089aa819b 0x30614881590716))) (q (q (w 0x1cb42e884571c09 0x3043c080651182 0x186c5ca889f019a 0x1f0c0cc82cb04f6) (w 0x1ff402488a10aee 0x1dfa066c141094a 0x15c018803306c2 0x66616588648283)) (q (w 0x20ba199c3270915 0x182c06681e30332 0x6a2024c0491142 0x85c02440cd851e) (w 0x6a6191838e8093 0x50c3e341e380d2 0x17620a1c049172a 0xabc1b94217833a))))) (q (q (q (q (w 0x2b41c684270647 0x85c0b3803506c3 0x1ecc30d88331046 0x59a1c4c049024e) (w 0xfec3b984e1006a 0x20cc1c4838308fe 0xfa21c4c1270c36 0xefe174838f8156)) (q (w 0x13c21c4c3890fda 0x85c40787ed0b86 0xd1414f42178ae6 0x11fc1fd84e1053f) (w 0x49c56582171046 0xc8c41942178092 0xfc401a81270c36 0x218441943c9871a))) (q (q (w 0x59c01a83c90c36 0x1ecc1c48507042e 0xd341dc4217824e 0xe2610a8644869b) (w 0x49c191c8610645 0xf261c683f1006a 0x81210bc61f042d 0xf663e48205816e)) (q (w 0x4d21f3c3030be1 0xfa641a8135860a 0x15241b2886f08a1 0x11340cb4403833a) (w 0x230409e872d111e 0x215c1d4847f07f6 0x741e488830806 0x92c0ce86250fb6)))) (q (q (q (w 0x4f6024821707d2 0x85c10283bf1005 0xc14299413d827a 0x85c09e83d8840b) (w 0x85c6988834827b 0xafc0e788068753 0x2dc1fc80490786 0x2dc1f387ed024e)) (q (w 0x73e20880e50c4a 0x1c0c3f689190799 0x14cc1b1851b0c4a 0x59c2b6838d07e2) (w 0x2dc1f381cf0fb6 0x4f40cd85490752 0x11bc01b41cf8092 0x138215fc01d10ae))) (q (q (w 0xafc23f83fb01c6 0xe3419183f081c7 0x73c0718167006a 0x4f410b81270092) (w 0x1f2400e83a281c7 0x85c07187b3027b 0x73e17b816681c7 0x1cb420a85e70cc9)) (q (w 0x118c06f836f0686 0xda10bc5770142 0x1dc402882bf876e 0x1f5c17f8b5c8647) (w 0xea604783a38586 0x5dc0c284e300d2 0xd443083fb069e 0x100419381e2877f)))))) (q (q (q (q (q (w 0x201a0f1c4e109ca 0x1cdc48c811d02f2 0x59c1df88230fca 0x1242a4819d042e) (w 0x20d456580e30ee2 0x5e61a2834c823b 0xafa1a2c2f30651 0x9b4396434d8ac2)) (q (w 0xdc2e081e902e6 0x20843ab82630116 0x15243b8846305d2 0x12c014417386ca) (w 0x23c01d894f0772 0x8a2014c2e909f2 0x5dc0c280690586 0x5cc41183fb0052))) (q (q (w 0x1fb417481cf02f2 0x12441a8acb023a 0x10541a1402981c6 0x59c2bb819d0077) (w 0x17cc29987ed0ac2 0x2dc182829907ce 0x152407187710052 0x187c03c40298092)) (q (w 0x12e2088005004a 0x3c03cc0250f0d 0x814108861f1006 0x38c014804b02ce) (w 0x12e23184cc8053 0xc8a08ec57302ce 0x7620b9c5730336 0xfec1a784e30296)))) (q (q (q (w 0x2b2c08e803502e6 0x1dc402480290ae6 0x8241d3411d81c6 0xec4411832d08e6) (w 0x15dc0e982f10296 0x87441987ed0ada 0x20d400e80b707ce 0xa40718771023a)) (q (w 0x1f6a08ec0490a92 0x170c44641738c4a 0x5e6109862505e2 0x5cc69883030a65) (w 0x187c03c800502ce 0x215a0b9c11d01c6 0x223c2e182f111a2 0x74401839b06da))) (q (q (w 0x140b3803502e6 0x84c30f8079001e 0x38c0248029023a 0x1ebc11382f68053) (w 0x1ecc3b4800f07d6 0x217a014c0e30052 0xe141dd40e388fe 0x1eca08ec02919c2)) (q (w 0xa6014811d03d6 0xe94253847b16b9 0x11d43cc411d8bba 0x100c41588230296) (w 0x20cc08e85490816 0x5ce3f68ce10c36 0x1f424d82b11045 0x2464396882b0702))))) (q (q (q (q (w 0x1474381895f06da 0x6742a4842706c6 0x338430d8833023a 0x5cc0b3838d0fda) (w 0x5cc0b3838d12e6 0xb6c0ce8549023a 0xc1a08ec7ed19c2 0x115c415814b0aca)) (q (w 0x14740cb8363088e 0x1a5c46088db0e5a 0x26c10b825702ce 0xdc419811d0ee2) (w 0x33842a482db0c36 0xcb208ec7ed033a 0x52c1d884e503a2 0x24642b0828682e7))) (q (q (w 0x15240cb87370766 0x5cc4154185833a 0x208c0c2847f089a 0x6742a480a711b2) (w 0x121c29941cf8756 0xeac0e78167071a 0x1fb40ce8ce10a92 0x6120e7c11d106a)) (q (w 0x172401b41d188c6 0xae4299856104ee 0x9404d81d102ce 0x67408e8835039e) (w 0x357c08ec7ed19c2 0xc320e7c0490052 0xe04607406380c6 0xfec03187d70586)))) (q (q (q (w 0x11fc30d88330066 0xd8c1b28aa11046 0x11342e8844f0e5a 0x15240e7882b0b86) (w 0xa40b384a30092 0x138c1d4889883b3 0x20cc1fd80e300c6 0x2a84411861b08fe)) (q (w 0x1744227872d06ca 0x73c41585c3089a 0x128c024854903b2 0x6fc0e7c02902ce) (w 0x73c057838d0852 0x73e0248029023a 0x19a401c8161045d 0x76632f846107da))) (q (q (w 0x191c06980b90881 0x1c9c1b740d38e6e 0xfec01c816101a6 0x20843ab81d91046) (w 0x186c4198a531056 0x292201cc54908c6 0x19a436180d5178a 0x52c231802308c2)) (q (w 0x208c239803881a7 0x52c410875701a6 0x2742a48a531056 0xbfc1dc40398946) (w 0x5841578bec81a7 0x191c214808b045e 0x115c2e185d10e6e 0x76641180490a92))))))) (q (q (q (q (q (q (w 0x23c1e980d30259 0xdd400440d3864e 0x6fc41181d901a6 0xe40b38acb1056) (w 0xa402481cf0ee2 0x4b611b83b881a7 0x23c0c8807b009d 0xfec43084e302a2)) (q (w 0x2a840df80d3069e 0x170c22b85d10e5a 0xe40b385491056 0x12401481cf0ee2) (w 0x5340c8404f9596 0xee4253815309ca 0x52c209846d0a6a 0x59c565804f01a7))) (q (q (w 0x73c3b880290072 0xbfc1ed40398092 0x23c03b83b906e2 0x21841fd81510322) (w 0x14c0388588809f 0x9e3258715004e 0x18bc24e80951bd5 0x146c003802707be)) (q (w 0x257c34581bd17ca 0x1cb4399868511a6 0x174440780410e6e 0x66c2a485c3089a) (w 0xeac0b940078ada 0x324003882b08ea 0x2a410e88210eae 0x92003c01d1066)))) (q (q (q (w 0x2a42b680070096 0x2912003c01d1066 0x1c0b38387071a 0x170c22b8cc0804f) (w 0x1242b685491056 0xc1c33f83e28097 0x12c0a5831d08da 0xae41c38027004a)) (q (w 0x20cc054800702ce 0x47401c8835003a 0x99a003c0490052 0x12f426083d3027e) (w 0x2dbc17d4027864e 0x90416187d68073 0x208a025c3fb00c6 0x9c01b804b0072))) (q (q (w 0x59c415861b1066 0xe401b4027823a 0x12ac013847f1046 0x20ac30d88330776) (w 0x9e08e827102ce 0x1b6450a83af006d 0x113420383650832 0xe8c44c404b9056)) (q (w 0x12c41183fb01c6 0x2262025c327011e 0x12402584e5077a 0x6b4293404b9066) (w 0x238c01b837914de 0x208c1b284190db2 0xeec013804b08fe 0x186c22684070b86))))) (q (q (q (q (w 0x9c40b384a31056 0x1242a48029000e 0x170c2698924804f 0x124a025c82b089a) (w 0xb0c1a240538ae6 0x14c411804b0482 0x20cc0138aa10dce 0x20ac203844d0c36)) (q (w 0xeec13880490a92 0xa40b384a3000e 0x11342e180ea804f 0x12e0b38a231056) (w 0x82444c83ab09c9 0x15b40258009065a 0x12e12581190e92 0xb140dc896f007d))) (q (q (w 0x357423f88071046 0x1d2408c819b0096 0x59c013844d106a 0x92c2a488210eae) (w 0x9c41dd8a231056 0x124014811d000e 0xfe0aa82b2804f 0xeec13888ef004d)) (q (w 0x1c0248029023a 0x9e4778166800f 0x12e179814900d1 0x223a038c19d1581) (w 0x65c072844d003a 0x1c4460872d0c4a 0x189408c407182ce 0xa430f80711006)))) (q (q (q (w 0x2b12038c0070092 0x1c603884750296 0x1c03882730e0d 0x1de30f800680e3) (w 0x17bc2f884a91b7d 0x113a075c85703e2 0x234c1b2864d022e 0x11342e185d10e5a)) (q (w 0x21c1eb8ba4822f 0x38c03483d3011e 0xfec03189ad0482 0x61c44c811710ae) (w 0xad416882bb103a 0x6cc1f78394810f 0x1b5421b83410436 0x294089851d0c62))) (q (q (w 0x19341ba844f012a 0x1ab4421876306ca 0x1cd4362895f0e6e 0x174439688d30942) (w 0x21c22684070b86 0x23c27140878a92 0x82a04ac1090afe 0x11342e182c3051a)) (q (w 0x38e04a87d6814b 0x38c0cd8213035d 0x11fc1fd8063014a 0x11342e8808710ae) (w 0x1242a4888f0b86 0x2ccc120837e810f 0xec423a814b0586 0x189410080e5010e)))))) (q (q (q (q (q (w 0x59c003802900ee 0x1c6003828100e2 0x14043c61f00f1 0x1c0b38071014b) (w 0x396177853280e3 0x215c1fd806301c5 0x741d8888f08aa 0x38c036819e81c7)) (q (w 0x3cc430406d87ea 0xb0c1ba889910ae 0xe0409740f3803a 0x215c1fd8037149a) (w 0x286c15e8455002e 0x1a5c122864111b6 0x1b403e819f0426 0x85444780f307ea))) (q (q (w 0x744018df5033a 0xe3401486250fb6 0x1c0f5807700e2 0x1c447880490a92) (w 0x200c00e8e1c8213 0x44e30f8079001e 0x13e0478745009d 0x1a4096808f0011)) (q (w 0x190a004c2f305da 0x2419541178a6a 0xfec02781168013 0x24455404f869e) (w 0x42408981b70c4a 0x45e03b8071000e 0x45c1ba804f01d5 0x189445580d3111e)))) (q (q (q (w 0xa040148113036e 0x42403b800700e2 0xd3c1fd81ae809f 0x115c17885d110ae) (w 0x22ac069888f0b86 0x1240cd854900f2 0x40c315851a81d7 0x1a244af8be9011a)) (q (w 0x174439b872d0c8e 0x22340bc85c308ae 0x84c0cd854902d6 0xf8a046c76105a2) (w 0x1a9c046846d062a 0x741c382b90ac2 0x1e4312821301d6 0x13c02484110502))) (q (q (w 0x1c038810900ee 0xa619d80078052 0x4f2027c08f16f5 0x1e00387b30052) (w 0x49c055893510b9 0x15416a40298356 0x234c4af8bc10a3a 0xd942e889110e5a)) (q (w 0x1dcc36b83f90a8e 0x17744108757024e 0x13e202ac5771066 0x2d74047818b073e) (w 0x16bc038c2ff0586 0x208c2aa83fb00ae 0xe9402a8771044a 0x20cc0b385dd0fda))))) (q (q (q (q (w 0x24d412d40559296 0x7a401b40778156 0x1cb40f682d4811b 0xba403b8771011a) (w 0x1c203bc1670356 0xfec02b85af0066 0x15403b88230aaa 0x12430d88331296)) (q (w 0x177c6554055800e 0x29e46088517049a 0x1c61b284070aee 0x1b6403bc171006d) (w 0xd9403885e10832 0x186c41987730a8e 0x106c0398407089a 0x9c40b380490fda))) (q (q (w 0xba412e407180aa 0x15602a827100e2 0x15dc2a3845f158d 0x64c120877080e3) (w 0xdc5ae852f011e 0x15c2d782ff0586 0x208c055c3fb0aaa 0x186c419894b00e2)) (q (w 0x1c02482db014e 0x1c60b380550946 0x117c1b2844f0f99 0x232075c5470946) (w 0x3ac3b8809d168e 0x128c0d5836508be 0x138c239882a811b 0x274297808f14a6)))) (q (q (q (w 0xbfc3b8803716ba 0xfec02b867b0066 0x186c419808d1046 0x15425180070092) (w 0x15e03887ed02ce 0x208c038c2fb006d 0x186c419894b0156 0x9c43f6841b014e)) (q (w 0x2ae2e187cc811b 0x16b2075c1ab0f99 0x10641f686d9017e 0xde421784070392) (w 0x29042b0803701d6 0x256c40382b50baa 0xd9422f80ab04fe 0x6ac4d988230a8e))) (q (q (w 0x23413884a30bba 0x1240b3805500ae 0x186c41980071296 0x2fc05a8dc2817f) (w 0x59c02a8057011a 0x2202ac0070092 0x208c257882b06ea 0xd430d8833077e)) (q (w 0xef4015400980aa 0x1cc06e838d00af 0x154003800904e2 0x159425740098fda) (w 0x8a4015408d8296 0x234415837501ba 0x1c02a838d0706 0x208a015c61b1066)))))))) (q (q (q (q (q (q (q (w 0x186c419802b0282 0xae02a838d000e 0xac13880dd00ad 0xae02a8007071a) (w 0x23c5ae802f1045 0x6a41968375064e 0x24640d183f502aa 0x20ac22b85d10e6e)) (q (w 0x186c41980d31072 0x24015877100e6 0x12400387ed0aee 0xe6c6e1400980aa) (w 0x1c00480550057 0x2364c2800680af 0x186c41980d3180d 0x1c0048055011a))) (q (q (w 0xfdc26b400980ae 0x25dc24b801d0bda 0x15040d581350f9a 0x124003801d010a) (w 0x2441a80a90fda 0x4d408381a280ab 0x118c2e887371232 0x15040b380550ee2)) (q (w 0x124003801d010a 0x20d405487ed0aee 0xe340bd40558012 0xa6423b4057870e) (w 0x23c54480570ee2 0x81415c80e509ae 0x74042854100aa 0x1fb42bb8049000e)))) (q (q (q (w 0x15600488350152 0x1fb409a80a700e1 0x108c1d040578152 0x12f460c885d06ee) (w 0xc423f84970982 0x23c26b85ed09a6 0x4d4053844d0aee 0x9c420d80571046)) (q (w 0x1540398049000e 0x2441a80a90fda 0x7cc17683ac80e3 0x15c4118071065a) (w 0x1cc20d82710092 0x20d405487ed00aa 0xe3407840578012 0x15c0b382b901ba))) (q (q (w 0x2a43f6805500e6 0x260038009106a 0x1560e582d50e59 0x2e437b84cb1631) (w 0x134c61d843306ee 0x15e203803108fe 0x1243ab83c51045 0x18c6d54071889a)) (q (w 0x2ac038861b1066 0x1c48182930356 0x15c1da408d82ce 0x1744411872b142a) (w 0x2142b6854100aa 0x11340468835003a 0x2402482931206 0x59c00381ab0156))))) (q (q (q (q (w 0x7ec2db805280ab 0x1dc37c40538946 0x208c2a383650a2e 0x15e22684070092) (w 0x138413383fd0759 0x49c0148c65074a 0x3802014c03108fe 0x1fb430d883300c6)) (q (w 0x113402b802901da 0x9c40b380071206 0x242b985dd00aa 0x117c37840298092) (w 0x2ac4118903006e 0x242b681670356 0xa441a801d010a 0x12a03bc049000e))) (q (q (w 0x263c13383811922 0x11fc0188903085e 0x9c4014883500ee 0xe42014c00700aa) (w 0x374128404b80c6 0xa60038029071a 0x20d202ac57304e9 0xc9c43140638c36)) (q (w 0xbc187407782ee 0x27fc1c886930586 0x1c41fd829f00ee 0x24003882b0b86) (w 0x59c03188330052 0x59c3938054805f 0x11cc14f84e280ab 0x52c02a882307f6)))) (q (q (q (w 0x20d40048049005e 0x3802017c0631066 0x20ac02b829f00ee 0x2441a8573000e) (w 0x59c03188330092 0xbc13e87ed04e2 0x1b8202ac0290ee2 0x10041cc405785da)) (q (w 0xef407d805700d2 0xbc13880550296 0xea017c0631066 0x1fb42bb81a100e6) (w 0x2141f3856d0a82 0x118c017801d016e 0x24003804902ce 0xafa017c0290ee2))) (q (q (w 0xee41a85730342 0x115c01d8c070fd9 0xa43b880071056 0xcb201dc0490012) (w 0x52c23683a705e6 0xee01780350076 0xec13e802b0fd9 0xbc0148771000e)) (q (w 0x1cc03780368057 0xf9c04288070fda 0x124015801d005a 0xd40148009000e) (w 0x3054134402b805e 0x1754403802d807e 0xbe3b8882b0892 0x20e40298e011045)))))) (q (q (q (q (q (w 0x186c419802f00ae 0x118c07687ed0516 0x301c0e9402f8ee2 0x15042b6803b8ee2) (w 0xbc41a801d010a 0x24014802b02ce 0x20d2029c049000e 0xac0b3802f0756)) (q (w 0x1c02480090052 0x13e403d816e80ab 0x1542f68dc10796 0x1a40ff87ed0516) (w 0x8240aa82ed100e 0x14c0a583b1065a 0x20d400e80850a82 0x1c0248167005e))) (q (q (w 0xac01487710012 0x68403988a8805f 0xb7402485730052 0x14e004802b106a) (w 0xa2c12e802d0611 0x20ac22b80530fda 0xa43b88009000e 0xf94184402d8056)) (q (w 0x34c30d808480a7 0xa40038835005a 0xea015c02f0056 0x7404285410ac2) (w 0x2041f1402d8092 0x1a9c016814b08da 0xac00e83870572 0xa40048007005e)))) (q (q (q (w 0x113414d80368013 0x25434940298ba2 0xae118847f07f6 0x151c22685c30051) (w 0xdc40482fa8053 0xac42b80290302 0x240c30f8625010a 0x1404381670526)) (q (w 0x124003800902ce 0xa61fd804a800b 0x34c2016c61f0011 0x11fc0188c651ad2) (w 0xef444c833510ae 0x1c016888f0526 0x1c69f80490012 0x59a002c00502ce))) (q (q (w 0x160048005014a 0x7404286250011 0x53a002c007000a 0xd443081e304be) (w 0xbe002838d024e 0x10a2014c02910ad 0x141c680af037e 0x99404988f48077)) (q (w 0x246401b8a8d06be 0x1cac39b81a511c6 0x151c0cf85d100da 0x3cc42b80e307ea) (w 0x9e431280850056 0x6ac01688431206 0xe240c0838d0092 0xec06d811b000a))))) (q (q (q (q (w 0xa2015c009000e 0x2104460872d022a 0x240c07983f5033e 0x1894042802f0c3e) (w 0x6041c480db0056 0x2400380490076 0x187c3c34029800a 0x215a014c0090052)) (q (w 0xd3c44783630006 0xba40e1836d085a 0x277c02480350736 0x1b6c03f81948007) (w 0x104c23680c51b8e 0xef40648c070296 0x36944ef800300a6 0xa4007802d1006))) (q (q (w 0x1400480070356 0x7431280848007 0xe00380090006 0x16077829102e9) (w 0xdca003c333099d 0x138445283c7073a 0xe34056829107e2 0xaa2004c0350466)) (q (w 0x1e0c68291000e 0x59401f83ff0219 0xd641aa80c10272 0x3e0c682910596) (w 0x11ec157402985a6 0xa016c04f0057 0x186c3c2402f800e 0x3bc1ab403b8c6e)))) (q (q (q (w 0x81c3bd404b8466 0x111c0a5808f0dca 0x152437a83d50916 0x12c30d878505b6) (w 0x1db4165819d0076 0xee02480030672 0x1f04027c2c3087d 0x186c3c2803b00a7)) (q (w 0x1da2017c003005e 0x1c03c403b800e 0x1e001803b005e 0x34e2017c2cb0005) (w 0x241c58881089a 0x1394193814b0522 0x2b745488497088e 0x6342b982d904f6))) (q (q (w 0x1240cd85490006 0xbd406c88008077 0x186c01d829106aa 0xbc0038003031a) (w 0xc003802f0052 0xc9c2d084f88053 0x1f1c01dc38b03ee 0x243de804d0c36)) (q (w 0xd64113800f0f5e 0xa4165829106aa 0x1c0018337031a 0xa619c876c8013) (w 0x13941fd814b0e3d 0x14c026c44709c2 0x2b745488053892e 0x15242b98b2f05b2))))))) (q (q (q (q (q (q (w 0x1da430d87850336 0xc02480090052 0x1bc40e4009800e 0x9ec0078037048e) (w 0x3e14887c90496 0x3c014c2d31005 0x4dc01d400f8596 0xa441ac800f1156)) (q (w 0x2403c818d0596 0x1e0018049000e 0x115c09282071119 0x26047814b088e) (w 0x2d2c3f8834f0055 0x2f4376843f06ea 0x234c03e88010ff2 0x174439b872d1232))) (q (q (w 0x15241ab83930012 0x52c322808f050a 0xc9c267804b0672 0x30b43eb40098596) (w 0x115c44682c3006e 0x230446d872d032e 0xb6c04d82570d2e 0x12c0a58285033a)) (q (w 0x1f041658327099e 0x1c30d80090996 0x2002007c0490006 0x243e0800f009e) (w 0x1c30d83390092 0x26001848b0006 0x4c415b823716f5 0x20443eb400f811e)))) (q (q (q (w 0xc9c3e084cb0586 0xd3c3db403b811e 0x1ef4396802d0e72 0x9145c284f71182) (w 0x1bd419c81470f5e 0x3c025803b06b2 0x1240a587bf0b86 0x1f1c31b80c908f2)) (q (w 0x2424580030c36 0x315a004c0070006 0x152444684570b86 0x125c026400f850a) (w 0x1f0402082d9068e 0x3a40d48037003e 0x1242a485730006 0xdc02986ae805b))) (q (q (w 0x115c40982c70baa 0x186c0a5800f005a 0x2414280490006 0x15cc26680070192) (w 0x1c0048049050a 0x2a42007c0030916 0x52c3df883908ae 0x1f043ad83b6805b)) (q (w 0xb419482c3006e 0x186c3db87c707f6 0x1ebc0d082d904b2 0x3c165833917aa) (w 0xc02480090ae6 0x16c33e4009800e 0x1cdc48c8b850346 0x223c02584570ba2))))) (q (q (q (q (w 0x1524193814b099e 0x1c3e482850092 0xce440185770596 0xc24580090006) (w 0x1cb44af8914801f 0x152414284570ba2 0xd8c5fc402d8b86 0x215c03280470ac2)) (q (w 0x1a418c8509174a 0x6a401b83751006 0x66c06483f501d2 0x1cdc48c808f064e) (w 0x152414284570ba2 0xb445581370b86 0x1c3e4814b111e 0x240018049001e))) (q (q (w 0x207410180288077 0x1cdc48c82cb0076 0x223c22b85c30ba2 0x1242a480030296) (w 0x1c00487c9050a 0x1e001848b001e 0x1a004c19f0fd5 0x182003c0030332)) (q (w 0xcfc3c183270982 0x1c16583ff0916 0x1444003400f8006 0x3c00e87e08053) (w 0xb43fc403b800e 0x246442087af1002 0x494016c5d10e6e 0x11e02488b10c8a)))) (q (q (q (w 0xd3c0a186450059 0x37041e584e1088e 0x2401480470572 0xec17e82e70696) (w 0xa241898025001e 0xc02482cb0522 0xa3c1388007003a 0xe01782670006)) (q (w 0x189c00140079336 0x2eb2003c007001f 0x76c33940238046 0x4cc70f80971042) (w 0x1cdc48c8ce104a6 0x2f0c2bb872b048a 0x116c152872d12be 0x1d5c3f6819d0a92))) (q (q (w 0x7840b3402586ce 0x1242358305004a 0x963b880070006 0xab413780c302ad) (w 0xf34101880702aa 0x116c15287371232 0x33843f685490ee2 0x114c4ec8a908053)) (q (w 0x2a0405684711056 0x338401481670022 0xa62a487710fda 0xe3a016c90107cd) (w 0x9428380291702 0x1dc400380030092 0x127c66182a4804b 0x201a014c45b014e)))))) (q (q (q (q (q (w 0xad417780370fce 0x15841e8402f8556 0xa40b3802f0077 0xc3f68ce1033a) (w 0x1c31f80490a92 0x9ba017c0250ee2 0x20ac40380c302aa 0x1044f68453048a)) (q (w 0xa40b3803b006e 0x15243f68ce105ae 0x11e22d84cc8083 0x1364af872d0e19) (w 0x1c6c35d84d50fa1 0x43178409091a 0x7f437481db0862 0x238c34288d301fe))) (q (q (w 0x1cac39b872d0e5e 0x11bc2e087110ba2 0x17bc427804d006e 0x15842ba856d0ace) (w 0x1d5c22d849f008e 0x141c02085491042 0xc3b88025005e 0xf42000c0070092)) (q (w 0x10f43118047973e 0x170c2e8872d12be 0xa34511882b08a6 0x15240008167015e) (w 0x9401785070082 0x1c02480030ee2 0xc130882a8003 0x10438088f91446)))) (q (q (q (w 0x1c00180490a0e 0x2e3c49182a280a7 0x382c08f84f303ae 0x3fc34f8a150cea) (w 0x22c19e86d90dc6 0x20843ab882b11c2 0x288c0248575093e 0x15842f782b5109e)) (q (w 0x2f9401b8b3d0e22 0x4138854900a6 0x9401785070082 0x12400180070ee2) (w 0x1040008271004e 0x1dc4012802f0a0e 0x600380030092 0x17bc2f880f51669))) (q (q (w 0x189c0004025860a 0x188c00140018006 0xa8415a83e0804f 0xbe43f681ef033a) (w 0x189c2a4883301fa 0x1c0018049004e 0xbe00080c90776 0x1332020c0a103a1)) (q (w 0x1562f780538ac2 0x1d1c39b86750079 0x107c01b816d0b82 0x15415a884f009a) (w 0x27424f86fb06d2 0x152402087ed005a 0x20843ab819b08d2 0x17bc6128b9e805b))))) (q (q (q (q (w 0xf442348052807b 0xbc313802d02ce 0x12400080c90776 0x1eca000c0070006) (w 0x23ba000c001001e 0x24042f9402d926a 0x13617c802f860a 0x29c17d89b31045)) (q (w 0x1341ee8293006e 0xbe44a581ab0f9a 0x13604280fd0fda 0x68c18d815516bd) (w 0x1cdc48c8647005e 0x1dc403984690e8e 0xdc2bb852f009a 0x21407e82f90fda))) (q (q (w 0x40018049004e 0x9e0018627000e 0x256a017c0571b55 0x2ec1b8404d8606) (w 0x14e1b980ad08fa 0x417682f31531 0x1866b3800080ab 0x208c240841d006d)) (q (w 0x1f34149842f00c2 0x68400081ab0006 0x124013800f0fda 0x188c419406182ce) (w 0x3c001806100c7 0x15e4029823c80c3 0x2b42c885ed173e 0x1c0308a81004e)))) (q (q (q (w 0x3c0018063001e 0x1360038001009a 0x14bc1db85610541 0x11a401b805384fa) (w 0x17b2030c7710342 0x1840b38a81069a 0x1dc413e81a108d2 0x3c00380270092)) (q (w 0x2026c003009a 0x1343f6830313be 0x1742003c007001e 0x1f342298d4f038a) (w 0x2ac1c187570006 0xb5c0d080010356 0x14bc00380270fda 0xc2a026c00f0092))) (q (q (w 0x214026827100aa 0x212026c0370002 0x13449a803113ae 0xc600780010356) (w 0xb5c2e880df0389 0x170429781a104fa 0x301c0178000809b 0x1fb400080850516)) (q (w 0x1dc40018469009a 0x1c3ab83830062 0xdc0078049004e 0xbea017c0030c46) (w 0x9c43f681e7014e 0xc401c87cc8063 0x12424f810f04e2 0x1d5c00380270006))))))))) (q (q (q (q (q (q (q (w 0x3c055802f1046 0xfa018c0010356 0x44469f815502ae 0xe40d5802c8073) (w 0x9c0188167007a 0x4001800f000e 0x3c30e8835006e 0xa743f2402d8006)) (q (w 0xc63b880730136 0x145c0ef81dd0311 0x1b7c33a88db1b1a 0xe622c83650dc6) (w 0x17b42128439173d 0x15c1358cfb0216 0x151c28b83630516 0x34201ec03d05d6))) (q (q (w 0x22c13581c10172 0x9c402b89ff1b86 0x257c323872d0e72 0x17043b8803d0e06) (w 0xc601887ed010a 0xc42428cf9008d 0x1dc401c816702da 0x119430e88350002)) (q (w 0x208c01680030a8e 0x1240138007005e 0xe40b3803b001e 0xc2a3861d106a) (w 0xbc411802d0ee2 0x3c0248027000e 0x60018623006e 0xbf41aa40078486)))) (q (q (q (w 0x1c165829106a2 0x188c000817f0006 0x1acc03440078006 0xa441658d2b0592) (w 0x1f1c013c04f001f 0xb0c007402d8002 0x114c521888c805f 0xbc3b081c5032e)) (q (w 0xb2c2978383087e 0x4e2018c27b0522 0x3e00781590352 0xb5c13d80290061) (w 0x2002018c19b0a5e 0xb40188039804e 0x1240018001000e 0x2018c0030c46))) (q (q (w 0xc6018803b8672 0x5fc17e82cb0445 0x312c446403d8002 0x161442a888104ca) (w 0xf4014843f004e 0xc41bf800304f6 0x1240cd80010a5e 0x188c000802d0072)) (q (w 0x3841be40278006 0x3c1728158805b 0x2464101881d1156 0x215c23281970e6e) (w 0x200a007c02d0c3a 0x188c007802d8c3a 0x40018049004e 0x3e00083390062))))) (q (q (q (q (w 0xd5c19681510929 0x9e16682e50352 0x9c0d4823f0961 0x264005402785ca) (w 0x24644af8257002a 0x1cdc396801111c6 0x1d1c029800b8e56 0x684021846904fa)) (q (w 0x462e0852f066e 0xbf400880830f5d 0x26c14e85d08023 0x14bc021846904fa) (w 0x6643d740158b82 0xc0078011002a 0x8aa008c0010092 0x170429780410016))) (q (q (w 0x124021827b0336 0x400783370006 0x27437485e48017 0x32d45a54015893e) (w 0x2fa400a87f70a02 0x191c469852302da 0x1cb42b085750ace 0x8ac400801f0e6e)) (q (w 0xe5c3b68623050a 0x6ac00587530fde 0x3c00080030022 0x22aa005c5c10092) (w 0x210440e8145004e 0x9f43a387371232 0x14bc311861d0f0e 0x124005802d0b82)))) (q (q (q (w 0x2e00780010006 0x2a007c1830261 0x3c1ad400b8076 0x2c01b400f86a6) (w 0x4613e80428017 0x563c280411101 0x7e000800b049d 0x2c00186230049)) (q (w 0x8b4147800e804b 0xb7a007c0ef0f92 0xdac013c2450dde 0x6745b180df0686) (w 0x1e1c13e800f0a92 0x210c3b18337000a 0x220c22d88030aee 0x40018049004a))) (q (q (w 0xb3c086400f8016 0xfcc3df874d05c2 0x20c165852f1c26 0x1ebc01b848b067e) (w 0x124021808317aa 0xc0058001067e 0x9404187bc804b 0x960058001067e)) (q (w 0x200422582350601 0x384c3fc862305c2 0x10c24582850082 0x1524001800b0002) (w 0x124007801f004a 0x2fa4233891e805b 0x191c4af8505050e 0xc639b872d1232)))))) (q (q (q (q (q (w 0x44152819d02da 0x1fdc3bd8759168a 0x2c340128549005a 0x3c0018049003e) (w 0x7e0ce80288023 0x200c091854904f6 0x24643238282804b 0x1cdc41c87468053)) (q (w 0x402487c90052 0x9f4001845d0aee 0xa42a4801e8053 0x220c012878704fa) (w 0x12400780111006 0x482007c0010006 0x460058001067e 0x4400081990f91))) (q (q (w 0x64315401f801e 0x27c315401981aa 0x191c3b18b5f0032 0xf0439b89190a0a) (w 0x9f41db85770a12 0x66401819d0f0e 0x8341ab81610045 0x3bc20880190442)) (q (w 0xb2c39b86850c8e 0x200c3c3827d033a 0x1e1c2bb822b08d2 0x1c00f80371006) (w 0x4400580010006 0x312a003c049001e 0x215c0178561039a 0x18dc01b8b57111e)))) (q (q (q (w 0x22ac46d845308ca 0xb0431186971436 0x19c40e807d048a 0x67413d85490522) (w 0x8aa00cc7871006 0x11a40b6809b0062 0x152413d819d0032 0x1d8c2bb8007003e)) (q (w 0x3c20880111006 0x2c00080030092 0x187400140018076 0x185400e40018002) (w 0x430b88350007 0x1f2417e87a4800f 0x1c0bf80e10522 0x185400040078f8e))) (q (q (w 0x2a6c1a488568017 0xa3c1728359103a 0x1f24119823b1076 0x2c00e8079106a) (w 0x1f1c00086170092 0xd844414007800e 0x4dc28988570806 0x49c0d58049003a)) (q (w 0x203c11c8854801f 0x1240d080010b7e 0x2202008c56104f6 0xbf407380110a66) (w 0x2c0e3800f1156 0x3e0008617000e 0xad440e83170209 0x1e41a180df048a))))) (q (q (q (q (w 0xb946154011803a 0x244178881d041a 0x44441886110ae 0x6ac0d0801d026e) (w 0x1e4119854904f6 0xbf429980148023 0x71c00780111156 0x185c003827b0016)) (q (w 0x1e00085bf0092 0x1c007c60b0001 0x40018802800f 0x430580071002) (w 0x100457280c08007 0x100c441838d09c2 0x4dc3e4851310ae 0x1e0c68049003a))) (q (q (w 0x2204008c38700e9 0x1a5c50d88db089a 0x2234004807d048a 0x1f1c11c81f505ce) (w 0x13946ed832e8013 0xe341c38cf9082e 0x2442a84031102 0x22ac45887c70522)) (q (w 0x1240d080e1000e 0x71c0c6800305ae 0x1e00580010c2e 0x9ec3e3801d0245) (w 0x430b81c7000e 0x122003c00f0016 0x58c21340098146 0x220c01b897b06c6)))) (q (q (q (w 0x15240cb836f088e 0x215c00487c9026e 0x1a5c46d81a1003a 0x514460872d0e72) (w 0x9f402480010b7e 0x4400a400980f2 0x2445588b10f8e 0x9f40a2869711b6)) (q (w 0x430b8079038e 0xb5c02481a10016 0x430580070006 0x200400e89088007) (w 0xe000800b0006 0x22423a88dd1819 0x1e03c801d111e 0x1c6d685fb04a9))) (q (q (w 0x363437c8a1511c6 0x215c02487c90002 0x144c0cd8037003a 0x12407081370f92) (w 0xc03c8297031a 0x2c00e8617038e 0x2bc1e740078002 0x144c1b981b08013)) (q (w 0xac07c8009026e 0x1c02c838d015e 0x12403c818d052e 0x430b81c70006) (w 0x2a6c36040078016 0xa8a004c2950476 0x79407f85850bfa 0x15842ba856703aa))))))) (q (q (q (q (q (q (w 0x175c2df851712f6 0x46024852f0002 0x23e420285bb1945 0x12437c87010d3e) (w 0x40415340158002 0x145c008856709a6 0x10042dc8311002a 0x1ac02f805d031e)) (q (w 0x195c02483650a5e 0x14bc0048857001a 0x255c42187630092 0x118c00e80b1103a) (w 0x8ec0ad8007013a 0x185c0e38003052a 0x2601b800b0002 0xdc40be8307065d))) (q (q (w 0xd3c338886109c6 0x41fd842b05c6 0x36005801d0006 0x136c0c7802b1749) (w 0x7423684350cae 0x19c419881e48023 0x10846e140158002 0x4fc00a832f09f2)) (q (w 0x2b94190831f0802 0x8ec00e800106b2 0x56001800b052a 0x5f43e080c712d1) (w 0x3241bf8011002a 0x2402c800d000e 0x430b81c70006 0x92421840098016)))) (q (q (q (w 0x120c40e85d7081e 0xc1db857501d2 0x210c3b18617038e 0x2f0c469872b0336) (w 0x1cb44af8be508c6 0x11e400085bf06de 0x1242a480070192 0x2c00e80090f92)) (q (w 0xa24542400d806e 0x12409b88610f82 0x71c00680590012 0xc00580010c2e) (w 0x1614132888e8023 0xd8c10685ab060e 0xedc28482f10ac2 0x4402888570ab6))) (q (q (w 0x32423c81370b7e 0x243e4819b000e 0x3402c8049003a 0x2c0008617038e) (w 0x22aa003c0370006 0x71c003820f0b96 0x2c00180010c2e 0x8cc01a88608007)) (q (w 0x43058002800f 0x2613e83428007 0xc006c6130001 0x36ac25b84e28007) (w 0xd3c21580330afe 0x1cb439c885707f6 0x33407781a31182 0x16fc024883b051e))))) (q (q (q (q (w 0x174c401827d0002 0x743c3801d0006 0x185c0e387c901c2 0x182c3e3801d0002) (w 0xc10c40118002 0x30945c485f2802b 0x66401833f070e 0x14ca008c00d0021)) (q (w 0x1bbc00d401f867e 0x6ec1178b7703f2 0x1a1432380030442 0x67428e835d0e6e) (w 0x1242a4872d12be 0x8e06588548037 0x4c48c801b04a5 0x67439b86850376))) (q (q (w 0x2b9402540138092 0x3bc119813b008a 0x4c045809b006a 0x1a140118221041a) (w 0xc02882a50e6e 0x6740d58b2f0a92 0x3403c80490022 0xc5c4ed80b28027)) (q (w 0x87a012c3930037 0x1a3c06782bd02d2 0xe8435f80b9002e 0x69c1bb837b0886) (w 0x16b42c285250e1e 0x20644bd856106c6 0x286c22b888f006e 0xb04471864111b6)))) (q (q (q (w 0x67c3488697048a 0xcdc04d802500fa 0x2cbc2a480010b7e 0x124008819d0356) (w 0x18dc1a7838300f2 0xc00f88ab07f6 0x22ac0038013001a 0xc0068013003e)) (q (w 0x131a003c0010c16 0x62009c387184a 0x182c003800302ba 0xcfc00940078002) (w 0x4a446f40139156 0x6ac1488417064a 0x1c0c6838d0022 0xc00680130c6e))) (q (q (w 0x440da85128023 0xc009801d0056 0x34003818d071a 0x71a003c0010c16) (w 0x430b80118c26 0x430580070027 0x185c0078010800f 0x152c3e440178002)) (q (w 0x182c0c680e10522 0x6600b80010006 0x223200fc24f1005 0x17cc2268b350042) (w 0x144c455833f030a 0x29c0ce88d90046 0x1242a480170006 0x9608c88028043)))))) (q (q (q (q (w 0x8c4bb824f02bd 0x67401088d9092e 0x43098025014e 0x152400b80070006) (w 0x7a010c0490032 0x5c001802104f6 0x66000860b0032 0x6400b82970029)) (q (w 0x6641d8016802b 0x1f2400c80d700b5 0x343e38025003a 0x5403c80070092) (w 0x22aa00cc003002e 0x158402d85f30036 0x9414381ff0346 0x1c0018497001a))) (q (q (w 0x246404e8463002e 0x1242a4836f0e6e 0x42df8019050a 0x199200dc01500f2) (w 0x6c0068025033a 0x1524142836f0e5a 0x1e4231809d0032 0x42df80070092)) (q (w 0x4aa007c00f002a 0x3dc107401584e2 0x5c0038003001a 0x184c440400f801e) (w 0x43058883003a 0x3e0078007002f 0x1f1c00e84ff0f91 0x8cc00180ef001a)))) (q (q (q (w 0x44000860b001e 0x430580010c2e 0x3c00180048023 0x37c5ad8026800b) (w 0x118c5e180a10012 0x152400085bf0006 0x92004c049033a 0x210c455800916e2)) (q (w 0x8cc00180ef0c2e 0x1cdc323800d001e 0x42df85d10e5a 0x152403c8463000e) (w 0x462004c0490022 0x1c03c80090082 0x1400680490022 0x52002c0010c16))) (w 0x14001800f01de 0x5c000860b0026 0xb000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h58 h60 h64 h81 h91 h105 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2280359 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4030,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1149 7),Z2057,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4136,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u60 Z1412 60),(R Z2270 u124 124),Z3510⟩,⟨Z609,Z1544,Z2468,Z3782⟩,⟨Z797,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z2802 u114 114) u117 117),(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,Z1209,Z2156,(R u64 Z3279 64)⟩,⟨⟨Z456,(R Z4156 u114 114),Z456,Z456⟩,Z1463,Z2347,Z3591⟩,⟨Z678,(R u91 Z1585 91),(R Z2567 u58 58),Z3830⟩,⟨Z882,Z1866,Z2895,Z3973⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4095,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1229,(R (R Z2219 u105 105) u123 123),Z3335⟩,⟨(R u91 Z525 91),Z1506,Z2373,Z3652⟩,⟨(R u7 Z720 7),Z1627,(R u60 Z2658 60),Z3876⟩,⟨(R (R Z1017 u82 82) u83 83),(R u37 Z1911 37),(R u60 (R u57 Z3001 57) 60),Z3992⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4117,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),Z2238,Z3390⟩,⟨Z577,Z1527,Z2414,Z3713⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),Z2753,Z3931⟩,⟨Z1097,(R u37 (R u7 Z1973 7) 37),(R u64 Z3172 64),(R Z4011 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1175 71),(R u57 Z2070 57),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z4141 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1421 91),Z2276,Z3534⟩,⟨Z641,Z1548,Z2476,Z3787⟩,⟨Z801,Z1828,Z2832,Z3959⟩⟩,⟨⟨⟨Z164,Z4070,Z164,Z164⟩,Z1215,(R (R Z2166 u105 105) u122 122),(R u64 Z3284 64)⟩,⟨⟨Z460,(R Z4161 u115 115),Z460,Z460⟩,Z1471,Z2358,Z3615⟩,⟨Z688,(R u91 Z1590 91),(R Z2620 u49 49),Z3854⟩,⟨(R (R Z938 u17 17) u27 27),Z1870,(R Z2906 u128 128),Z3978⟩⟩,⟨⟨⟨Z289,Z4104,Z289,Z289⟩,(R u57 Z1254 57),Z2224,Z3351⟩,⟨Z546,Z1510,Z2377,Z3661⟩,⟨Z728,Z1643,(R u60 Z2662 60),Z3882⟩,⟨(R Z1021 u83 83),(R u101 Z1933 101),(R u64 (R u60 Z3057 60) 64),Z3997⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4121 u114 114),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u60 Z2242 60),Z3433⟩,⟨Z587,Z1531,Z2424,Z3721⟩,⟨Z769,Z1729,Z2764,Z3940⟩,⟨Z1122,(R u101 (R u71 Z1999 71) 101),(R Z3183 u58 58),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,Z2117,(R u64 Z3268 64)⟩,⟨⟨Z444,Z4146,Z444,Z444⟩,(R u91 Z1426 91),(R u101 Z2311 101),Z3563⟩,⟨Z652,Z1553,(R Z2485 u128 128),Z3816⟩,⟨Z805,Z1842,Z2859,Z3964⟩⟩,⟨⟨⟨Z187,(R Z4074 u115 115),Z187,Z187⟩,Z1221,Z2191,Z3321⟩,⟨Z485,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2365,Z3632⟩,⟨Z697,(R u91 Z1597 91),Z2650,Z3861⟩,⟨Z976,(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128),Z3983⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4108 u114 114),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1311 u58 58),Z2228,Z3359⟩,⟨Z568,Z1514,Z2381,Z3668⟩,⟨(R u71 Z740 71),Z1653,Z2666,Z3901⟩,⟨Z1038,(R u101 Z1937 101),(R u60 (R Z3076 u58 58) 60),Z4002⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4128,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1394,Z2253,Z3452⟩,⟨Z594,Z1536,Z2435,Z3746⟩,⟨Z775,Z1749,Z2770,Z3945⟩,⟨(R Z1126 u85 85),Z2048,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨Z155,(R Z4060 u115 115),Z155,Z155⟩,Z1197,(R Z2138 u58 58),(R u64 Z3273 64)⟩,⟨⟨Z451,Z4151,Z451,Z451⟩,Z1434,Z2330,Z3569⟩,⟨Z673,Z1581,(R (R Z2563 u49 49) u58 58),Z3823⟩,⟨Z876,Z1850,Z2886,Z3969⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,Z1225,Z2203,Z3327⟩,⟨Z493,Z1502,Z2369,Z3642⟩,⟨Z702,(R u64 Z1610 64),Z2654,Z3866⟩,⟨Z992,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2925 57),Z3988⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1326,Z2234,Z3384⟩,⟨Z572,Z1518,Z2406,Z3707⟩,⟨(R u71 Z748 71),(R Z1657 u128 128),(R (R (R Z2695 u114 114) u115 115) u124 124),Z3921⟩,⟨Z1088,(R u101 Z1941 101),(R u57 Z3123 57),Z4007⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4132,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1408,Z2260,Z3500⟩,⟨Z598,Z1540,Z2462,Z3775⟩,⟨Z790,Z1773,Z2793,Z3950⟩,⟨(R u7 Z1135 7),Z2053,(R u64 Z3213 64),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4032,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1151,Z2059,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4138,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u60 Z1413 60),(R Z2273 u124 124),Z3512⟩,⟨Z611,Z1545,Z2470,Z3783⟩,⟨Z798,Z1818,(R (R Z2804 u114 114) u117 117),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,Z1210,Z2161,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z457,(R Z4157 u114 114),Z457,Z457⟩,Z1468,Z2348,Z3601⟩,⟨Z680,(R u91 Z1586 91),(R Z2615 u49 49),Z3833⟩,⟨Z883,Z1867,Z2897,(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4099,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1231,(R (R Z2220 u105 105) u123 123),Z3337⟩,⟨(R u91 Z529 91),Z1507,Z2374,Z3653⟩,⟨(R u7 Z722 7),Z1633,Z2659,Z3877⟩,⟨(R (R Z1018 u82 82) u83 83),(R u37 Z1912 37),(R u60 (R u57 Z3002 57) 60),(R Z3993 u114 114)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1339 u82 82) u89 89) u122 122),(R u60 Z2239 60),Z3425⟩,⟨Z579,Z1528,Z2415,Z3715⟩,⟨Z759,Z1712,Z2754,Z3935⟩,⟨Z1098,(R u37 (R u7 Z1974 7) 37),(R u64 Z3173 64),(R Z4012 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4053,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1177 u83 83) u85 85),(R u57 Z2074 57),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z440,(R Z4142 u115 115),Z440,Z440⟩,(R u91 Z1422 91),(R u37 Z2278 37),Z3536⟩,⟨(R (R Z646 u69 69) u73 73),Z1549,Z2479,Z3789⟩,⟨Z802,Z1833,Z2841,Z3960⟩⟩,⟨⟨⟨Z184,Z4071,Z184,Z184⟩,Z1217,(R (R Z2167 u105 105) u122 122),Z3317⟩,⟨⟨Z478,Z4163,Z478,Z478⟩,(R (R (R Z1495 u85 85) u89 89) u125 125),Z2359,Z3616⟩,⟨Z689,(R u91 Z1591 91),Z2647,Z3858⟩,⟨Z970,(R u37 Z1873 37),(R Z2907 u128 128),Z3979⟩⟩,⟨⟨⟨Z293,Z4105,Z293,Z293⟩,Z1288,Z2225,Z3352⟩,⟨Z551,Z1511,Z2378,Z3663⟩,⟨(R u71 Z733 71),Z1644,Z2663,Z3883⟩,⟨(R Z1022 u82 82),(R u101 Z1934 101),(R u64 (R u60 Z3058 60) 64),Z3998⟩⟩,⟨⟨⟨Z334,(R Z4123 u115 115),Z334,Z334⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R u60 Z2243 60),Z3434⟩,⟨Z591,Z1533,Z2427,Z3722⟩,⟨Z770,Z1732,Z2765,Z3941⟩,⟨(R (R Z1123 u82 82) u85 85),(R u101 (R u71 Z2000 71) 101),Z3204,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4057,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1193,Z2119,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z446,(R Z4147 u114 114),Z446,Z446⟩,(R u91 Z1428 91),(R u101 Z2317 101),Z3564⟩,⟨Z665,Z1555,(R Z2486 u128 128),Z3818⟩,⟨Z807,Z1843,Z2862,Z3965⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4075,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1222,Z2193,Z3322⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R Z1499 u85 85) u89 89) u125 125),Z2366,Z3633⟩,⟨Z698,(R u91 Z1598 91),Z2651,Z3862⟩,⟨Z982,(R u101 Z1889 101),(R u57 Z2921 57),Z3984⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4109 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1312 u58 58),(R u60 Z2229 60),Z3372⟩,⟨Z569,Z1515,Z2382,Z3670⟩,⟨(R u71 Z742 71),(R Z1654 u128 128),(R u60 Z2667 60),Z3903⟩,⟨Z1076,(R u101 Z1938 101),(R u57 Z3106 57),Z4003⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1405,Z2254,Z3456⟩,⟨Z595,Z1537,(R u64 Z2445 64),Z3753⟩,⟨Z777,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2771,Z3946⟩,⟨(R (R Z1127 u82 82) u85 85),Z2049,(R (R Z3208 u125 125) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨Z156,Z4061,Z156,Z156⟩,Z1199,(R Z2140 u58 58),(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z452,Z4152,Z452,Z452⟩,Z1437,Z2335,Z3570⟩,⟨Z675,Z1582,(R Z2564 u49 49),Z3824⟩,⟨Z877,Z1854,Z2888,Z3970⟩⟩,⟨⟨⟨Z261,Z4087,Z261,Z261⟩,Z1226,Z2205,Z3328⟩,⟨Z497,Z1503,Z2370,Z3644⟩,⟨Z704,(R u64 Z1616 64),(R u60 Z2655 60),Z3868⟩,⟨Z994,Z1905,(R u57 Z2928 57),Z3989⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4114,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1335 u82 82) u89 89),(R u60 Z2235 60),Z3385⟩,⟨Z573,Z1519,Z2409,Z3708⟩,⟨(R u71 Z749 71),(R Z1658 u128 128),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3923⟩,⟨Z1089,Z1957,(R u57 Z3124 57),Z4008⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4133,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u60 Z1409 60),Z2262,Z3501⟩,⟨Z599,Z1541,Z2463,Z3776⟩,⟨Z791,Z1787,Z2794,Z3951⟩,⟨(R u7 Z1139 7),Z2054,(R u64 Z3219 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4033,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),Z2060,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4139,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u60 Z1414 60),(R Z2274 u124 124),Z3515⟩,⟨Z628,Z1546,Z2472,Z3784⟩,⟨Z799,Z1820,Z2806,Z3956⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,Z1212,(R (R Z2164 u105 105) u122 122),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z458,(R Z4158 u115 115),Z458,Z458⟩,Z1469,Z2353,Z3613⟩,⟨Z681,Z1588,(R Z2616 u49 49),Z3835⟩,⟨Z884,Z1868,Z2898,(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z287,Z4101,Z287,Z287⟩,(R u57 Z1242 57),(R (R Z2222 u105 105) u123 123),Z3338⟩,⟨(R u91 Z538 91),Z1508,Z2375,Z3656⟩,⟨(R u7 Z723 7),Z1634,Z2660,Z3880⟩,⟨(R (R Z1019 u82 82) u83 83),(R u37 Z1913 37),(R u57 Z3011 57),(R Z3994 u115 115)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u60 Z2240 60),Z3427⟩,⟨Z583,Z1529,Z2418,Z3716⟩,⟨Z761,Z1726,Z2758,Z3937⟩,⟨Z1101,(R u101 (R u71 Z1988 71) 101),(R u64 Z3174 64),Z4013⟩⟩⟩,⟨⟨⟨⟨Z61,Z4054,Z61,Z61⟩,Z1182,(R u57 Z2076 57),(R u64 Z3266 64)⟩,⟨⟨Z441,Z4143,Z441,Z441⟩,(R u91 Z1423 91),Z2299,Z3547⟩,⟨(R (R Z647 u69 69) u73 73),Z1550,(R Z2482 u128 128),Z3791⟩,⟨Z803,Z1834,(R (R Z2855 u115 115) u117 117),Z3961⟩⟩,⟨⟨⟨Z185,Z4072,Z185,Z185⟩,Z1219,(R (R Z2168 u105 105) u122 122),Z3318⟩,⟨⟨Z479,Z4164,Z479,Z479⟩,(R (R Z1496 u89 89) u125 125),Z2361,Z3619⟩,⟨Z690,(R u91 Z1592 91),Z2648,Z3859⟩,⟨Z972,(R u37 Z1879 37),(R Z2909 u128 128),Z3980⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4106,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1291,(R u60 Z2226 60),Z3353⟩,⟨Z554,Z1512,Z2379,Z3665⟩,⟨(R u71 Z736 71),Z1646,(R u60 Z2664 60),Z3895⟩,⟨Z1025,(R u101 Z1935 101),(R u64 (R u60 Z3069 60) 64),Z3999⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4124,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2250,Z3437⟩,⟨Z592,Z1534,Z2430,Z3733⟩,⟨Z771,Z1734,Z2766,Z3942⟩,⟨(R (R Z1124 u82 82) u85 85),Z2011,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,Z2126,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z447,(R Z4148 u115 115),Z447,Z447⟩,Z1431,(R (R Z2325 u105 105) u125 125),Z3566⟩,⟨Z670,Z1556,(R Z2487 u128 128),Z3820⟩,⟨Z810,Z1844,(R u64 Z2867 64),Z3966⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4077,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1223,Z2194,Z3324⟩,⟨(R (R Z488 u66 66) u73 73),Z1500,Z2367,Z3635⟩,⟨Z700,Z1603,(R u60 Z2652 60),Z3863⟩,⟨Z987,(R u101 Z1891 101),(R u57 Z2922 57),Z3985⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4110,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1313 u58 58),(R u60 Z2231 60),Z3375⟩,⟨Z570,Z1516,Z2383,Z3691⟩,⟨(R u71 Z745 71),(R Z1655 u128 128),Z2692,Z3907⟩,⟨Z1083,(R u101 Z1939 101),(R u57 Z3112 57),Z4005⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4130,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1406,Z2256,Z3458⟩,⟨Z596,Z1538,(R u64 Z2447 64),Z3756⟩,⟨Z787,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2772,Z3948⟩,⟨(R Z1128 u82 82),Z2051,(R (R Z3209 u122 122) u125 125),Z4024⟩⟩⟩,⟨⟨⟨⟨Z157,Z4063,Z157,Z157⟩,Z1200,(R Z2141 u58 58),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z453,(R (R Z4153 u114 114) u115 115),Z453,Z453⟩,Z1447,Z2336,Z3586⟩,⟨Z676,Z1583,(R (R Z2565 u49 49) u58 58),Z3825⟩,⟨Z879,Z1857,Z2889,Z3971⟩⟩,⟨⟨⟨Z264,Z4089,Z264,Z264⟩,Z1227,(R (R Z2217 u105 105) u123 123),Z3331⟩,⟨Z500,Z1504,Z2371,Z3645⟩,⟨(R u7 Z713 7),(R u64 Z1619 64),(R u60 Z2656 60),Z3874⟩,⟨Z996,(R u37 Z1908 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3990⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4115,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1336 u82 82) u89 89) u122 122),Z2236,Z3386⟩,⟨Z574,Z1520,Z2411,Z3710⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3925⟩,⟨Z1094,(R u37 (R u7 Z1962 7) 37),Z3158,Z4009⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4134 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u60 Z1410 60),Z2264,Z3505⟩,⟨Z602,Z1542,Z2465,Z3778⟩,⟨Z794,Z1788,Z2795,Z3952⟩,⟨(R u7 Z1146 7),Z2055,Z3237,(R Z4028 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R u57 Z2067 57),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R Z1415 u27 27),(R Z2275 u124 124),Z3531⟩,⟨Z635,Z1547,Z2474,Z3786⟩,⟨Z800,Z1822,Z2830,Z3958⟩⟩,⟨⟨⟨Z163,Z4069,Z163,Z163⟩,Z1213,(R Z2165 u105 105),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z459,(R Z4160 u115 115),Z459,Z459⟩,Z1470,Z2356,Z3614⟩,⟨Z682,Z1589,(R Z2618 u49 49),Z3841⟩,⟨Z924,Z1869,Z2901,Z3976⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,(R u57 Z1245 57),Z2223,Z3339⟩,⟨(R (R Z541 u67 67) u73 73),Z1509,Z2376,Z3658⟩,⟨(R u7 Z725 7),Z1635,(R u60 Z2661 60),Z3881⟩,⟨(R (R Z1020 u82 82) u83 83),(R u101 Z1932 101),(R u57 Z3013 57),Z3995⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4120 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2241,Z3432⟩,⟨Z584,Z1530,Z2420,Z3718⟩,⟨Z764,Z1728,Z2760,Z3939⟩,⟨Z1102,(R u101 (R u71 Z1997 71) 101),Z3178,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1183,(R u57 Z2080 57),(R u64 Z3267 64)⟩,⟨⟨Z443,Z4145,Z443,Z443⟩,(R u91 Z1425 91),(R u101 Z2304 101),Z3551⟩,⟨(R (R Z651 u69 69) u73 73),Z1551,(R Z2484 u128 128),Z3792⟩,⟨Z804,Z1839,(R (R Z2858 u115 115) u117 117),Z3962⟩⟩,⟨⟨⟨Z186,(R Z4073 u114 114),Z186,Z186⟩,Z1220,Z2170,Z3319⟩,⟨⟨Z482,Z4167,Z482,Z482⟩,(R (R Z1497 u85 85) u125 125),Z2362,Z3620⟩,⟨Z696,Z1594,(R u60 Z2649 60),Z3860⟩,⟨Z973,(R u37 Z1880 37),(R Z2910 u128 128),Z3981⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4107,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1310 u58 58),Z2227,Z3357⟩,⟨Z567,Z1513,Z2380,Z3666⟩,⟨(R u71 Z739 71),Z1649,(R u60 Z2665 60),Z3899⟩,⟨Z1032,(R u101 Z1936 101),(R u64 (R u60 Z3071 60) 64),Z4001⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4125,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2251,Z3439⟩,⟨Z593,Z1535,Z2434,Z3737⟩,⟨Z772,Z1735,Z2768,Z3944⟩,⟨(R (R Z1125 u82 82) u85 85),Z2035,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4059 u114 114),Z141,Z141⟩,Z1195,Z2132,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z450,Z4149,Z450,Z450⟩,Z1432,Z2329,Z3568⟩,⟨Z671,(R u91 Z1580 91),(R (R Z2562 u49 49) u58 58),Z3821⟩,⟨Z875,Z1845,Z2882,Z3968⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4078,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1224,Z2195,Z3325⟩,⟨(R (R Z491 u66 66) u73 73),Z1501,Z2368,Z3641⟩,⟨Z701,Z1606,Z2653,Z3864⟩,⟨Z989,(R u101 Z1895 101),(R u57 Z2924 57),Z3987⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4112,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1314 u58 58),(R u60 Z2233 60),Z3382⟩,⟨Z571,Z1517,Z2395,Z3696⟩,⟨(R u71 Z746 71),(R Z1656 u128 128),(R (R (R Z2694 u114 114) u115 115) u124 124),Z3909⟩,⟨Z1086,(R u101 Z1940 101),(R u57 Z3118 57),Z4006⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u60 Z1407 60),Z2258,Z3463⟩,⟨Z597,Z1539,(R u64 Z2454 64),Z3763⟩,⟨Z788,Z1765,Z2776,Z3949⟩,⟨(R u7 Z1132 7),Z2052,Z3211,Z4025⟩⟩⟩,⟨⟨⟨⟨Z158,Z4064,Z158,Z158⟩,Z1206,(R Z2143 u58 58),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z454,(R Z4154 u114 114),Z454,Z454⟩,Z1459,Z2342,Z3589⟩,⟨Z677,(R u91 Z1584 91),(R (R Z2566 u49 49) u58 58),Z3829⟩,⟨Z880,Z1865,Z2892,Z3972⟩⟩,⟨⟨⟨Z267,(R Z4091 u114 114),Z267,Z267⟩,Z1228,(R Z2218 u105 105),Z3333⟩,⟨(R Z519 u27 27),Z1505,Z2372,Z3651⟩,⟨(R u7 Z716 7),(R u64 Z1624 64),Z2657,Z3875⟩,⟨Z1016,(R u37 Z1910 37),(R u60 (R u57 Z3000 57) 60),Z3991⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1337 u89 89) u122 122),(R u60 Z2237 60),Z3388⟩,⟨Z576,Z1524,Z2412,Z3712⟩,⟨Z754,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),(R Z3927 u114 114)⟩,⟨Z1095,(R u37 (R u7 Z1971 7) 37),(R u64 Z3161 64),Z4010⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4135 u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1411,Z2267,Z3506⟩,⟨Z605,Z1543,Z2466,Z3780⟩,⟨Z796,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2799,Z3953⟩,⟨(R u7 Z1148 7),Z2056,Z3257,(R Z4029 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
