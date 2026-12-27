import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 10200743943) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 26941055115281) (lf 6376054807) (lf 1007735)) (node (node (lf 1728661) (lf 16107044904) (lf 1728661) (lf 1728661)) (lf 68723839311931) (lf 69825498701915) (lf 141304224768237)) (node (node (lf 4228112411) (lf 16644636744) (lf 4228112411) (lf 4228112411)) (lf 11806208975238779502624) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 26940786663461) (lf 7315529805) (lf 132507057873069) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 17046683655) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 864788446912544912) (lf 1549291054145634376) (lf 8389566565)) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (lf 139100906021037) (lf 9371950412022486253726) (lf 14093884496544902529118)) (node (node (lf 35736342749209) (lf 2031823) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 62129454243881) (lf 3260687)) (node (lf 10994736874783114616866) (lf 663631) (lf 9298240007368015970476) (lf 3227993))) (node (node (node (lf 253969) (lf 16644243480) (lf 253969) (lf 253969)) (lf 12752191654) (lf 53332555817045) (lf 141303956185273)) (node (node (lf 828750302635278472) (lf 12885450816) (lf 828750302635278472) (lf 828750302635278472)) (lf 69823350956063) (lf 1153045214430625952) (lf 141304359002361)) (node (node (lf 88521223381137) (lf 131955757547606) (lf 88521223381137) (lf 88521223381137)) (lf 98530627489893313900199942) (lf 1080992019110461640) (lf 3227943)) (node (lf 130304007577771) (lf 101553901283135817486237712) (lf 140203907735727) (lf 3457383))) (node (node (node (lf 5435957261) (lf 131951865233436) (lf 5435957261) (lf 5435957261)) (lf 16711622809) (lf 121510733455517) (lf 17114833147)) (node (node (lf 85837127663781805736280084) (lf 14362001475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325087) (lf 107598678076773038304034852) (lf 141303956250849)) (node (node (lf 1351717) (lf 16644882534) (lf 1351717) (lf 1351717)) (lf 1044945627757707400) (lf 68727060930667) (lf 3359035)) (node (lf 11879702695) (lf 1745107) (lf 132507192107241) (lf 3449251)))) (node (node (node (node (lf 1409392645) (lf 12482723847) (lf 1409392645) (lf 1409392645)) (lf 62125695672337) (lf 122060220711062) (lf 1007699)) (node (node (lf 1220629) (lf 102266124582956) (lf 1220629) (lf 1220629)) (lf 35738221912093) (lf 69825364451415) (lf 141304224653501)) (node (node (lf 10805829783) (lf 14228774996) (lf 10805829783) (lf 10805829783)) (lf 141300197744829) (lf 131407277777063) (lf 3547567)) (node (lf 57727649128487) (lf 5167947789) (lf 139104396091621) (lf 3244363))) (node (node (node (lf 13422952585) (lf 102264782405656) (lf 13422952585) (lf 13422952585)) (lf 12685090965) (lf 104576584825608357357961242) (lf 16712114405)) (node (node (lf 10671562903) (lf 109963645616186) (lf 10671562903) (lf 10671562903)) (lf 16980123837) (lf 6510321745) (lf 14093884494345342271550)) (node (node (lf 35736342732817) (lf 17047347326) (lf 35736342732817) (lf 35736342732817)) (lf 55531042021381) (lf 57731139051561) (lf 3277079)) (node (lf 102266259734699) (lf 1712335) (lf 69826572574827) (lf 3318163))) (node (node (node (lf 647215) (lf 94568469331996) (lf 647215) (lf 647215)) (lf 12752044182) (lf 68725718605853) (lf 136905574121656)) (node (node (lf 50031738724379) (lf 116561118134336) (lf 50031738724379) (lf 50031738724379)) (lf 11732696719620923834398) (lf 6778806307) (lf 141304358969585)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 126458200178887) (lf 109412288176133265261609002) (lf 3424553)) (node (lf 130303739076749) (lf 132506252353741) (lf 8855513644349823500462) (lf 3211631))) (node (node (node (lf 9731940489) (lf 11543085096) (lf 9731940489) (lf 9731940489)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 17114816747)) (node (node (lf 121508719730843) (lf 16107044931) (lf 121508719730843) (lf 121508719730843)) (lf 17114325151) (lf 125909316706469) (lf 9482770506747171700960)) (node (node (lf 24741763391493) (lf 138554572243056) (lf 24741763391493) (lf 24741763391493)) (lf 745551) (lf 68726792478765) (lf 3350935)) (node (lf 12819226795) (lf 1744981) (lf 132507057856689) (lf 3391869)))) (node (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 62126769446929) (lf 5839167513) (lf 2056437)) (node (node (lf 1253525) (lf 13892943916) (lf 1253525) (lf 1253525)) (lf 11658630518499585654812) (lf 140202833862875) (lf 9445872513900345131196)) (node (node (lf 14966579355) (lf 15034081376) (lf 14966579355) (lf 14966579355)) (lf 9445602264933595545776) (lf 1044962122311188646) (lf 3326217)) (node (lf 89464347826474012186542088) (lf 15906513101) (lf 139104396091565) (lf 3178833))) (node (node (node (lf 42334217805837) (lf 10201194520) (lf 42334217805837) (lf 42334217805837)) (lf 103366442385556) (lf 14832853147) (lf 16980549845)) (node (node (lf 1761431) (lf 117660227125306) (lf 1761431) (lf 1761431)) (lf 16980091037) (lf 123710025212065) (lf 141304358756543)) (node (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (lf 125907840344261) (lf 128108608659657) (lf 3375389)) (node (lf 26941055131685) (lf 1712209) (lf 69826438324327) (lf 3375461))) (node (node (node (lf 1695889) (lf 109961632350236) (lf 1695889) (lf 1695889)) (lf 1581241) (lf 68725987057693) (lf 8523849851)) (node (node (lf 14698127515) (lf 126456722931776) (lf 14698127515) (lf 14698127515)) (lf 106115691405471) (lf 15772475619) (lf 141304358904001)) (node (node (lf 123708011454609) (lf 138553498501216) (lf 123708011454609) (lf 123708011454609)) (lf 44535120437257) (lf 15906726059) (lf 3244331)) (node (lf 8707709976289488437388) (lf 132505178546321) (lf 62129856946281) (lf 3375473))) (node (node (node (lf 11879456905) (lf 13422362664) (lf 11879456905) (lf 11879456905)) (lf 855787295844155546) (lf 139103053717709) (lf 16846119099)) (node (node (lf 8117414157133615939724) (lf 13422420040) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356260897) (lf 130307497435301) (lf 9482761497348356702400)) (node (node (lf 15302230181) (lf 139654889193596) (lf 15302230181) (lf 15302230181)) (lf 1794253) (lf 68727060930637) (lf 3473729)) (node (lf 16040583343) (lf 1098999269653364932) (lf 8892402629997261095088) (lf 3506557)))) (node (node (node (node (lf 1122313) (lf 15435874311) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 6510256201) (lf 2056403)) (node (node (lf 10537345173) (lf 125355869110316) (lf 10537345173) (lf 10537345173)) (lf 12685107373) (lf 140202833862815) (lf 9445872510601273245884)) (node (node (lf 8191210140627843104918) (lf 15436734566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602263833815416992) (lf 62129454243941) (lf 3326221)) (node (lf 32438747504683) (lf 15906611405) (lf 130307497500845) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (lf 134153036398740) (lf 14698569883) (lf 2007253)) (node (node (lf 84626873552489231146975240) (lf 131953878499386) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35738356244527) (lf 1013431976714698912) (lf 1153061709118554302)) (node (node (lf 123705863954589) (lf 139652204838996) (lf 123705863954589) (lf 123705863954589)) (lf 125358017413317) (lf 136905372803301) (lf 3178785)) (node (lf 90673421238059478307651596) (lf 62128917192777) (lf 140203907735787) (lf 3506533))) (node (node (node (lf 113261375897744) (lf 117658213859356) (lf 113261375897744) (lf 113261375897744)) (lf 16711688377) (lf 123709890978005) (lf 8523833451)) (node (node (lf 14698373275) (lf 139650862661696) (lf 14698373275) (lf 14698373275)) (lf 17114341567) (lf 107598678076773038304280612) (lf 141304224751809)) (node (node (lf 8265006124671490523280) (lf 16644866148) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 128106595131529) (lf 15772442795) (lf 3457325)) (node (lf 4228243495) (lf 5839167571) (lf 13577312605488510992432) (lf 3482023))) (node (node (node (lf 14027202705) (lf 14362001448) (lf 14027202705) (lf 14027202705)) (lf 1126004372998013082) (lf 8265136760400524181660) (lf 14020088513050675216444)) (node (node (lf 2214846491) (lf 123158724870216) (lf 2214846491) (lf 2214846491)) (lf 35738222010417) (lf 9003074083391570215076) (lf 3227907)) (node (lf 10846892702916925472774) (lf 1925339) (lf 59930162339885) (lf 3178821)) (node (lf 35737416622121) (lf 9003002017000365523092) (lf 974965) (lf 3408255))))) (node (node (node (node (node (lf 872488965) (lf 10469212167) (lf 872488965) (lf 872488965)) (lf 62125695672361) (lf 122060220809414) (lf 974947)) (node (node (lf 1269911) (lf 2031656) (lf 1269911) (lf 1269911)) (lf 33539064438813) (lf 53332690034719) (lf 141304224768221)) (node (node (lf 6375596059) (lf 138551887888456) (lf 6375596059) (lf 6375596059)) (lf 11806208975238511067168) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 31338833174565) (lf 5436448781) (lf 139104127639781) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 85772107743256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1080969475564880016) (lf 1549291054145536024) (lf 8389566549)) (node (node (lf 1252047977422446598) (lf 139649520484396) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 139100906021021) (lf 1843297) (lf 14093884496544902529086)) (node (node (lf 53330676293663) (lf 16912449615) (lf 53330676293663) (lf 53330676293663)) (lf 55530505183301) (lf 57731273269289) (lf 3293455)) (node (lf 10994736881380318601250) (lf 647239) (lf 9298226494919463764140) (lf 3359067))) (node (node (node (lf 385041) (lf 138548666662936) (lf 385041) (lf 385041)) (lf 12752191638) (lf 68725987057755) (lf 140754200461544)) (node (node (lf 828750302635262088) (lf 109964048269376) (lf 828750302635262088) (lf 828750302635262088)) (lf 69823216705583) (lf 1859683) (lf 141304359002353)) (node (node (lf 106113677893785) (lf 16644751446) (lf 106113677893785) (lf 106113677893785)) (lf 127008023060679) (lf 1117020816129425608) (lf 3309863)) (node (lf 130303739125925) (lf 101553901350691461298454544) (lf 140203773485287) (lf 3539303))) (node (node (node (lf 2214731785) (lf 16644276252) (lf 2214731785) (lf 2214731785)) (lf 136902151184537) (lf 139103053766813) (lf 16980599019)) (node (node (lf 85837127663781805736280076) (lf 15033172035) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 17114325179) (lf 130307766132963) (lf 141303956250817)) (node (node (lf 24741763391523) (lf 138553901154406) (lf 24741763391523) (lf 24741763391523)) (lf 1044949476249747592) (lf 62129722712109) (lf 3326269)) (node (lf 12819243183) (lf 14698602707) (lf 141303419363565) (lf 3187075)))) (node (node (node (node (lf 2483134469) (lf 12885426183) (lf 2483134469) (lf 2483134469)) (lf 35737416572945) (lf 999917328870719638) (lf 1007667)) (node (node (lf 15944596496389) (lf 105564659515436) (lf 15944596496389) (lf 15944596496389)) (lf 68723839311917) (lf 69825364418591) (lf 141304224522429)) (node (node (lf 12819112095) (lf 14362001487) (lf 12819112095) (lf 12819112095)) (lf 141300197744801) (lf 128108608413863) (lf 3383707)) (node (lf 26940786647049) (lf 100344827939109294114897932) (lf 132507057823949) (lf 3260747))) (node (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (lf 12416491669) (lf 14967087323) (lf 16712114389)) (node (node (lf 118208171548823) (lf 12482895930) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472877) (lf 6510223393) (lf 115457101795695841518534718)) (node (node (lf 53330676293661) (lf 117661971955796) (lf 53330676293661) (lf 53330676293661)) (lf 97926090784102505085681668) (lf 62129453998121) (lf 3408153)) (node (lf 128654538801323) (lf 1695943) (lf 69826572574823) (lf 3342687))) (node (node (node (lf 9961593105864873607174) (lf 102265050841116) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1515577) (lf 68725987057749) (lf 140754200363192)) (node (node (lf 10671595675) (lf 117660629778496) (lf 10671595675) (lf 10671595675)) (lf 11732696719070832476190) (lf 7181492323) (lf 141304358969569)) (node (node (lf 106113677861009) (lf 126458870415456) (lf 106113677861009) (lf 106113677861009)) (lf 1646665) (lf 16040960235) (lf 3457321)) (node (lf 8707709976289488486564) (lf 132505178579089) (lf 9372026984762365821102) (lf 3244399))) (node (node (node (lf 10805715085) (lf 12482723880) (lf 10805715085) (lf 10805715085)) (lf 94905178124558541550600218) (lf 139103322218701) (lf 17114816731)) (node (node (lf 6936696433977169445004) (lf 2031683) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9371810785588751483038) (lf 130307766132933) (lf 9482770506747171569856)) (node (node (lf 55528357437477) (lf 139654083887216) (lf 55528357437477) (lf 55528357437477)) (lf 876623) (lf 68727060930661) (lf 3375425)) (node (lf 16040452267) (lf 6241820741) (lf 132507057660081) (lf 3416479)))) (node (node (node (node (lf 188423) (lf 14362001415) (lf 188423) (lf 188423)) (lf 106114751783085) (lf 6510272585) (lf 2007267)) (node (node (lf 1286293) (lf 116559775957036) (lf 1286293) (lf 1286293)) (lf 12953559227) (lf 123710025195679) (lf 9445872513900345000124)) (node (node (lf 12819095703) (lf 15301640271) (lf 12819095703) (lf 12819095703)) (lf 9445602264933595545760) (lf 1071984270166769830) (lf 3178765)) (node (lf 89464347826477860678582280) (lf 14832738501) (lf 132507057627309) (lf 3211601))) (node (node (node (lf 9887797112474236461060) (lf 13892780056) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 134153036562596) (lf 14967070931) (lf 2072821)) (node (node (lf 14429708439) (lf 123157785346106) (lf 14429708439) (lf 14429708439)) (lf 139100905906333) (lf 141302345474257) (lf 140204578824415)) (node (node (lf 53330676293649) (lf 131955623329876) (lf 53330676293649) (lf 53330676293649)) (lf 125908377215173) (lf 136905372803303) (lf 3391773)) (node (lf 59926672416781) (lf 62127843418185) (lf 69826438291503) (lf 3391845))) (node (node (node (lf 1433759) (lf 10469629980) (lf 1433759) (lf 1433759)) (lf 1515673) (lf 68725718556749) (lf 8389615723)) (node (node (lf 120409073885339) (lf 131954281152576) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117051) (lf 128658297356515) (lf 141304358772929)) (node (node (lf 7084274890716363292816) (lf 139653010145376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 5436416009) (lf 16040943843) (lf 3326251)) (node (lf 4228259887) (lf 132506252353681) (lf 62129856716849) (lf 3408241))) (node (node (node (lf 14026940553) (lf 647208) (lf 14026940553) (lf 14026940553)) (lf 1126004373065261226) (lf 121510330736797) (lf 2072701)) (node (node (lf 8117414155484147122316) (lf 13893173320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356228145) (lf 9003074085041039229124) (lf 3162371)) (node (lf 1368103) (lf 1925325) (lf 68727060930605) (lf 3506497)) (node (lf 1450033) (lf 990909030104334484) (lf 9445818464107209818288) (lf 3539325)))) (node (node (node (node (lf 22541666164741) (lf 16107044871) (lf 22541666164741) (lf 22541666164741)) (lf 132504104607917) (lf 6510256153) (lf 1859795)) (node (node (lf 117108525703317) (lf 126455380754476) (lf 117108525703317) (lf 117108525703317)) (lf 12685107357) (lf 140202699612375) (lf 2089087)) (node (node (lf 1318945) (lf 16107044943) (lf 1318945) (lf 1318945)) (lf 565315) (lf 57731273498697) (lf 3162383)) (node (lf 32438613270563) (lf 14832738445) (lf 139104127393965) (lf 3424597))) (node (node (node (lf 112711552966797) (lf 125354526933016) (lf 112711552966797) (lf 112711552966797)) (lf 12819308711) (lf 16846119067) (lf 8523800679)) (node (node (lf 6789122479188201341064) (lf 16644522042) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738356244511) (lf 1153045214564941984) (lf 1153061709118423230)) (node (node (lf 106113677910169) (lf 123159664394326) (lf 106113677910169) (lf 106113677910169)) (lf 125358554316997) (lf 132506789388489) (lf 3277089)) (node (lf 90673421238057828838834188) (lf 62127843385361) (lf 132507192090799) (lf 3539301))) (node (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (lf 16711622809) (lf 139103322218715) (lf 8523833435)) (node (node (lf 981886983952629915) (lf 13422362691) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200686117039) (lf 107598382910851810972958756) (lf 141304224686305)) (node (node (lf 2617548835) (lf 138553766936676) (lf 2617548835) (lf 2617548835)) (lf 1044949476249747652) (lf 9224444023324234498218) (lf 3522861)) (node (lf 7449468967) (lf 6107603027) (lf 13577312605488510795824) (lf 3506545))) (node (node (node (lf 7674638256168252833928) (lf 15033172008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548349) (lf 9298167940976811278492) (lf 14020088513050138345532)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (lf 96716463925156082222497824) (lf 1892455) (lf 3252619)) (node (lf 10847144907794593103878) (lf 128657491869900) (lf 68726792233005) (lf 3227973)) (node (lf 62125695688745) (lf 1098999269653250196) (lf 1007733) (lf 3441023))))) (node (node (node (node (node (lf 2483101701) (lf 327687) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 122060220809366) (lf 974899)) (node (node (lf 1728667) (lf 16912449576) (lf 1728667) (lf 1728667)) (lf 68723570860077) (lf 69825498701911) (lf 141304224768189)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (lf 11806208974138999439392) (lf 128108608643271) (lf 3482023)) (node (lf 31339370061863) (lf 6241755205) (lf 130307900350637) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 10200875032) (lf 110511187435657) (lf 110511187435657)) (lf 3959840803) (lf 1794139) (lf 7852564565)) (node (node (lf 1253527) (lf 105565599039546) (lf 1253527) (lf 1253527)) (lf 12953559213) (lf 6510338141) (lf 14093884496544902398014)) (node (node (lf 35736342732825) (lf 16913129596) (lf 35736342732825) (lf 35736342732825)) (lf 55531042054213) (lf 62129454227529) (lf 3326223)) (node (lf 102816082665643) (lf 778319) (lf 1957999) (lf 3211615))) (node (node (node (lf 647185) (lf 139648178307096) (lf 647185) (lf 647185)) (lf 12349390998) (lf 68725718605909) (lf 1153058410180968632)) (node (node (lf 1269787) (lf 12885549120) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 6913040483) (lf 141304359002337)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 117661570236615) (lf 1925227) (lf 3326247)) (node (lf 130304812884139) (lf 123709085556937) (lf 140203773485231) (lf 3359083))) (node (node (node (lf 5436088337) (lf 138548935098396) (lf 5436088337) (lf 5436088337)) (lf 1531963) (lf 123709890928845) (lf 16980599003)) (node (node (lf 85837127663781805736230924) (lf 15301640259) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551866543) (lf 128108474425541) (lf 141303956119745)) (node (node (lf 55528088969251) (lf 139653412798566) (lf 55528088969251) (lf 55528088969251)) (lf 1044949476249731208) (lf 68726792478821) (lf 3277119)) (node (lf 16040468655) (lf 1761491) (lf 132507192107185) (lf 3219847)))) (node (node (node (node (lf 4630618117) (lf 13422362631) (lf 4630618117) (lf 4630618117)) (lf 62126769446953) (lf 6510272597) (lf 811091)) (node (node (lf 46731190542357) (lf 109962706092076) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311901) (lf 105784551419033653416149022) (lf 139104127525053)) (node (node (lf 14966595743) (lf 14362992726) (lf 14966595743) (lf 14966595743)) (lf 141300197695649) (lf 1071984270166999238) (lf 3178761)) (node (lf 89464347826477860678582308) (lf 14027432133) (lf 132507057823917) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 10201096216) (lf 24740957921293) (lf 24740957921293)) (lf 16443187365) (lf 14832853203) (lf 2040053)) (node (node (lf 14429659287) (lf 13893058618) (lf 14429659287) (lf 14429659287)) (lf 12684992669) (lf 12986944728738600452128) (lf 141304358985951)) (node (node (lf 35736342700049) (lf 123159530176596) (lf 35736342700049) (lf 35736342700049)) (lf 97926681079912863791333380) (lf 132506789404901) (lf 3424537)) (node (lf 128655344124075) (lf 1827023) (lf 62129856897071) (lf 3490145))) (node (node (node (lf 1302673) (lf 105563585773596) (lf 1302673) (lf 1302673)) (lf 35737953443865) (lf 53332555767837) (lf 1153058410180968632)) (node (node (lf 102815008792731) (lf 123158187999296) (lf 102815008792731) (lf 102815008792731)) (lf 12953575611) (lf 15504023779) (lf 141304358969537)) (node (node (lf 123705863905425) (lf 131956428636256) (lf 123705863905425) (lf 123705863905425)) (lf 5436416071) (lf 15906726115) (lf 3522857)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 9372022478413690945710) (lf 3285391))) (node (node (node (lf 11879456909) (lf 12885426216) (lf 11879456909) (lf 11879456909)) (lf 94905178115550791936065562) (lf 123709890863261) (lf 17114816699)) (node (node (lf 8117288054694580748428) (lf 16912449603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 130307766132901) (lf 9482770506746634698944)) (node (node (lf 55528088969221) (lf 16913465468) (lf 55528088969221) (lf 55528088969221)) (lf 12175328519692063703106) (lf 62129722662989) (lf 3408193)) (node (lf 12819226791) (lf 102762974726246480931749908) (lf 9445818464107210014928) (lf 3441021)))) (node (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 132503030849709) (lf 6510272537) (lf 2007251)) (node (node (lf 14295474325) (lf 117659287601196) (lf 14295474325) (lf 14295474325)) (lf 106115557187757) (lf 140202833862871) (lf 9445872513899808129212)) (node (node (lf 14966579351) (lf 15302516836) (lf 14966579351) (lf 14966579351)) (lf 9445602264933595480224) (lf 1071983720075411622) (lf 3195149)) (node (lf 89464347826477860678565896) (lf 15906480325) (lf 139104127590605) (lf 3244369))) (node (node (node (lf 9887797121270329483268) (lf 116558433779736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 134153036562580) (lf 16846151899) (lf 16443547861)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 9298023808194401632412) (lf 123709890896033) (lf 140203773386943)) (node (node (lf 87046200935750735069642768) (lf 16644735060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125908377247941) (lf 132506789404873) (lf 3440925)) (node (lf 90673421238059478307651620) (lf 44535388905489) (lf 110621361574202983892762670) (lf 3424613))) (node (node (node (lf 1695903) (lf 13892812828) (lf 1695903) (lf 1695903)) (lf 2039993) (lf 68725718556701) (lf 8389615707)) (node (node (lf 12550660251) (lf 16644571200) (lf 12550660251) (lf 12550660251)) (lf 12953575599) (lf 1876069) (lf 141304224751857)) (node (node (lf 8265006124671624773784) (lf 126459138850916) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 128106595147973) (lf 16846282987) (lf 3391789)) (node (lf 4228243499) (lf 8265082710607389065360) (lf 62129722499121) (lf 3441009))) (node (node (node (lf 11879587985) (lf 1695784) (lf 11879587985) (lf 11879587985)) (lf 1126004373065261210) (lf 139103053717661) (lf 14020088513050675347548)) (node (node (lf 8117414157133615890572) (lf 116561655005256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356228129) (lf 9003074085041039229092) (lf 3187075)) (node (lf 56627600613411) (lf 1794255) (lf 68726792429645) (lf 3522881)) (node (lf 26941189365801) (lf 1098999269653364884) (lf 9445818464106941382832) (lf 3359103)))) (node (node (node (node (lf 22541666230281) (lf 2031623) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833297) (lf 5704851481) (lf 137455329886418)) (node (node (lf 14295441557) (lf 131952938975276) (lf 14295441557) (lf 14295441557)) (lf 16980091067) (lf 8265145767599913156766) (lf 69826975227967)) (node (node (lf 18144022470681) (lf 16107823216) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 57731273498665) (lf 3211535)) (node (lf 58827831877675) (lf 8707854109071898083468) (lf 9298240007368016167116) (lf 3490133))) (node (node (node (lf 112161729937549) (lf 126454038577176) (lf 112161729937549) (lf 112161729937549)) (lf 12819308695) (lf 9224371956933029675162) (lf 8523800663)) (node (node (lf 828750302635278484) (lf 138550948364346) (lf 828750302635278484) (lf 828750302635278484)) (lf 69823350956091) (lf 9445746397716005126304) (lf 1153061708313116862)) (node (node (lf 123705863954585) (lf 125358687682646) (lf 123705863954585) (lf 123705863954585)) (lf 1630279) (lf 136904835899593) (lf 3359011)) (node (lf 90673421238059478307602444) (lf 62128917192721) (lf 140203907735783) (lf 3359079))) (node (node (node (lf 1140957193) (lf 125354795368476) (lf 1140957193) (lf 1140957193)) (lf 12953526425) (lf 123709890977949) (lf 8523833403)) (node (node (lf 1286173) (lf 1695811) (lf 1286173) (lf 1286173)) (lf 140200686117023) (lf 107598678058756990325784612) (lf 141304224686273)) (node (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (lf 936859236700815496) (lf 1941613) (lf 3227961)) (node (lf 7449600047) (lf 14430150867) (lf 13577312605488242360368) (lf 3539313))) (node (node (node (lf 1237141) (lf 15301640232) (lf 1237141) (lf 1237141)) (lf 35738222026797) (lf 9298154428528259072156) (lf 114852565098911132447113276)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 11806208975238779568176) (lf 108203214782563847118798918) (lf 3285391)) (node (lf 15503581351) (lf 1679437) (lf 132507057873125) (lf 3342661)) (node (lf 62126769446959) (lf 1761367) (lf 958563) (lf 3473791))))) (node (node (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 118211594469526) (lf 1007715)) (node (node (lf 115459056910484) (lf 17046683688) (lf 115459056910484) (lf 115459056910484)) (lf 68723570860061) (lf 69825498701855) (lf 139105067180221)) (node (node (lf 6375858207) (lf 14227767375) (lf 6375858207) (lf 6375858207)) (lf 106115691421873) (lf 128108608643239) (lf 3514795)) (node (lf 26940786663433) (lf 7315497029) (lf 139104127639725) (lf 3195211))) (node (node (node (lf 10201727113) (lf 94568200896536) (lf 10201727113) (lf 10201727113)) (lf 12685090981) (lf 6376087579) (lf 16980582645)) (node (node (lf 14429659287) (lf 12482797626) (lf 14429659287) (lf 14429659287)) (lf 12953559197) (lf 6510338129) (lf 14093884496544365527102)) (node (node (lf 53328528777241) (lf 17046683727) (lf 53328528777241) (lf 53328528777241)) (lf 55531042086981) (lf 62129454227497) (lf 3490065)) (node (lf 129205167038635) (lf 909391) (lf 62129856929895) (lf 3277151))) (node (node (node (lf 647199) (lf 10469310492) (lf 647199) (lf 647199)) (lf 104465954029718) (lf 51133398294557) (lf 140754200461496)) (node (node (lf 32437673631771) (lf 13893107776) (lf 32437673631771) (lf 32437673631771)) (lf 11732417495893935505438) (lf 7181475939) (lf 141304359002305)) (node (node (lf 123705863938193) (lf 139652339056726) (lf 123705863938193) (lf 123705863938193)) (lf 126457663258823) (lf 7449960491) (lf 3408169)) (node (lf 130304812916909) (lf 132505178579145) (lf 140203773452463) (lf 3162479))) (node (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 94905178124558541550665770) (lf 139103322218709) (lf 16980598971)) (node (node (lf 121506572230797) (lf 15435874371) (lf 121506572230797) (lf 121506572230797)) (lf 17114325167) (lf 130307497681061) (lf 141303419248833)) (node (node (lf 55528357404707) (lf 16644964464) (lf 55528357404707) (lf 55528357404707)) (lf 647245) (lf 59930565189677) (lf 3326271)) (node (lf 11745452199) (lf 1794259) (lf 132507057856721) (lf 3375485)))) (node (node (node (node (lf 4630814725) (lf 1695751) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 5839167561) (lf 811059)) (node (node (lf 46730922074117) (lf 11543371820) (lf 46730922074117) (lf 46730922074117)) (lf 68723570745373) (lf 123710025195735) (lf 9445872513900345131228)) (node (node (lf 10671579287) (lf 15033172047) (lf 10671579287) (lf 10671579287)) (lf 7121298999747529801888) (lf 1071984270166999206) (lf 3227913)) (node (lf 89464347790445215167578120) (lf 14832771277) (lf 139104396091597) (lf 3490125))) (node (node (node (lf 24740957888517) (lf 109961363914776) (lf 24740957888517) (lf 24740957888517)) (lf 12684927125) (lf 16846135515) (lf 16980549861)) (node (node (lf 1302679) (lf 116560715481146) (lf 1302679) (lf 1302679)) (lf 16980091053) (lf 123710025212113) (lf 141304358887615)) (node (node (lf 53328528744465) (lf 125358553464916) (lf 53328528744465) (lf 53328528744465)) (lf 117111747322053) (lf 136904835916005) (lf 3522841)) (node (lf 1417261) (lf 1958095) (lf 69826572574767) (lf 3514795))) (node (node (node (lf 1433745) (lf 10469531676) (lf 1433745) (lf 1433745)) (lf 171527639466008) (lf 68725987057741) (lf 2056315)) (node (node (lf 12550643867) (lf 125357211287616) (lf 12550643867) (lf 12550643867)) (lf 106115691405487) (lf 15772459235) (lf 141304358904033)) (node (node (lf 123708011454617) (lf 16644833376) (lf 123708011454617) (lf 123708011454617)) (lf 5436416069) (lf 16846266603) (lf 3195179)) (node (lf 8707709974640019669132) (lf 123709085524113) (lf 1974385) (lf 3342703))) (node (node (node (lf 10805715081) (lf 548904) (lf 10805715081) (lf 10805715081)) (lf 138001528627387) (lf 139103322218653) (lf 16846250171)) (node (node (lf 8117414157133615939732) (lf 17046683715) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356260921) (lf 128108474179749) (lf 9482770504547611443392)) (node (node (lf 15369347237) (lf 17047683198) (lf 15369347237) (lf 15369347237)) (lf 1695949) (lf 62129722662957) (lf 3440961)) (node (lf 16040452263) (lf 121510330671253) (lf 9445818464107210014896) (lf 3473789)))) (node (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (lf 132504104607919) (lf 5839069209) (lf 2056419)) (node (node (lf 1745045) (lf 123156845821996) (lf 1745045) (lf 1745045)) (lf 106115557187741) (lf 123710025162911) (lf 9335178535360133824700)) (node (node (lf 14966841503) (lf 15435874383) (lf 14966841503) (lf 14966841503)) (lf 9445602264933327044768) (lf 1908841) (lf 3244301)) (node (lf 1400875) (lf 13758931085) (lf 139104127590573) (lf 3342673))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 134152767963284) (lf 14967070875) (lf 2007269)) (node (node (lf 2214797321) (lf 126456320278586) (lf 2214797321) (lf 2214797321)) (lf 1564735) (lf 1153045214564942032) (lf 1153061709118554334)) (node (node (lf 87046201075363972919787536) (lf 138552693194836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 116561924391109) (lf 136904835915977) (lf 3522845)) (node (lf 90673421184014633310388236) (lf 62128917192781) (lf 132507192090855) (lf 3457381))) (node (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (lf 12953526425) (lf 68725718491165) (lf 8389615675)) (node (node (lf 14698143899) (lf 138551351017536) (lf 14698143899) (lf 14698143899)) (lf 12953575583) (lf 107598678076773038304280644) (lf 141304224751841)) (node (node (lf 8265006124671624773776) (lf 131956697071716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 128106595147913) (lf 16040943787) (lf 3440941)) (node (lf 7449468971) (lf 8855378520966094717072) (lf 13577312605488510992464) (lf 3457393))) (node (node (node (lf 14027071633) (lf 14227767336) (lf 14027071633) (lf 14027071633)) (lf 1126003273486385306) (lf 139103053652125) (lf 14020088513050675347516)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 35738356162593) (lf 9003056068993060733092) (lf 3195139)) (node (lf 56628003282983) (lf 1925327) (lf 68726792429613) (lf 3547567)) (node (lf 35737416622125) (lf 1098995421161226388) (lf 9445818463007429755056) (lf 3383707)))) (node (node (node (node (lf 40134926082057) (lf 16912449543) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607889) (lf 6510157849) (lf 2007157)) (node (node (lf 14295474325) (lf 16644407340) (lf 14295474325) (lf 14295474325)) (lf 103916399599773) (lf 9371954918371161129118) (lf 69826438225983)) (node (node (lf 35736342749213) (lf 2031695) (lf 35736342749213) (lf 35736342749213)) (lf 811075) (lf 62129454243913) (lf 3244303)) (node (lf 58827831894059) (lf 1695823) (lf 8855504637150434525356) (lf 3211609))) (node (node (node (lf 112161730035853) (lf 131951596797976) (lf 112161730035853) (lf 112161730035853)) (lf 12819161239) (lf 1810525) (lf 7986798679)) (node (node (lf 828746454143238280) (lf 139650460008506) (lf 828746454143238280) (lf 828746454143238280)) (lf 69823350956079) (lf 1153045214564843680) (lf 1148555359906676926)) (node (node (lf 123708011454623) (lf 126458199326806) (lf 123708011454623) (lf 123708011454623)) (lf 56630687899719) (lf 136905372803273) (lf 3211559)) (node (lf 97318390292645) (lf 101553310987325458780586000) (lf 132507192058031) (lf 3424615))) (node (node (node (lf 3288473613) (lf 126454307012636) (lf 3288473613) (lf 3288473613)) (lf 16711688377) (lf 139103053766869) (lf 8255135803)) (node (node (lf 15944730714125) (lf 14227767363) (lf 15944730714125) (lf 15944730714125)) (lf 12819325103) (lf 107598678076771388835266596) (lf 141304224555201)) (node (node (lf 87650737709102135901454371) (lf 131956831289446) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8560226109437932765320) (lf 62129722712165) (lf 3326265)) (node (lf 11879702699) (lf 14698586323) (lf 13577312604388730732592) (lf 3252619))) (node (node (node (lf 1269909) (lf 15435874344) (lf 1269909) (lf 1269909)) (lf 35738222026781) (lf 1826911) (lf 14020088509751603462204)) (node (node (lf 2080595991) (lf 131954818023496) (lf 2080595991) (lf 2080595991)) (lf 11806208975238779568160) (lf 108203214782563847118798886) (lf 3326211)) (node (lf 15436464295) (lf 5436448837) (lf 139104396091627) (lf 3162439)) (node (lf 35737416605737) (lf 6376054855) (lf 958515) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19224b9c33307e1 0x4e402c49758c5a 0x195c33b4977828e 0x25ee1bc847c92f3) (w 0x1e224bec2a90d21 0x41b686f90fbe 0x1e624c0c32712ff 0x11c41bd47998fd6)) (q (w 0x1c243ba498388be 0x261612a86448eeb 0x1be24c3c7d90f6d 0x1c7237cc0010df6) (w 0x402586f70fca 0x38401780c70df7 0x1f843b7498981ca 0x26360b882369317))) (q (q (w 0x5fc4c7c07d0489 0x264e3fb87bc9323 0x94c4cac0a50489 0x26661e984bc932f) (w 0x96c4cdc62b0c8d 0x267e3f587e8933b 0x268e33c89a18eda 0x1fac3b649a585fe)) (q (w 0x26a64d082fe934f 0x7324d2c1311349 0x18b432349ab835a 0x1c1e383879c935b) (w 0x16343cec16f09e9 0x12c3808724935f 0x8e2392c7830e03 0x53402c49b1813e)))) (q (q (q (w 0x26d622a86789367 0x100a4dbc3e107e9 0x1fdc3b549b987ba 0x26f61ef861c9377) (w 0x19224dfc59506f5 0x270e30f89c184aa 0x1b5447f852710e1 0x10124e2c6211206)) (q (w 0x11fc35049c787ba 0x272e09283049393 0x17624e6c3e10c39 0x95448049cf8b56) (w 0x136c2b7888c93a3 0x78c0f48321039a 0xbac1f88161072e 0x1a04341823306f6))) (q (q (w 0x1a1433186650cce 0x142c28282410c3a 0x23dc20284030166 0x17f4479847f090a) (w 0x23fc36c862511ea 0x23e436089050daa 0x187c32489c50dae 0x1872282c9d11202)) (q (w 0x22a428389c58cce 0x1a9415b82bd0482 0x17e432485410a0a 0x1b544e8861f0bf6) (w 0x1b6446186c1120a 0x1c2c3fa88fb1202 0x1db438187b30ed6 0x1c0e04182428a0b))))) (q (q (q (q (w 0xaf4454866704ea 0xc14181827b056e 0x21c4106824d0a0a 0x241436a88ff13a2) (w 0x1b5c47c81310d82 0x141648086d91186 0xfd41fb84710671 0x141441749d3813a)) (q (w 0x189447a861f13a6 0x934181450591f6 0x27563fb87f493a7 0xf8428249d78f62) (w 0x141647d862511ea 0xc024ecc0810469 0x223442882070256 0x276413d82af0562))) (q (q (w 0x187c36a88ff13b3 0x1fd4385876b13a2 0x17ec2fc84850d4a 0x1a2c11a49db9202) (w 0x23d24eec09d07ea 0x274430f89dd081a 0x101a4edc8f713b6 0x1dac4ec89dd815a)) (q (w 0x16ac35187f50e16 0x1924297834711fa 0x17e447986d511fe 0x14144e8861f0bf6) (w 0x26da385c90113b6 0x24024ecc09d08ce 0xaa411a49db8dae 0x278636c890093bf)))) (q (q (q (w 0x278e48286c11201 0x230c4ed88f90e16 0x294121470b93c2 0x27444f2c2b713b7) (w 0x1f843df470b8e16 0x1fd64dd87f48f7f 0x16ac10686a30606 0x17e429788fd10e2)) (q (w 0x1fc13a49bb8bf6 0x199c14e823513cf 0x27a615b82bd1152 0x4c4438824d1375) (w 0x1b5c4e188ff11f2 0x27a4385882f0daa 0x141630f89d10a0a 0x8da385c16f0465))) (q (q (w 0x13a430e49bb812e 0x141448044e987f2 0x25c11a450593c6 0x14144f088c293a3) (w 0x27864ea87d08a0b 0x1f4a4f1c5d90d42 0x26ec47a49e9933e 0x187c28289030c46)) (q (w 0x27ae1ee84069377 0x26ee48082551375 0x19224e1c9c31201 0x13bc1fb49ed84c2) (w 0x1eb63d787ac93df 0x25c1f089ef1385 0x23ec31188f51376 0x187c28289030c42)))))) (q (q (q (q (q (w 0x26ee4d083048a0b 0x19124e1c52f0c89 0x11a41fa49f18a72 0x27d63ba830493e7) (w 0x1c744fbc7e50f0d 0x169c4fcc04b06da 0x1fdc3e849fb8b5a 0x27fe12a823493fb)) (q (w 0x8da500c0810c39 0x7b40bf4a038122 0x914503c243140b 0x282e3fa83009413) (w 0x191a506c52f0c85 0x141430f8a0f84aa 0x26fe2c189be8a0b 0x24d2508c2611105))) (q (q (w 0x284e49689390d96 0x28563198639126d 0x1d5c3dac7e10f69 0x285e1f080868eaf) (w 0x193250cc3cd0981 0x269c399464d8db2 0x287615282329437 0x19223a7c7e50e9d)) (q (w 0x165c3484a1f8a7a 0x269c3d94a218c5e 0x288e0488234934f 0x285a4efc63313bd) (w 0x1fac3aa4a25812e 0x287e3148a1e8eab 0x1382513c5910d21 0x1d5e2bb81bd0eae)))) (q (q (q (w 0x28a614782831179 0x1f4c515c7eb0f65 0x28be2ef84e1145b 0x1d663f787d90eb1) (w 0xd8a39bc7090e6d 0x162518c3a90756 0x189c3264a338216 0xb4616880588c9b)) (q (w 0x1fba51ac2d90d71 0x1d6433b4a378fb2 0x195c33c4759837a 0x28ee1f083f69473) (w 0x28f632885770ced 0x9e251fc343080d 0x189c3244a418cda 0x291631486489487))) (q (q (w 0x8ca523c6610d1d 0x1a3a524c633055e 0x54a525c3950726 0x293625b84c1021a) (w 0x13ca399c7eb0e65 0x7a402c4a4f899a 0x294e166824294a3 0x1f9a3dec9fd0f79)) (q (w 0x295635289fd93aa 0x198c52bc66506f5 0x296e15b830094b3 0x90a52ec53f0c85) (w 0x18cc4b64a5f85c6 0x9dc0858a5094c3 0x12143524a5184ea 0xb3e16782d094c7))))) (q (q (q (q (w 0xb46333866d12e1 0x18c4532c3dd07e9 0x18642024a6788ea 0x29ae24a86ba94d3) (w 0xac411a4a6d8d8a 0x29c613e88bc94df 0x9ca539c6c10d25 0xa6413a4a7585be)) (q (w 0x1e1e3c3836c94ef 0x175a53cc0cf142d 0x11141f64a7b8b56 0xccc2794a7d87b6) (w 0x29d60d28a7494ff 0x16406682e104e9 0x182c33c40cd94ea 0x2a0e12982349503))) (q (q (w 0x1a5634a86110d31 0x192234cc7e10f35 0x182c352479b8c22 0x19741334a858c0a) (w 0x1aa430086a6950f 0x44421b849e8d4f 0x55402681588d53 0x15fc2c78a5682ab)) (q (w 0x19da0acc6950d26 0xef42ef4a578ca2 0x1a9a545c2111513 0x28fa546c5ab090a) (w 0x1e141b64a8f815a 0x1f8c3bc4a918dea 0x162196c32d0f0a 0xdea3c2c07503ca)))) (q (q (q (w 0x162549c57f0b1e 0x1a4a54ac21f042e 0xcbc1f84a978552 0x15f426784f29533) (w 0x2a761ef83f09537 0x100a54fc0a900b1 0x1432550c48f07c6 0x17b2551c5b709a2)) (q (w 0xdea552c5b90afe 0x2a9e33284f30662 0x1334199853109ed 0x2aae1ef83f89553) (w 0xfc2556c09707f1 0x1f343b24aaf866a 0x12c1658ab18e42 0x4d400f83be9567))) (q (q (w 0x1c6c37a87390f22 0x6340ca81d90096 0xa4c11946f580ca 0x2aae22f8aaa956b) (w 0x2ade09889bb0ced 0x564348839314b1 0x28f63108a3c9573 0x2aee26c86070ced)) (q (w 0x1ece31087b30fd2 0x9123f4c9a105f9 0x4f44d94abd815a 0x19f430384d89367) (w 0x2b064c5872c957f 0x1e2a561c1e70359 0xbf237ec36d0dfa 0x5a40ca478b84fa))))))) (q (q (q (q (q (q (w 0x2b1e12d8646958b 0x90a564c53d0c85 0x15bc26c4acb815a 0x14942704acd898a) (w 0x97c3234acf864a 0x135a569c6d915a3 0x18443234ad5898a 0x2b66515874695af)) (q (w 0x254a56bc25515ad 0x198456b86d70832 0x2b7609282fe95b7 0x25ba3c4c78906d9) (w 0x2b7256dc66115b6 0x2c41224add84fe 0x2b86126888695bf 0xc0c4c5c98b0e91))) (q (q (w 0x1b5c4a94ae3832a 0x2b9e15b824295cb 0x8e2574c0a50175 0x1f843a44aeb82de) (w 0x2bb64c581948e93 0x1912577c07d0469 0x2bce36c8af184be 0x8ca57ac6d90c8d)) (q (w 0x7b41214af784a2 0x2be603e8991048a 0x1dd41804afb8a6e 0x1e443f1871a95fb) (w 0x1f45734aff8096 0x2c060b9824095cf 0x9845114b03856e 0x8d457d879a960b)))) (q (q (q (w 0x25bc56d89050c22 0x1c143a5479b8cc2 0x25bc12a879a8e0b 0x191c4b7474b8cc2) (w 0x89c33086850c22 0x24c11a474b8e96 0x2b6e36b896e8f37 0x190a57dc03b039d)) (q (w 0x1a1456b4b078a6e 0x8ca56bc66112de 0x25bc56b8b0984aa 0x1d2e33086110e96) (w 0x2b5e078807f01e9 0x8d2585c09f0469 0x98c4cd4b0d813a 0x2c4626284fc961f))) (q (q (w 0x24e2589c2550485 0x1c740254b15812e 0x1c26384872e8e3b 0x1844397c09707e9) (w 0x24e44c18b178c32 0x198449486630e96 0x18643088aae9633 0x1d2c49c898314b2)) (q (w 0x296633089290cc6 0x19da396c7e10e59 0x2c6e31087e18ad6 0x19d43dbca370f6d) (w 0x8641098058946f 0x2c7e4f485de963b 0x5d42804b218cee 0x2c9637286469647))))) (q (q (q (q (w 0x192a56ac32515a9 0x1edc26c4b278a7e 0x182c307867d1653 0x18541fd460b8c42) (w 0xa044bc43f387e6 0x90c0f68a3287f7 0x11a41f94a33848a 0x2cb604f83f49657)) (q (w 0x1eca597c25f0c99 0x18a456447b38fd6 0x191c29f86ec8fd7 0xa6411c4ac98c92) (w 0x2a062ff8a809663 0xa23c6c78d06d9 0x114433c4b3380de 0x1bb259bc657166b))) (q (q (w 0x127a325c64b1486 0x290e203840907c6 0x1ae259cc5bd0a19 0x1f7c3874b3b85c6) (w 0x1dee3ef877a8e1f 0x1bce3f186f30001 0x3ba59ec6510d49 0x155c0d54b3f819e)) (q (w 0x133426785cc9683 0x2ce62668b389687 0x14325a2c53b09e5 0xee42ef4b47899a) (w 0x15dc2b989569693 0xebc1d485f49697 0x25ee1b9897a969b 0x1625a7c0ad0181)))) (q (q (q (w 0x1625a8c2e705d2 0x27225a9c2d705aa 0xe3c1ad49c98b4a 0x10ac2014b558726) (w 0x152c1bd4b57885a 0x2d662fa85f70732 0x2d6e2dc85810be5 0x17ca5aec0dd08f9)) (q (w 0x12144584b5f8b26 0x1c825b0c8b3117e 0x2ac402547218f9a 0x2ac654887788f9b) (w 0x11f2196c32d06d9 0x19e223ec36f06ea 0xea425f4b638ca2 0x125c2044b65875a))) (q (q (w 0x1f8c39c40ab8156 0x135a39cc04b0e36 0x12244fc4b67864a 0xe642f94b698916) (w 0x69c139438f871e 0x2db614f8b6b8cde 0x1afa5b7c0ad0811 0xe6c0e64b71892a)) (q (w 0x10ac35d4b738732 0x2cc1214b75885e 0x2de623f840296ef 0x21a5bdc3cd0971) (w 0x19bc1394b7d87ce 0x87410a805896ff 0x2e061e684b6842b 0x1d825c1c0b10485)))))) (q (q (q (q (q (w 0x12e448847618fee 0x1bde37b8000970b 0x12341b689f70f49 0x83c3e682c686db) (w 0x7ec35085d9020e 0x1afa0fdc6a30bb2 0x1c8402542c78cda 0x1f361a1850c8e43)) (q (w 0x27de2d584c509fd 0x2e161d683a91709 0x2d02354c3ad0d51 0x18a44e14b4183d6) (w 0x17361d785cc9387 0x128224ec3ad0939 0xebc2e544a1875a 0x127e1d6849e8b97))) (q (q (w 0xf522e4c3af0b91 0xea41eb43d58752 0x2e1e31c89d087af 0x2aaa506c6291419) (w 0x18d45544aab8c62 0x1e161d787849553 0xb1a593c6e1164d 0xebc5a142c785c6)) (q (w 0x2e2631589ec9687 0x28a4d7c637135d 0xe841e140a38026 0xefe1d083be8787) (w 0x821a0c0170681 0x4401140218022 0xcae18d832a8047 0x16d2246c3a50919)))) (q (q (q (w 0xe841e045b5874e 0x5e600a81788783 0x29f20bdc01502f5 0x1b0c5524a7d8c46) (w 0x2b3e3128ace954b 0x1d5a4f7c62b13dd 0x2d345ac47578c42 0x2626141898896b3)) (q (w 0x237ac3a10de9 0x1c7c02540018dfe 0x1c6e38d804a8dff 0x19a025c7230095) (w 0x1cf40af40678e4e 0xe2e3c7838a82bf 0x1522214c7a30851 0x1fdc0af45498f8a))) (q (q (w 0x10a63fb842882bf 0x1f022a4c7f70a91 0x1f643eb471f8fb2 0x19e3d780668e47) (w 0x1d6a1c5c7af0715 0x1ddc3a647278eee 0x1d363f1877e8e7b 0x1c6a3adc7e30f8d)) (q (w 0x1f9438a471b8fc6 0x1bde3f286f68e2b 0x1e023bbc7e50f0d 0x1f7c3a0477f8fbe) (w 0x1d763ef875c8e83 0x12a3c0c7df0f41 0x1da4388404b8f52 0x1c663b487188e23))))) (q (q (q (q (w 0x1d4a3a2c7690e89 0x1da43af47538ed2 0x1d8e3b487628ebf 0x23b3c7690ecd) (w 0xc741a040018ed2 0xeac1a343418746 0xd161d58344868f 0x3321a4c3ab0691)) (q (w 0x3ec37a40cd853e 0x115c32987888deb 0x1da633f86770892 0x1e1e43e856b1101) (w 0x9ca3c7c63509f1 0x1e8e17187a18cda 0x1ea61cc839507f1 0x1ea3d7c63512e5))) (q (q (w 0x29023e0c02507a2 0x133c30e47c585c6 0x19c421e47c78c6a 0x1f665b5837a8faf) (w 0x1f7e2e184d10ab5 0x1f8e0fe856113f1 0x1f96308861907e9 0x1fde228812b01c1)) (q (w 0x190a4b9c16b0329 0xa244444a418a66 0xe5419b4b8b84fe 0x13341cac4f709ea) (w 0x9f44254b8d8a5e 0x177a5c5cb8b1092 0x18945664b8f840e 0x97c4694acd82d6)))) (q (q (q (w 0x177c3a487d49723 0x2e5610185de9727 0x2e5e36c862715a1 0x23325ccc1990df5) (w 0xdea5cdc6d90dae 0x1a5433186650b36 0x106c47c4b9d8d26 0x2e864ea86a2973f)) (q (w 0xc0a3c5c1ff0f15 0x225c44e8131041a 0x14cc3224ba38f16 0x10225d3c6d5174b) (w 0xedc4fc4ba9867a 0x2eb629b88f69757 0xdea159c2b30f35 0x15bc5674baf81a2))) (q (q (w 0x2ece463837a9763 0x2ed636c86c111b1 0x806100802d0379 0x3ba5dbc01b0321) (w 0x166c2c38921175e 0x14341a18900975f 0x6525dcc5170a56 0x27e25ddc01f0a56)) (q (w 0x2e725dec481090e 0x164434a4b9d9242 0x143a5e0c2ab177f 0x24c4114bc38a6e) (w 0x18ec2d586a2978b 0x2f2629b864a978f 0x2f245e5c419105d 0x20e436c86c104aa)))))))) (q (q (q (q (q (q (q (w 0x298a5e6c6d50dae 0x2f3441e4a638c7a 0x2f3e1f2861c979b 0xabc5e8caf90469) (w 0x14f441d856f104e 0x17641dc882f0c96 0x2f1c3fe87230bba 0x189c27d85ab0a42)) (q (w 0x834422883904aa 0x1b5c5e6882b107e 0x2f3636c86d50d82 0x20da5e9c4fb02fd) (w 0xaf45e64bd5881a 0x1b0441588450cba 0x283a5e6c8290db2 0x2f365e68bd78c4e))) (q (q (w 0x2f6617e87f5178d 0x17625edc65d057a 0x28ba5eec55d0b4a 0x28be101856f0772) (w 0x143428881ef0b95 0x2f861f28a3e97bf 0xaca5f1c2550c95 0x2b74098885b04aa)) (q (w 0x1b5c3138ba30606 0x254a159c24d0daa 0x2f9615e8ba38836 0x65438287710566) (w 0x1b0436b801f0a56 0x2e7a5f3c24d041a 0x1b645f38be30a6e 0x2f8e36a86c10dae)))) (q (q (q (w 0x9540b58a49112d 0x2f9e20d81611292 0x252c5f4c65d178d 0x1dac20d89d512a6) (w 0x83436086d70566 0xace36086d717ca 0x5c25f2c41b1295 0x8d25f5c235055e)) (q (w 0x14bc27a4bed84f6 0x19745314bef899a 0x1a245f78be697e3 0x189c5f181611612) (w 0x28141224be38dae 0x2f345f182b297cf 0x2cc24f84028567 0x2f8e0588b128167))) (q (q (w 0x13645f9ca2d0bb1 0x2e6a5fac16b0ade 0xace5e682b30836 0x2e6e181898b0319) (w 0x2f34159841b1165 0x106c4a642b38dae 0x1b5c36a82b317ef 0x49442d42b3979a)) (q (w 0x5ac26c4bcd8262 0x197415e8a6297f3 0x2ff631e86a497f7 0xdea159c2b317ad) (w 0x2ffe2c8859b123a 0x1bfa600ca910f21 0x1a9a601c2bf0582 0x2b5a602c76b13aa))))) (q (q (q (q (w 0x198c332837b0076 0x2ce0598406980f 0x3c238bc77b0e2d 0x2a4438940f180fe) (w 0x6f40da8033033a 0x302e20f88f49813 0x27545f489311792 0xaf410683030ed6)) (q (w 0x24e4499824d0262 0x1b0436a88c9125a 0x303612a86d90dae 0x283a558cab10655) (w 0x189c4578835181a 0x303e1588692981b 0x3032608c2bd15b9 0x77c0d64c0d8566))) (q (q (w 0xdec1cb81cf03a2 0x185c331866509f2 0xabc0b785970d2e 0x253a0efc6331242) (w 0xaf4098896f0d8a 0x9f4126878b060a 0x304e20889428b2f 0x11344c44c1587c6)) (q (w 0x1b140928c17929e 0x6544b78863003a 0x14845ed80890126 0x133427389610472) (w 0x66c0cc8c150c3a 0x16542c181b506f6 0x2074475855d0d02 0x9343198921123e)))) (q (q (q (w 0x1db43aa873304fa 0x8342cb876f0e92 0x185c3318aa689cf 0x18cc49084e70d2e) (w 0x1dbc3a48bbb1202 0x2a9e126820d0b2e 0x306630e83e51825 0x5dc0ba86c5182d)) (q (w 0x6540c6896f003a 0x2074475852117b6 0x1ccc13e824d123e 0x165c3b787490eda) (w 0x305e0468125041a 0x305c4b084cd1831 0x2a9c34282b110c6 0x2f6c4b04aa78c66))) (q (q (w 0xac427386969833 0x2f6c60b874b10c6 0x2404553853112c2 0x1dbc3a486331776) (w 0x934106827d0b2e 0x13d43408a0089cf 0x2a9e3198239099a 0xedc2d3842512fd)) (q (w 0x160c2ef85d906f6 0x1a5c4a7855d0b2a 0x2f6c4b7874b0d8a 0x23ac55389610a42) (w 0x18cc490891f103a 0x9f42cb87710e46 0x58c0b0824d041a 0x24d442084e702d2)))))) (q (q (q (q (q (w 0x2a9e20d894e82d3 0x25845ed896f0d8a 0x1a2427a84cd182f 0x9f4126863302d2) (w 0x21042738161041a 0x160c34b4169926a 0x107448044e78cc6 0x24042988c168d13)) (q (w 0x227c13e8169083a 0x93445d893503be 0x2eba0b4c20d1082 0xabc31986970126) (w 0x77e1578921180e 0x2fa45d7c9e10bb1 0x27e2603c2bd0b56 0x5b44c04c17864e))) (q (q (w 0x130c26c84d702ca 0x25bc2d48c150c3a 0x109420d894f0d8a 0x161c2cd85d906f6) (w 0x207447586970aba 0x149c3128921123e 0x1dc4391876d1456 0x93413f8125060a)) (q (w 0x18f44a14981841a 0x16941a186a31837 0x88a60ec50f0a22 0x5840e581cf00da) (w 0x5cc0be818d035a 0x250c23f8bfc835b 0x250a0e7c3430972 0x1a9c31e847f0806)))) (q (q (q (w 0x73c28a85a50d46 0xaf41e28c19035a 0x1d2c34086ef06f6 0x193c33086630cca) (w 0x24044c086170c32 0x1dbc4ea8749083a 0x9fc09283050ed6 0x24d415781df10c6)) (q (w 0xbb431988bb1242 0x8342e78841049a 0x6b60b489590a4e 0x73e0bd86f70e7d) (w 0x66c0cc84c50652 0x6d426c84e1031a 0x1dbc3aa8a2b0e92 0x165c2b7816b0eda))) (q (q (w 0x149c0d6889f04fa 0x8340b489590c4a 0x22ec40e893511d6 0xe720b4c841049a) (w 0x6b601583210762 0x5a44b386db154d 0x278a0b4c841126a 0x13ca0efc5210b56)) (q (w 0x2a9a111c3310a62 0x24d40b488d50dbe 0x305430e41699082 0x126c60943c5899a) (w 0x17644b785a50d6e 0xf144b0852117b6 0x24842ca858306f6 0x1dc4391868f0aba))))) (q (q (q (q (w 0x9ec092824d060a 0xf1646a820d0d26 0x262439f84470eed 0x66c0ce84c502f6) (w 0x13640c681db0062 0x176410081bd036a 0x2564312852702d6 0x28ac3a48723078a)) (q (w 0x1dbc3b887330eaa 0x49404683050eda 0x227c431824d041a 0xabc158855d11aa) (w 0x1a4c347827b0552 0x18cc48f881d11d6 0x66400681ce83b7 0x6d4270818d0336))) (q (q (w 0x1d545158749037a 0x301c3c5876d0ede 0x23ac12682bd04fa 0x5ac2938203103a) (w 0x9440b88232839f 0x256431281cf11aa 0x2e742ae8595113e 0xdec58c86330d2a)) (q (w 0x76c33189210cca 0x24d442088bb02d2 0x6f40d684e0839f 0x149c2b7816b0bbe) (w 0x240411189590c4a 0x1d545158723083a 0x2b744b0876d0ee2 0x93410682bd17b6)))) (q (q (q (w 0x1a1c46a889f10c6 0x9ec15482af0562 0x199458c837b039e 0x24d40ed86170cc6) (w 0x18cc45d89211082 0x24840ac41ad82d2 0x66c0ce897e82b3 0x6f40da8031005e)) (q (w 0x25641bd816b084a 0x15742c4857f0b1e 0x247c40e88eb0d1e 0x73e0ac827b1242) (w 0x2a9a0edc3311689 0x884353847f1332 0x17dc4b085a50b7e 0x88e28b851d0bda))) (q (q (w 0x253a1e2c5351839 0x262423f844d097a 0x18ec0bb81750d4a 0x5cc00e83c512c2) (w 0x5ac111818d032a 0xaf41e381db12b2 0x199458c868706f6 0x73c30b864f0cc6)) (q (w 0x1d543a4841d1202 0x1db43b789d50e66 0x49404683050ed6 0x227c431824d03fe) (w 0xaa415782b111aa 0x6b44b3815904f6 0x24d4475863302d2 0x248448f881d1082))))))) (q (q (q (q (q (q (w 0xb1435241699176 0x16a42af85d8835b 0x157c26384d8839f 0x16ac31d86a08447) (w 0x5a66068168878b 0x1922223c74102f5 0xa9c3cd45978a6e 0x1a1e12a862d0d03)) (q (w 0x1b94377c41b12a1 0x21924f1c8431303 0x9fc11a8b458126 0x2ff612a862d04f6) (w 0x165c603c41d1205 0x2ff45ed8963181b 0x210c4f188d7049a 0x235a4f1c2550c5a))) (q (q (w 0x210c4f1820d1302 0x25c436586ee9303 0x95432388431302 0x260645e89370c5a) (w 0x191a4f1c2d71529 0x192260ac2550dc6 0x9546038c198a7e 0x25b44c089690c5a)) (q (w 0x5a60b489371086 0x211a4c0c2bd17d1 0x106c43d4c1d8126 0x191a610c6d7183f) (w 0x30845eb4c238c4e 0xdea610c877104a 0x30844414c2590ea 0x1a8a0b4c169110a)))) (q (q (q (w 0xb0e32e82c30b5e 0x6b632e84870359 0x28e39087290145 0x7410783bd00cd) (w 0xe9c1d286a08e53 0x3ec07e86a49843 0x1104240842881fb 0x4bc394444187b6)) (q (w 0x7e415c82fc825f 0x48415d82fe8e53 0xabc1588848984f 0xe841d385dc9853) (w 0x30b612882349857 0x2522617c2bd0f15 0x64a618c89702de 0x5ea002c18d000a))) (q (q (w 0x6540c9874102b6 0x9fc09582fe9867 0x5cc0b0818c986b 0x1be43a881a2986f) (w 0x30e60b284d88ea3 0x30ee101820d1115 0x1be261ec3c90979 0x4c417f416582ca)) (q (w 0x31060498238987f 0xefa621c92506f5 0x5bc6204aff95fe 0x1f242da4c458c6e) (w 0x31260418248988f 0x312e00e817b0325 0x64a61bcc370a1d 0x652626c19502b6))))) (q (q (q (q (w 0x2b12627c01b02da 0x278c1894ac58036 0x2a5a4f1c2510632 0x81c4344a978c66) (w 0x314e128824298a3 0x244c472881713f1 0x5bc1568c4098ab 0x133429884f49883)) (q (w 0x30e62648c3898af 0x31661d083a70bad 0x19d262dc791077d 0x216a62ec4530ae2) (w 0xa944244c5f8126 0x7437d4c61854e 0xc3c5bb8b1c8df7 0x2bae31b8aea98c7))) (q (q (w 0x255c4a486cf12b9 0x216c156889698cb 0x2184156889c98cf 0x82c096830498d3) (w 0xfae1f5867498d7 0x2872636c0b1106d 0x1c7250ec63702de 0xafc17e4c6f8e9e)) (q (w 0x4c41824c7183f2 0x1be263ac1ff18e7 0x1ada63bc7890992 0x26d263cc5b90cd2) (w 0x3d263dc657050e 0x131c5fc4c7d806e 0x3206049885e98ff 0x1102641c1ff156d)))) (q (q (q (w 0xc44fc44418192 0x321e1f3861c990b 0x195c140820d156d 0x322e4dd86789913) (w 0x195c1408131041a 0x188c22589a4991b 0x323e12a879a934b 0x60427f4c918c5a)) (q (w 0x324e2d5863b0bb2 0x172a644c24d1911 0x144405981ef06f2 0x323264ac3430a1a) (w 0x323612686230896 0x17641de83b713f5 0x47407049fb8bbe 0x8344e5411d818e))) (q (q (w 0x325e1568c909397 0x1faa64cc255046d 0x2c45f04c9b8d96 0x5bc3cd884897c3) (w 0x327e12c8b24993b 0x3286314853d1381 0x328e2b982031641 0x8d250cc6e11431)) (q (w 0x18b46338ca598be 0x18b44c24ca784aa 0x32a62bb8bf8930b 0x32ae10d82a50631) (w 0x18b40b782ad1611 0x18842b58c88995b 0x19dc4f485d69913 0x18f424286a0995f)))))) (q (q (q (q (q (w 0x261c3f786769963 0x32d665485771967 0x18b465bc2ad0f35 0xa343cd884a9973) (w 0x18b45074cbb84f6 0x32fe4f485d8997b 0x324c26c4cc194ae 0x264c3da8c938e46)) (q (w 0x19d43f387ed0fde 0x22d445b856b098a 0x194428b853d0a6e 0x33162e286b89987) (w 0x2b5a663c2a71095 0x26ec33f4cc980da 0x184c30d83f69997 0x333e24a89b8999b))) (q (q (w 0x18d41998ccd09ed 0x8741e58b5e89ef 0x2d7e05689ea843b 0x31fa668c2530489) (w 0x5f454f4c7f8ace 0x95c5a982410486 0x334e19c83f0953f 0x2c4a66ac3cd06c9)) (q (w 0x1c941a04be797ce 0x1c9627f84fd02ee 0x1e2266bc53f180d 0x1c7266cc3410efe) (w 0x39408080350e2a 0x1c7c3b84cdb81c2 0xadc0b9830309fe 0x251266ecb13048a)))) (q (q (q (w 0x18ec66e84110162 0x49410684c50b56 0x14f44b1895b049a 0x25c420e89030a6e) (w 0x190437286cb11ae 0x25a43778517197a 0xd1a66bc88519ae 0x1b8432185330a7e)) (q (w 0x3386067827499bf 0x100a671c1e70355 0x325c4454ce58c2a 0xa1c142884d19cf) (w 0x268433b4ce9914a 0x81c2b9830119d7 0x33be391877099db 0x2bf2678c27b0465))) (q (q (w 0x32ea57ec7f30236 0x48c17f4cbb8502 0x26004803499e7 0xf8445d89ef1489) (w 0x2bb41824035844e 0x187c01a89fe95db 0x22ec30f8c991176 0x33d64c58192806b)) (q (w 0xce267bca4b0671 0x2eea67cc3f50726 0x191a67dc24d041a 0x1a2c3234cfd8d82) (w 0x340612a823519ff 0x22f45f5cbeb1931 0x187c01a88b50c42 0xd645d82551176))))) (q (q (q (q (w 0xbea681cbaf1961 0x1b5c4c24d058ede 0x341e31188bd1176 0x341c29e841d1151) (w 0x22bc45d8625116a 0x2b1c4144d07806a 0x187c36b8d071a13 0x22bc45d8623117a)) (q (w 0x28145894d07806a 0x342e0528cd1140b 0x189445a88bb0a5e 0x20a2686c035115e) (w 0x22cc6868d0f8836 0xd601a88af1a0e 0x1a4455c861709e5 0x1b544c24ab98b12))) (q (q (w 0x22ec01a89c09a0f 0x22b44c140358c3e 0x260e1ee861c8c3f 0x1a4434a86630c3d) (w 0x343667785d88c3f 0xd2688c0a10171 0x14e44c24d13812e 0xd268bc6d51a2b)) (q (w 0xacc45d40358122 0x344c4578623117a 0x191a01ac03510d6 0x1282159c6270dae) (w 0x9541594d13821a 0x346e33186909a33 0x20a23dec7bd09f9 0x22cc3138ac7083e)))) (q (q (q (w 0x4c44e94d1d9a32 0x1ae415b8d0913a7 0x16942d588bf1632 0x1ed43ba87d50bb2) (w 0x22dc2628bf90f76 0xd429e8537116a 0x83468c88b30c4e 0x22a268fcb97114a)) (q (w 0x2c2268ecd1f1a3a 0xc1426c827b02c2 0x1f743e987751456 0xabc5844d1f806a) (w 0x1db451584d902c2 0x2c6435c82b713a6 0x17642d285ab117e 0x22d445b84c51a3e))) (q (q (w 0x107c454853d0a6e 0x189c01a8131049a 0x22941068d191166 0x342468e8889172e) (w 0x22ba4e9c9850c4e 0x1574313861f0836 0x187e68c88b313a6 0x34762b782af1111)) (q (w 0x261429e841f1151 0x274c30f8d1d116a 0x189c6848d191166 0x187c28b89848c3f) (w 0x274e2b785d88c3f 0x13f2684c7bd0bb9 0x187c4354d1d867e 0x17b40f285cc8c3f))))))))) (q (q (q (q (q (q (q (q (w 0x93443541e58bee 0x348612a899a9a3f 0x191429f84191151 0x189c12a8d191166) (w 0x187c45c8d21115e 0xc0c25585dc8c3f 0x1ff43ba87231a47 0x34962d58a8d0ffe)) (q (w 0x1c7c693cb0109fd 0x34a62d584c50c7a 0x349a5d5c3bd1755 0x17743e88d2b9326) (w 0x32c432c865b1756 0xb0415f8d290ffa 0x16ac1068d25056e 0x22d445b886b098a))) (q (q (w 0x104c454853d0a6e 0x229c45588b10c7a 0x145c45f88b31012 0x181c3008d269a4b) (w 0x2d7c28582469a4f 0x106441488af015a 0x91e29b88a9083e 0x26e40568d0f115d)) (q (w 0x131445a4d298812 0xcf41a384fd0a7a 0x1a82696c8b70a2e 0x34b4694847f1a4e) (w 0x18ec28b899313aa 0x22cc15b8247116e 0x2d7c4574d27917e 0x34be20f84191052)))) (q (q (q (w 0x196c3df87fb0d41 0x73c1de8bab0e4a 0x21ac262820d0bba 0x34bc454853d116a) (w 0x229c4558d2908fe 0x18ec1fe85171012 0x34ce32d86a09a63 0x34240e784a71756)) (q (w 0x21ac3fd84c5041a 0x34b429e87bf116a 0x1f44698833d068e 0x202445388ab1a4e) (w 0x18ec15f82c10a2e 0x22cc15b8247116e 0x91c45b85ab117e 0x349e45f88b3056e))) (q (q (w 0x83418184ab1a11 0x22d44358775098a 0xd1c696853d0f86 0x342645b8517067a) (w 0x1dd4391820d1a45 0x1a9c3ff87fd10d6 0x18ec6848d2908fe 0x342628b88b70b56)) (q (w 0x34bc414850b1579 0x342429b88a9083e 0x349469388bf1166 0x1b0436a88b90c96) (w 0x34645cb88a50c3e 0x348e268861c9a13 0xfc2692c65b13f1 0x2b44584d2787ba))))) (q (q (q (q (w 0x196632c8d249a53 0x22c4692c4131165 0x34c61578a229a5b 0x34d638d87130065) (w 0x22bc04e8d0107e5 0x5ac5178321064a 0x9344148d311112 0x145c29788b510d6)) (q (w 0x22cc31380350c92 0x22e45cb88a51a32 0x34de684861f0daa 0x22a269cc33709e5) (w 0x2e5c68c8d371792 0x34de30f86c10daa 0x1b0468c8b970c95 0x222269dc61f0daa))) (q (q (w 0x13144148d3117ea 0x21ac45a820d049a 0x229431380350a7a 0x22dc2d58d09172e) (w 0x22e436088bf1a6e 0x34ec28b861f0daa 0x290c08b8b7697eb 0x22b40588a438812)) (q (w 0x2fd44548d2d068e 0x346430f86c11a6e 0x181c27e461f84aa 0xe4c19d4bf5978e) (w 0x34b614582fc9a13 0x50c66184511095 0xd1c1ab80c110d6 0x1b344598a43117e)))) (q (q (q (w 0xd44568ad1193e 0x34de12c861f117a 0xd1c1ab814b0181 0x1854121840716a6) (w 0x34de12c88ad1a6e 0x52c06080250a81 0x964314824316a6 0x2b443728d249a77)) (q (w 0x22a445685cf1a76 0x349627d8d371162 0x1ff4515871f1925 0x16ac32886a10ff2) (w 0x1b9436688bf16c2 0x22d456884c50ad6 0x18fc692853d10d6 0x22b469b88b11a76))) (q (q (w 0x13ec28b85cf006a 0x2bda5b0c61f117a 0x5843168c93854a 0xd465484d91112) (w 0x7ea692c61f117a 0x22ba0fdc5ab0ca2 0x22fc3668b0f081a 0x1ed44ea87d503f6)) (q (w 0x22ac4528d250f62 0x131443585171012 0x18fc29e88b50ad6 0x32ea0fdc61f117a) (w 0x12a433f4b0f84aa 0xd43f6862d161e 0x336c1804cbb8bbe 0x19fc3f987750e6e)))))) (q (q (q (q (q (w 0xab4425812b08a2 0x32645848b0f0112 0x22240b0800f0c5a 0x22ac26b8ca909b2) (w 0x32ea69dc0351012 0x2a2c1db8d3b0f6a 0x17642d685df098a 0x18b45874cbb841a)) (q (w 0x34f62d58cc0961f 0x95432386cb117e 0x145c01a8b0f0c5a 0x25c64c4d3f841a) (w 0x1edc33f4d4182c2 0x8d40b0827b09b2 0x350e31682551932 0x2b2a4f6c62d13d9))) (q (q (w 0x275c3504d4584b6 0x15ac2d589d79a4a 0x1bb4435863b098a 0x91c29f88b71172) (w 0x287c32488b50a2e 0x187c45e88bf0ca2 0x22bc315841f1152 0x22cc6a288290836)) (q (w 0xf743158b2c848f 0x114445888af1096 0x22f445984150836 0x3062596c43f0c3e) (w 0x22bc4548c198c56 0x1b84459841b083e 0xadc58081929a8f 0x83418282fd016e)))) (q (q (q (w 0x1fcc3ba873d10d6 0x18b44e08a570a2e 0xd459686cb117e 0x351c45c861f117a) (w 0x180c26b4b0184aa 0x22d41908b3d0a2e 0x287c1f882b70c92 0x1ed41ee82470c56)) (q (w 0x22c445788a913aa 0x107c25287e70fda 0x22cc52b84150836 0xd436686e5117e) (w 0x10fc12a861f117a 0x229468f8b00848f 0x30cc6014247848e 0x31ac638801f0b56))) (q (q (w 0x93445485d905fa 0x22fc4358cc3041a 0x22ac37286cb114a 0x9546a388b91012) (w 0x1c8c3f9873d0eea 0x22f4123867f0fde 0x202628b80350c3e 0x4c4106824d0609)) (q (w 0x131469288a51603 0x14dc45a886b116e 0x22cc20f88a9143e 0x351c45c85171012) (w 0x1ed43f9877504aa 0x22f4123867f0fda 0x9544ba80350c3e 0x202605889ea848f))))) (q (q (q (q (w 0x107420b88af1162 0x14bc29e83471152 0x91c2b588b5148a 0x351c45c861f117a) (w 0x12944eb424784aa 0x330c262863b0b56 0x14dc2b5886b116e 0x287c32488b50a2e)) (q (w 0x107c45788a90c56 0x22fc45986510836 0x2c3c45286cd0dca 0xd46a388b9048e) (w 0x91e12a861f117a 0x22dc5b081fb1a51 0x22da0fdc8a50a6e 0x32544ea82b7178e))) (q (q (w 0x19d445887e71a8a 0x18ac457844b081a 0x7ec32486130c2a 0x91c4148255006a) (w 0x1b9445986e31172 0x229436688bf0ca2 0x334a4ebc61f117a 0x127c29783710856)) (q (w 0x19242028d3705ae 0x18ac1ee80ad1a8a 0x106420988af1162 0x91c41482551152) (w 0x22cc37188b90d9a 0x15ac45a49eb8dca 0x27ac0fd89d7148a 0x1b8c37288b91166)))) (q (q (q (w 0x95430f88bd114a 0x10120fdc2471052 0x2b44ebc2430d62 0x18ac457840d1162) (w 0x91c41482550c2a 0xc9c2d68d3a93d7 0x1c8c26b8a8b0bb2 0x19fc3f687ef0f6a)) (q (w 0x22dc2b5820d098a 0x14f429b88b510d6 0xd422584191152 0x145c30f88bd161e) (w 0x1ac63588242965b 0x275e05683dd13ad 0x3c32986551561 0x136433b867f070a))) (q (q (w 0x1f4c515899f09ae 0x22dc2b584c51976 0x14f429b88b510d6 0x275c45884131152) (w 0x192428b8b2d115e 0x22ac25186ed13d6 0x20a412a8035114e 0x7ec58782ed048e)) (q (w 0x3e2e7861f117a 0x22d4435856b1a7d 0x22f42cb853d116e 0x350427043858c3e) (w 0x21ac1068b21069e 0x1fb43da85170ca2 0x22f4587803514ae 0x83469e48a78c3e))))))) (q (q (q (q (q (q (w 0x22d4297886b116e 0x22f45878035114e 0x8da01ac5170c3e 0x2224453c09d02de) (w 0xd42b58573116a 0x1b2c45f82471052 0xe14454861f117a 0x7ec00788b30c92)) (q (w 0x142c122403584aa 0x7b4175461f868e 0x102424b8243048a 0x103c45880ad0c3e) (w 0xe144548035115e 0x91c41482550c92 0x22cc36581fb05da 0x14644fb400f801e))) (q (q (w 0x18ec2d58b10806b 0x18b400743858a32 0x22c454788a8801f 0x18ac457840d0832) (w 0x187e29986490c2a 0x9140f6811705d5 0x22c40568d45080a 0x185431588af081a)) (q (w 0xbb4123882904aa 0x1b8445986c903f6 0x22c20fdc00f1172 0x22a41a384131a5e) (w 0x187c0fd86490a7e 0x3c45c86e11166 0x3e12a82471052 0x7ee05686b10811)))) (q (q (q (w 0x91e2b585251641 0x102635781f105d5 0x187e1dc851f14f5 0x27e2357c9d51679) (w 0x26da358c5af0b52 0x194c33b48a9812a 0x7f43f189f91157 0x22ae2b088aa8fc7)) (q (w 0x19d2457c62913e1 0x275e26b88b98c0e 0x90a4f5cb1f0cfd 0x18ac52e49f18212) (w 0x2a3e03e8b1293ef 0x32f2558c255170d 0x1b34323400f801e 0x2c7e366899a9623))) (q (q (w 0xc12596c6e1115d 0x29125b0c20b0266 0x27a453d4c338a5e 0x195433c4cbb8cea) (w 0x50c04d80bc9987 0x18b43658ac699a7 0x349631586489a3f 0x1d1a694c6c90c89)) (q (w 0x16ac5d74d2f933e 0x22405c4d37978e 0x34fe15689b09a77 0x1bda6a0c44513f1) (w 0x2ebc351408f811e 0x351604f89f2975f 0x2d626a3c6e10c85 0x1c450c84bf0856))))) (q (q (q (q (w 0xf341b1802700de 0x130c26b4a198dc2 0x27ce1f089f29a93 0x2c4612f862d1621) (w 0x295a6a5c7f5187d 0x146469b4d4d8f6e 0x194c2b486769a9f 0x354e3158a649aa3)) (q (w 0x29fa6aac6090cf9 0x14b459c4a7f8c6a 0xc444f887849673 0xf26abc2d90626) (w 0x356607780eb0736 0x1f323a6c74d0f21 0x13ca6adc5b709a2 0x1d0437f4d5d8c5e))) (q (q (w 0x1bcc3bc832a9abf 0x330e2248cc29ac3 0x31da594cb291479 0x159433b4c77898e) (w 0x18e469f4d638ca6 0x359614182689a7f 0x310a6b3c25d1445 0x2a4a6b4c6670ce2)) (q (w 0x24844df4a939242 0x303e3198c0e937f 0xeec4ea8b690d49 0x19dc12387e70766) (w 0x2ebc2d485af0c42 0x194431e856b0a4a 0x215642a837a9ad7 0x18846b6c6511669)))) (q (q (q (w 0x1f9c1798ba09adf 0x18ec2d58a571982 0x142c1a34ba18ca2 0x29ec25386a09ae3) (w 0x1f9c4ea85190b56 0x1aea253c7ef0e46 0x1bfa6b9c4910cd6 0x23520cfc789033e)) (q (w 0xa7415488bb057a 0x2eac2e985489aeb 0x174e10388268a93 0xd6a6bbc0af0485) (w 0xdbc1d483ab0676 0x20d45ea88389af3 0x106c208893a97ab 0x24b420a892a9af7))) (q (q (w 0x2f565ea8d7b9af6 0x35f6262851909fd 0x16ac6bfc7e71326 0xebc1d686b69b03) (w 0x35de6bb80589b07 0x35da6c2c2ad0461 0x18ec6c04d7796a6 0x31ea6c3c6751b03)) (q (w 0x1b8c4994c7b8c46 0x1b8c4a64d899192 0x1b8c4b54d8b919a 0x18ec01a4d8d8d9a) (w 0x15ac3288d869b1f 0x131428c84d89b0f 0x364e310856b1b23 0x24da6cac2cd0621)))))) (q (q (q (q (q (w 0x25026cbc8c90db2 0x23426ccc8cb0dc6 0x234a6cdc95f0dc6 0x234a6cec6e10dca) (w 0x36366c688d90d92 0x367e46986d511ad 0x367c37186d912d1 0x15ac6a68d929b3f)) (q (w 0x36861538c2c9a9b 0x368e46482071125 0x369645086c11145 0x369e49b86d51265) (w 0x36a64b486c112d5 0x25326d5c28b1479 0x9d26d6c9510daa 0x21726d7c667053a))) (q (q (w 0xaf45054db18126 0x9ec14e800f17f6 0x36d614d82349b67 0x176a6dbcc971125) (w 0x18846a64db98b4a 0x18842b58cc09a9b 0x36f632b800e9b77 0x353e328856b1a9d)) (q (w 0x1a8a6dfc12b1045 0x370631d82bf0b66 0x340e28c85ab1a05 0xd0c3e689c90805) (w 0x370e4f486749393 0x9044c981731af9 0x353c2ec82b70fa2 0x18ec2d5856b0a32)))) (q (q (q (w 0x371e2b98a569b8b 0x19ee33f85fb0cf5 0x364a33fc07d0485 0x8da6e4c56b1966) (w 0x37360448dcb82c2 0xfda6e7c0830f89 0x1edc33d4cf999f2 0xc8421f84d71ba3)) (q (w 0x19da6e9c3f707ea 0x374456a4dbd9b7a 0x2b526e8c6210896 0x1ef42eb4ad58c4a) (w 0x9ec14d8dbc9bab 0x2cee3368b3a9b7b 0x375e3da87ed1b79 0x9026ecc6510d41))) (q (q (w 0x3ca6edc2450226 0x102a6eec29f019e 0x2fa2205c3e50162 0x1cf40c74ddf93fa) (w 0x378e03e83f49bc3 0x37965a98b7700b1 0x2f7c1b9854b1a71 0x2fa269cc4cd0a1a)) (q (w 0x33626f3c7bf0ff6 0x90266cc4850902 0x146c26c4de9859a 0xf744a14deb898a) (w 0x9344e54ded926a 0x14341908d489397 0x17542a44d4986b6 0x1756494837a8a93))))) (q (q (q (q (w 0x1a426f7c7b70cf9 0xccc1fb4df18b0e 0x37d603980269be7 0x37826fbc1a704ed) (w 0x10ac2504de18032 0x289e36a8a269bf3 0x2cfa55cc2a91571 0x3c45d4b3f853e)) (q (w 0x35a63378d689177 0xdea6fdc92106f5 0x18b45844dfd915a 0x2f0636e8bc09613) (w 0x2ffa3efc6690fbd 0x18a45f74bff8b0e 0x139e31784e697df 0x270264cc62d1931))) (q (q (w 0x98c58f49c18c5a 0x356e29a8d5a9bff 0x2ff26c5cd9d1b15 0x162c0ed4bfd8502) (w 0x2c3e5878ce883b7 0x2972674c62d158d 0x146c56a4e018dc2 0x358e3108d6295ab)) (q (w 0x11023fbc28d0fed 0x93463544418cbe 0x31763118c5c8cbf 0x3402635c6211951) (w 0x18dc64e4ca98c4e 0x286629f8a18993b 0x8da59bc287166d 0xa7c6704d018c6a)))) (q (q (q (w 0x229e31c88a69c07 0x1cba6b0c31b1ac1 0x18846c3472f8c72 0x378e30d8de29b0f) (w 0x33626e4c6211b91 0xe945de4cd9874a 0x32d63108cb4977b 0x77a1d2c3a516d1)) (q (w 0x188412341df8c76 0x2da61d08baa848f 0x3742358c3a70d61 0x14ac517451b8a36) (w 0x2eae3148d38945f 0x27ea69cc6211a85 0x18846e949fb9856 0x15261d085489a87))) (q (q (w 0x144a3f1c2110fc5 0x2e32289c3ab075e 0x184c6f14b8d8c52 0x336618e8cd89ba3) (w 0x28ba676c28b19d9 0x18ec2534a2f82d6 0x337612a8cdc894f 0x374e31a8ccd09e5)) (q (w 0x156a3ebc0d30fad 0x69e0d385810b6e 0x378e2c985811885 0x2b3a4b9c52912e5) (w 0x1d246824e0595b2 0x4d639c81349a0b 0x327a39cc2570485 0x2ff45ed4c9f8c56)))))))) (q (q (q (q (q (q (q (w 0x382604c8db49c0f 0x19ea23ec47d1709 0x1abc3b54b85889e 0xf8439746af987e) (w 0x38362bf86909c17 0x9d22a8c55116fd 0x1d62069c67101a6 0x1d66310857702d6)) (q (w 0x17ba5bfc16f1a7d 0x28ba69fc5f50722 0x1a4a517c625064a 0x2fca707c46f0e96) (w 0xb4c3d04bf38b56 0x3cc035803c8f43 0x1b3c4b3403d81de 0x2332708c96f129e))) (q (q (w 0x2052709c8d90d96 0x19da70ac8210d96 0x228a70bc5f90c02 0x1a4a70cc89f0d96) (w 0x198470dc6910732 0x15ac2704e1d8d82 0x255c29488fe9c3f 0x149c29588fa9c43)) (q (w 0x146443f4e219c42 0x257a711c87d1102 0x255a712c51d0a4e 0x388c71289550a42) (w 0x389620988c29c47 0x298a713c3450a29 0x8344a64e298ca2 0x15ac4b64e2b90f6)))) (q (q (q (w 0x36ea716c95912ce 0x2a4462d4e2f8b56 0x111e2238c0298b7 0x2af2379c6f30e19) (w 0xcf45bc470d84b6 0x264c4ea8385078a 0x389e3868e2696f3 0x387a718c53706c9)) (q (w 0x149c310816d0652 0x2b0656080b89c67 0x24ba5f9cbf31b21 0x28f271ac6230c42) (w 0x38de1458d2d1342 0xa2c311844b1995 0x38ee0b9870c9c73 0x189c36b846f0d25))) (q (q (w 0x70c58489209c7b 0xfac26b41c3838a 0xfae12f8232838b 0x6aa71fc9a114ad) (w 0x6ae02b83770386 0x360a0e1c07f0469 0x2d1a720c6610d86 0x27e25a3c3ab075e)) (q (w 0xb1c4944e43840a 0x195c3288dfd1c8b 0xddc1d6836f075e 0x2fec4864e4786ea) (w 0xa944dc88ad118e 0x23cc56a89090532 0xeb4299853f1232 0x92c3244e498756))))) (q (q (q (q (w 0x22b409582bd05fe 0x18b4156829910aa 0x9ec1ba837706de 0x39245a686e3118e) (w 0x1fb44ea87750f6a 0x188452b87e70fe6 0x82c1804b4d84f6 0x2d941d2811b1c93)) (q (w 0x242419189b9121a 0x1a8c56a84d70b62 0x1dd43da8dc1167a 0x1f9c3f987ed13aa) (w 0x22b446382bd14ae 0x131431d8299054a 0x14cc29f891911e6 0x244437085f50a2e))) (q (q (w 0xeb41d78651169a 0x237440783ab0752 0x12fa191c27b0c42 0xab41528ce902a6) (w 0x15402883a9075a 0x392e20f8832969b 0x95428d899b1211 0x24644798b4d1222)) (q (w 0x1b242fa85330a7e 0x9ec0e383231252 0x378c2ae83a9075e 0x9545e841c786ea) (w 0x360c27d83238c22 0x143228dc9290d92 0x185c1d583af0a66 0x2d3649486c91b06)))) (q (q (q (w 0x146e5a6851b1231 0x18842258a3715a9 0x33a420e8832946f 0x28de51b89110dc2) (w 0x194451b8ab11211 0x9c518451b8a36 0x14fc518c9ed00a2 0x146e2ae851b11e6)) (q (w 0x246451bc5331381 0x2ffc6f181c70a36 0x71e43a891d06ea 0xebc2fa8af10441) (w 0x189c02b80510752 0xddc1b785a30daa 0x70c13b451b89aa 0x2c220e1c667053a))) (q (q (w 0x90213bc4d502e2 0xaa41758ad582fe 0x390412a81c304ee 0x168c313851b0a66) (w 0xddc1b784d5038e 0x6ac48e805700aa 0x15c12a8ad48357 0x71e17581c3968e)) (q (w 0x245413bc5391381 0x2d920d5c91d0356 0x248228dc833029e 0xb3418941ab8356) (w 0xa1442a8dfd0286 0xddc1b7827b051e 0x267c33b4ad586ea 0x2d961548d66969b)))))) (q (q (q (q (q (w 0x18e46164bd18c66 0x27c31c8da097ff 0x9c606782709b07 0x2cc26f1c6391151) (w 0x8d26fec63702de 0x1fc11c4e41853a 0x393e04c8a829c9b 0x8da728c0911505)) (q (w 0x18e45854e5384a6 0x39561288b869617 0x5bc1198299038d 0x884364862900aa) (w 0x17c402b85ed0dc6 0xea41d789210a72 0x95402881ab123a 0x270449041c79242))) (q (q (w 0x39661458cb49caf 0x243272dcce91241 0x106448489b90826 0xeb472d86e11222) (w 0x396e490891d0756 0x934419853f11e6 0x24744908e5710ea 0xabc19186909caf)) (q (w 0xebc36a85f30442 0x247402b80510752 0xc8e490862d0356 0x215272ec9ad1241) (w 0x9ec14682350126 0x18b41ba837706de 0xaf43574e5f9242 0x243414c8485115a)))) (q (q (q (w 0x20cc48489b91562 0x18ec72f8e5b0832 0x396448889291122 0xeb472e86e10d92) (w 0x248472b891d0756 0x246428e84c51c8e 0x1abe0e3891510ea 0x247429f8d251af1)) (q (w 0x31ca6bcc921038e 0x2e24419801f19ea 0x397c48884191212 0x17b40b981f30dc2) (w 0x1abc29985130be2 0xebc6bc88f30a52 0x24540d5891d0752 0x248443a8e57038e))) (q (q (w 0x17b429983228a27 0xebc28989250daa 0x24840d5891d0752 0x391c65a432385da) (w 0x224443a851715aa 0x246426285f30436 0x231c37185ed0a66 0xebc1d481ab0646)) (q (w 0x71c48a8921123a 0x71c6118924838f 0x247419188c70dc6 0x14fc4798e4b1242) (w 0xc8c46386e30bda 0x24841d783a90356 0x339459241c7923a 0x2432289c3ab075a))))) (q (q (q (q (w 0x71c4888513082e 0x1b8c2f6853f11e6 0xea40d58323118e 0x146c48e8921075e) (w 0x231c37181c71222 0x6ae490891d0646 0x6ae0d582551241 0x2d1a0e3c53711e5)) (q (w 0x18b456843238a5e 0x146e0b08aec8a27 0x359c04b840b17a9 0x32f437283ab075a) (w 0x9ec357c62d185a 0x5c41918990923b 0x18b402b8b09185a 0x145c4e7499184be))) (q (q (w 0x6ac19181c31232 0xee40e3850c8387 0x32d465189190986 0x245429386211b8a) (w 0x19ec3f787230386 0xc24153885508a2 0x224410185731322 0xdd41bb836f075e)) (q (w 0x244412f81ab0756 0x1b6449286510dca 0x247465e86cd1252 0x70c15286ae8387) (w 0x243420888328387 0x25c20580911212 0xeac1d68255046a 0xd4447941c78c5a)))) (q (q (q (w 0x13840b98537031e 0x1cf43da85150a1a 0x328c3f987ed0986 0x18847238677196a) (w 0x231c10683ab075e 0x149c0e3827b0386 0x24540b581ab0ade 0x2f2447946af8646)) (q (w 0x24240b48a2f04c2 0x4ac6d9890d1372 0x21540ab89111252 0x1b5c360868b053a) (w 0xdbc35789250562 0x1540288377075a 0x32f42e783ab06ea 0x6ac0e188c7041a))) (q (q (w 0x1461918915038e 0xea41d785371a91 0xea619189150756 0xbac357c0a51625) (w 0x23cc1dc89110d96 0x1ed44e588330752 0x2c843f987ed0eea 0x15ac31086570cee)) (q (w 0xa6442a8925115a 0x14444882ad055e 0xdbc19189150a4e 0xdd402b805506ee) (w 0x70c463820d197a 0x1460e3827b0356 0x1561d683af058d 0xc0466d80891931))))))) (q (q (q (q (q (q (w 0x1764228812b0b5a 0x1dd439b872310aa 0x1fbc1de83b7055a 0x22440b0816d0fe6) (w 0x32d46e486771642 0x244402a88ad0cae 0x188471789290d96 0xddc1b784c50ad6)) (q (w 0x32f4407839f06ea 0x9ec0e188c7041a 0x14448c8521038e 0x103448640558356) (w 0x2745898909015a 0x272c1808833056e 0x2cdc3f987751932 0xab40b788550256))) (q (q (w 0x8341ba837706de 0x9ec0d581c3118e 0x15e02a8915038e 0xee4479853d1461) (w 0x9ec02b88911946 0x14448c8521038e 0x195c02a89150356 0x229c08d847c80af)) (q (w 0x1dd44488301055a 0x9343ff85731066 0x2f6c5f48cc10496 0x1b2c49485ab057a) (w 0x83465e80571222 0x71c13d81c3118e 0x6ac02889190a42 0x22b402a89150ce6)))) (q (q (q (w 0x934453883280af 0x1b2c4948bdb0496 0x70c463820d197a 0x24640e3827b0356) (w 0x1054419432380a2 0xeac1d689b9121a 0x188c48483231222 0x15448a88ad00ae)) (q (w 0xc8c13088a68647 0x188c4848055122a 0xf844f7432380ae 0x9845c48d010753) (w 0x113c2218c088757 0x19ec5628a8b02c2 0x267c3a487231932 0x1db43b787710eaa))) (q (q (w 0x24a4365891118e6 0xeac419824d17b6 0xad42b980dd013e 0x188c48483231122) (w 0x23741cf88ad00ae 0x70c463820d197a 0x246429081c704f6 0x245433981ab00a2)) (q (w 0x1b2c494405780aa 0x176422885ab1222 0x1dc44cf87230cf6 0xeaa191c1ab0eda) (w 0x16ac722439f813a 0x19ec3f787230bb2 0x20cc1cf890908aa 0x22442b983231396))))) (q (q (q (q (w 0x15c14d829910aa 0xdbc1d78055122a 0x32f41ba8377075a 0x9ec0e188c7041a) (w 0x14448c8521038e 0x282c5f440558356 0x22b409582bd00af 0xa7442a89111252)) (q (w 0x249415886d70d82 0x9ec028891900aa 0x70c463820d038e 0x6ac1ba837706de) (w 0x18cc7274051997a 0x6ae6af817a80ab 0x272a0e1c25d1619 0x18e44d841c7851a))) (q (q (w 0xdbe2b986768647 0xbf2028c0511241 0xab47274375841a 0xeae2b8867a86ef) (w 0x3302028c05110e9 0x32ea1d6c2070ae6 0x147c22586230ca2 0x84418243af8772)) (q (w 0x1d04601447d8266 0x1561588054901f 0xfca419c75b0f21 0x10d430e48758666) (w 0x22b63708cbc9123 0x3432463cad919f5 0x14e46a348dd8b4a 0x37c2484c62911e7)))) (q (q (q (w 0x11ac22d8dfb0cc6 0x149c5fc490d973a 0x149c26c49118ade 0x180c2fc8910922b) (w 0xf8e1f187d69223 0x165c30986151929 0x19946fd46158a6e 0x19bc0d347d78cc6)) (q (w 0x10ac6fd41a789a2 0x14d41a189b916aa 0x14dc43849199ab6 0x248620e88f8923b) (w 0x33dc1f849258836 0x117c2388dfa9253 0x2436486889e9323 0x187433786711bf5))) (q (q (w 0xfca4d8c4cd066a 0x1aa420249cf8642 0x27be2c385d48d53 0x1624bbc05112ed) (w 0x144167405980a2 0x33602880cc859f 0x26ca518c05114a1 0x14454a49b380a2)) (q (w 0x28ce0288a3294a3 0x2d4210ac0510429 0x1445a94a8b80a2 0x2b560288b1c952b) (w 0xdea3ecc0510fb1 0x1444f1437b80a2 0x2b660288c6293c7 0x290a54fc051153d)))))) (q (q (q (q (q (w 0x1446f24a4380a2 0x2c960288d76963b 0x2cd2028c0511571 0x354a55cc6010bf2) (w 0x37ac43f4b35887e 0x23f420b893e968f 0x232c31f88d096a3 0x3026334837a96a7)) (q (w 0x24da631c20718e5 0x254264ac9390d82 0x25c265dc6c10d96 0x251a572ccbb15ca) (w 0x1b344a94cbb8c7e 0x32ec4b24cdb8dca 0x257436589489977 0x33de66d8e1299cb))) (q (q (w 0x187251acd571469 0x2d6c6fd4d0d8cda 0x386c22f8dfa96b7 0x2d626a3c6310d26) (w 0x37ea6a4c21f07a2 0xcd41bd4d5783b6 0xdea6bbcd271abf 0x16541bd4d7988ca)) (q (w 0xdea6f5c5831bcb 0x19a43e34e1388e2 0x1b1c3308a349c5f 0x35e622c8d78946b) (w 0x20f238bc7170655 0x24fa722c8450c76 0x32ee65d863b0c7a 0x142e5af850b0e19)))) (q (q (q (w 0x391e46c863d1195 0x22ea285c50b1a49 0x32fc33b4e4b857a 0x395e0128058997f) (w 0x396e495841311e9 0x3976206841911ed 0x189c67e4e5b9cb6 0x397e3e38d5e99fb)) (q (w 0x357a0abc04f02ad 0x37ea730c6690cd6 0x1e42f74e6388ca 0x67a733c5ed1ccb) (w 0x99c06480c70df2 0x67e300860504d2 0x39a644b858706f5 0x2ae2150c2a10d21))) (q (q (w 0x25324ddc12b1376 0x37ea55cc6c90d96 0x37ea735c58b0afa 0x39b644f85930b02) (w 0x258a737c0ad14a5 0x2502738c9710c76 0x162739c96b0c7a 0x338273ac14b0276)) (q (w 0x126c35f4e778cda 0x87c2fb4e798cd6 0x16162c2878e9cf7 0x21a0d5c0150355) (w 0x306c4b74e7d819e 0x232c12688789837 0x341e2998d069cff 0x3a06433863d10b1))))) (q (q (q (q (w 0x24ae49c863d1255 0x348a533c09f14cd 0x1aa40434e838cc6 0x1bb2354c3e50162) (w 0x3a164e086470a66 0x3aa743c2550c5a 0x3340a08037019e 0x30d43fa8bfa819b)) (q (w 0x189c5d340eb857a 0x2eae2978baa974f 0x1382744c05b00b1 0x18b45f54e8b8f6e) (w 0x18440664beb84a6 0xa04541889f1176 0x25b404c827b0516 0xa405d40cd80aa))) (q (q (w 0x2fea05dc04d0216 0x227c45d81ff1416 0x9ec6ba82af053a 0x39063198e409507) (w 0x3a3608f81290dfd 0x682747c20b1805 0xa7472841a198de 0x79c0bf4c6f8c66)) (q (w 0x3a46124827303cf 0xa82031c0630269 0x189c51342a18cce 0x25347158bda944f) (w 0x2b45038cd09d27 0x3a563128958940f 0x33614680cd10c5 0x3942586c6391619)))) (q (q (q (w 0x24464c4e978c5a 0x28260528a089d33 0x1a8c6e085b11779 0x42c0ab82ea9d37) (w 0x37ce31a8df282af 0x2fc05e806f1465 0x282274ec0ad00df 0x10344a14e9f89f6)) (q (w 0x3a8e1298e9e9d43 0x8ce319829d0465 0x3a96262851d18d5 0x154541812b10c5) (w 0x3a9e05280bc9507 0x3aa60ff83010236 0x18e4755c3331475 0xbfc74783049d5b))) (q (q (w 0x2282747cc711d1a 0x18e44db4eaf8532 0x3ace0488e9c9d63 0x103449a4eb584a6) (w 0x17b275bceb51286 0x25641d889670a5a 0x12b42d2855d0ae6 0x1eb46ec867b147a)) (w 0x1db43b989d5133e 0xdd98ed6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760000004),(2,89464347826477860678582277),(4,9887797121270665052173),(7,16711630906),(16,9740205143287027277828),(17,9740205152083120300036),(26,108203546859990918712041510),(30,66498447197157976588894356),(37,14942214005766452543494),(40,77380587606848380014993601),(42,16979828889),(43,2576145825244878850845877811413024),(44,11678236816),(49,1947304454500553425822304320954374),(51,129660245848911147956273160),(55,101165338640532),(71,118780098020886115820675078),(81,25994783020972103023329286),(85,1013428126947205273),(89,9371954915622180765894),(93,60453338465717368663490708),(102,1116976828616548413),(105,986392784616775837),(117,38386973832963681618952221),(120,8117414157133615898764),(126,14093884496544901898271),(142,703177749821822150881258446868),(151,129661463554701342867070988),(154,1947304454500553425822304321011718),(170,1008911880453062808),(171,76775054551670118772121756),(172,77380587624864428395823292),(175,124825206662251983023669283),(178,119989614136314952796913668),(180,8117522257818525302908),(188,1324083581899038754),(189,1324114368627269666),(207,28683296633139009825909550060605538817114374193156),(208,2150128550537476016981492537360390),(211,1085496718316232877),(213,30830486299435568262791184),(214,14093884494344469569567),(225,1098995420020310169),(226,63145550647124290296576146541139214421),(227,96718677764131256136867865),(231,111225861386506195044180016),(237,9003096601389707141321),(239,314473646385435442063478226985),(242,633902075796053851399440351440),(243,15436439719),(253,9482774990002478055577),(256,742796666782169733297973993489),(266,132503030833310),(270,9445818464105129156753),(273,107598678099292685909925924),(281,139100771778724),(291,309521886228262383120697229360),(312,855787295844155549),(315,16712081637),(336,9445872510601272975533),(345,139104932864184),(353,14093884494345543311407),(355,140203706269883),(359,106115691405456),(360,138001259675772),(401,117110606168221),(405,11953868503918762827780),(406,2150183033198643116711202311913476),(416,179226167279687),(418,14362935495),(419,15436677319),(420,15436792007),(438,2150173131189928875084353894891550),(439,114852565098911132782395437),(442,96718234826099057001693225),(443,134152029708441),(445,15705260236),(450,13208440776058035019846),(453,129661279064764051601522700),(455,9445818464106203160752),(458,73753035317191154599526564),(463,136904567333017),(466,2576128491667288936085706539925510),(468,9187528013328910950548),(469,14020088508101262155836),(470,2576175539736601717348068097490989),(471,314474553079800153035560886345),(479,12396644407632368042000),(480,12396716465226405969936),(481,12396716473473078722576),(482,14093884496544566927454),(490,1008921229187940496),(491,1080978823225868432),(497,8191345281056015605917),(501,1121530460587393188),(505,120960574849172),(509,14020088509751603241019),(516,9482702919763586662558),(517,14899929286),(532,124826092304153396034289690),(544,124826276785104381853261853),(547,21103563432003405450316180622955118598),(574,96718234970215894344990737),(582,12913153249393756520478),(590,1008928926708973726),(591,1144037465621479582),(592,1144036915530088606),(595,943348697831747054072993980513),(627,1139539913710731452),(628,619043772567286324618297909396),(635,8560320691627378376852),(642,136902620389448),(645,9187518998433074970777),(649,17181909185),(653,3346855095777955409303014878740488),(676,37726371512884956802973384372658518878577282498566),(680,1067482317055295675),(706,71032841529075849917472932),(715,1121530463137636536),(730,13503584176538450182190),(740,1080995317913796782),(741,1144046262788374702),(742,1144045712696983726),(745,6346364570626215518232),(746,1144042962843959422),(773,309517654655852345188011106340),(778,628948804444721800369120288952),(783,111225861386506744732852297),(805,76775977105069128902246584),(806,1139547610493231288),(812,2576170576490284032236265043787782),(815,11806208974137992618001),(829,1711436585126035516),(831,12752191637),(832,134153372106909),(835,16711688349),(836,136352864313369),(842,1153060608667254972),(844,3449173),(851,1720444884026638398),(852,139653010874516),(855,16711663769),(856,2576145827663652890332513010057222),(887,1135030259721871385),(889,1193490187418648580),(890,27038940060053916451888348754959870716608491257862),(891,1769950939722072068),(892,1787965338231554052),(893,12961311711839647129479853341648404484),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089787958356128956422),(897,12752191643),(898,3481897),(899,3514709),(900,3547417),(901,1099004215777755309),(902,136903627423897),(903,3252489),(904,3350793),(906,3219725),(907,9924726655810712150020),(908,3350797),(909,14351918195407746891782),(910,14462598659850004201478),(911,3481959),(912,14794640053176776130566),(913,3481969),(914,32702415028987189600061777988242621852080230498310),(915,3547437),(916,96716463916148333211934761),(918,3449113),(919,14765695186),(921,3416349),(923,3547421),(924,106115624018070),(926,3547433),(928,3252519),(930,3350823),(932,3449129),(933,139105066270805),(934,2761031),(935,3219755),(936,262463237744553761434945765380),(937,3350827),(938,3416365),(939,2535558722512516134796365530431500),(940,309521885785355860172880551948),(941,3187055),(942,3252537),(943,3350841),(944,3383611),(945,3350845),(947,3350847),(948,8032775075259130370905942308388893),(954,3547457),(955,14499618272979467206722),(957,3252549),(959,3252551),(960,3252569),(962,131403519107230),(963,1080989263283986472),(964,14610298737421724516418),(965,96716463925155532466659369),(966,15053020595190753755202),(967,8707894651364685938852),(972,3416405),(973,134153036562589),(974,9003074085041039229101),(976,1148524020469555370),(977,140200350539946),(980,9003078578194030895252),(982,3514721),(983,1031445275242807497),(985,126035128867289459990167588),(986,3449189),(987,3121509),(990,111527760786504077349240902),(991,3449191),(992,72845197015620544632070284),(994,140200283291802),(995,1126029114828562642),(998,8781695141208057897161),(1003,139105067270348),(1004,8043699254927570722989),(1007,1148547663124029610),(1008,114852565098911132782731324),(1009,34712057841093647893649775689919039503274707501062),(1010,138003474981012),(1012,14056711752231344865328),(1013,140754200338633),(1018,3137857),(1019,85838345315541998721253396),(1028,14430150854),(1031,89162965020890133151481862),(1049,3006801),(1066,1053962173263609884),(1082,1031445275242733716),(1096,1099002568859410642),(1107,1031441425005650073),(1108,134155184283805),(1109,14020088509751939129404),(1110,16712081633),(1111,1153058409979617464),(1116,14020088509751603519580),(1117,1523770),(1123,107900798693564821878898713),(1134,11843886117762129264688),(1145,1121530463808954593),(1156,136905372770529),(1158,77380587624864427321819180),(1160,13134617770966043172905),(1162,881448370989410184924271812644),(1164,74962293187203561223266505),(1166,1121524415822626856),(1168,1008916274136915993),(1170,123158724780057),(1172,5192923331761572794913564581839048),(1173,1144031967324332116),(1209,732891031327367254858969456648),(1210,16712007864),(1211,123706736386205),(1212,14020088509751603200059),(1213,1135036313546424476),(1214,9445872513900345131201),(1215,262470492037476332791580901380),(1216,14093884491596093202491),(1217,1126034062429577429),(1218,17181909224),(1219,3481957),(1220,25942680003081725013854013281011702741382419578886),(1221,2629929),(1222,1099003665753407636),(1223,12349390997),(1224,1139547060871864533),(1225,3383655),(1226,12349391001),(1227,1360025),(1228,77380144799411771899379857),(1229,140754200207544),(1230,140754200207513),(1231,3416445),(1232,3121473),(1233,11843372712352948125756),(1234,2535603287145631800695834573996057),(1235,2924865),(1236,14056711752231344865312),(1237,584378427639960483573290868876),(1238,17181909176),(1239,1085495068914892973),(1240,614092012483972312210186215611),(1241,123706736386201),(1242,114852565098911130903347229),(1243,134155184283796),(1244,122060220833990),(1245,309520978943439721207267983389),(1246,1126034062429610197),(1247,1139547061073256666),(1248,2040040),(1249,1153058409308528824),(1250,1139544861311647931),(1251,122060220833942),(1252,63475342889754390510394874568748515446),(1253,96718234826097956214775833),(1254,137455329886421),(1255,120960574455877),(1256,134154714316984),(1257,111225344864159682825420845),(1258,3383679),(1259,7708197100478817945883887130083396),(1260,1139544861244563609),(1261,12752191641),(1262,118211594469529),(1263,139101174431892),(1264,3137905),(1265,1153054008711544992),(1266,12349284415),(1267,1126004373065261205),(1268,3121521),(1269,2535588436701712380475322606780464),(1270,16712007833),(1271,76776124665503221772820606),(1272,104465953988767),(1273,1099002018432000148),(1274,15975173134797358104608),(1275,1153058409979486409),(1276,2150158270771006118235229424582662),(1277,500914421643819640010762882085025894088710),(1278,3137917),(1279,136905573761172),(1280,137455329886357),(1281,134152767963289),(1282,136904634065046),(1283,126458267107481),(1284,15436546201),(1285,14130498728526183006240),(1286,140754200355045),(1287,17181909236),(1288,12416393256),(1289,1157541660923265108),(1290,16442687572),(1291,117108324352148),(1292,9187564039926101622936),(1293,2629917),(1294,125907034898605),(1295,136904567234744),(1296,9445872513899338105005),(1297,134153036562585),(1298,14295449750),(1299,9335178538109248176301),(1300,1135009364772757533),(1301,3416421),(1302,3023205),(1303,34155881083312061513310249),(1304,9224218816399864447120),(1305,101165875511440),(1306,1148557006153941176),(1307,16712081639),(1308,14020088509750529458235),(1309,134154714382484),(1310,14020097521898190503981),(1311,1040449725517078678),(1312,1153058410181042407),(1313,9371954913971772260502),(1314,136904768790712),(1315,9445881522748867313884),(1316,139100570362020),(1317,9445872513900344877253),(1318,633893310308972270357711093904),(1319,9003074085041173471428),(1320,132504104607902),(1321,106115422945430),(1322,14056991008397483294782),(1323,14020097521899197530172),(1324,139105067114622),(1325,11806776430441095626784),(1326,1153058410181042377),(1327,140200283406486),(1328,16645005436),(1329,14093884496543493054526),(1330,1098999269787607188),(1331,139102651064477),(1332,138003609215126),(1333,9445881521098324631742),(1334,9408979025751650787518),(1335,1139544858492641428),(1336,9297996750854388424749),(1337,77078356178970719337283772),(1338,1126003273486426285),(1339,1126004372998037658),(1340,959369535504433300),(1341,111225861386506744800010320),(1342,12544348970109400285204),(1343,8707908163813708046537),(1344,1711436584052031539),(1345,5132063705110748418363272997642281),(1346,1720444882952634419),(1347,94905362591999278646181930),(1348,111225344855152483302244369),(1349,17114325136),(1350,115457101755155197662519358),(1351,16711663765),(1352,14352044320389790793794),(1353,1139547061341757658),(1354,12953575568),(1355,1153060609606779073),(1356,9003002017000365596873),(1357,9003096604688644874436),(1358,1098999270056042692),(1359,127006546272400),(1360,123709756727494),(1361,1085496718383702214),(1362,9408979020804519690448),(1363,136354474926105),(1364,1040457422299799716),(1365,1139531116543770772),(1366,1098999269653364932),(1367,9003042553245503996109),(1368,16711852220),(1369,311984466277949301900057903110),(1370,1098984424501346468),(1371,20771662175345689708212642910390583321),(1372,1157565308677783648),(1373,7708197100478817945883887129821220),(1374,118209849376921),(1375,63145550647122476612680803369643114532),(1376,97018363203539180187713544),(1377,128655344099495),(1378,732891937394506636878170759173),(1379,140754200461465),(1380,628949711471186451461989466296),(1381,118210252177561),(1382,881447463962981562626609618985),(1383,107598567396306945705582628),(1384,140754200461505),(1385,139104933019841),(1386,106114751766686),(1387,990895282853224588),(1388,64986884103286065670234272),(1389,1157564759191330942),(1390,96716463925155532466528281),(1391,14429913254),(1392,1143983578947199001),(1393,2109531549725297279084583215955976),(1394,1157562001888608352),(1395,12349251647),(1396,828750302635262088),(1397,125906699264148),(1398,2109531549120834369277268628602888),(1399,134153036562583),(1400,1153058410180968641),(1401,1139547611298857153),(1402,1139547611298537656),(1403,134153372139684),(1404,15436546197),(1405,71334187369105191335133341),(1406,14057144099444974125104),(1407,1947311891813782304172406491709446),(1408,96718234970215894344867865),(1409,12348547111),(1410,136905573761177),(1411,1153058410180960457),(1412,16711647396),(1413,117110606332061),(1414,117110606332057),(1415,1121501872814792765),(1416,17114800321),(1417,16711663766),(1418,139647976980564),(1419,16846127317),(1420,16980598910),(1421,14020088513050473963580),(1422,968380035106193552),(1423,1148554808472903864),(1424,2535603292889062655211325952065584),(1425,886400735277397600362400391203),(1426,106115221536912),(1427,1121528813467541688),(1428,21104030021520729889866434026722926628),(1429,1013427027301343380),(1430,1121528813736173752),(1431,139104932921537),(1432,1098981125026775188),(1433,13423091849),(1434,1121514519010639965),(1435,14020088509750864994333),(1436,1148550411634647238),(1437,140754603065531),(1438,14093884498194169839678),(1439,8117409660681015500948),(1440,16040427691),(1441,1144045712361414830),(1442,138548465336348),(1443,881482825485949666296330518564),(1444,111225344855152483302449200),(1445,1080989263283986477),(1446,15385147574505182167100),(1447,968375085693083784),(1448,1035945575461994521),(1449,1035945574925262912),(1450,1044956623343788230),(1451,121510733471942),(1452,77380144830936419401334960),(1453,5192928282917156301120313385943213),(1454,9298154428528259072029),(1455,118211795796121),(1456,96717644530287598515855377),(1457,14020097521899197399100),(1458,139104597057689),(1459,881448370804924729788667174985),(1460,2292174757820739162940200003551238),(1461,1058450378654703789),(1462,1058450378587480221),(1463,122060220711065),(1464,9408965508355698909374),(1465,8154384221869138354346),(1466,1153061707172241598),(1467,118210252177567),(1468,1022603459960732928573298237541),(1469,8892344075504718520480),(1470,120406859235476),(1471,125908376985757),(1472,9445818456959444811977),(1473,14429962424),(1474,14020088505352818630716),(1475,14295728312),(1476,136904768659609),(1477,837764099160416317),(1478,9187519006129589387428),(1479,111225344855152482161532973),(1480,1121528261026644032),(1481,10957874945921974403120),(1482,111225344855152482161369129),(1483,16980582593),(1484,12961311744027297408778765592730583044),(1485,2109531549725297279084583350206496),(1486,77380587624864426986274989),(1487,1008916273398611993),(1488,21104030021522241194728418450864570425),(1489,1144037459110830105),(1490,9445854496203099398328),(1491,1139547611097522360),(1492,122060220317767),(1493,628948804444721803117698023622),(1494,9187528014428489039944),(1495,2576168112700828914875934930616368),(1496,107598567364772951415431204),(1497,1053962173263904832),(1498,1157564209166270528),(1499,732891937394475107832152924165),(1500,614090199095229380560543359017),(1501,732894658104826098746225098777),(1502,2576128492272046993798200480104454),(1503,9445872508950931800237),(1504,1139543211641413805),(1505,9187550532427432140966),(1506,83572883161112),(1507,14093884496544566927422),(1508,628948804444721800368180691128),(1509,900803494868066328),(1510,1008892082800304153),(1511,137455329886423),(1512,16980123801),(1513,11678310503),(1514,123159665344664),(1515,17181942009),(1516,2576168111189302502788899319250992),(1517,314470925933212749247818432560),(1518,13577880128860883583024),(1519,76775645036654204836135110),(1520,15503909065),(1521,16711868606),(1522,1035951066443325465),(1523,136904634204310),(1524,14093884491596093177915),(1525,1139547610224468116),(1526,134152767832125),(1527,1121526065091354788),(1528,14093884482798926413883),(1529,2576153255909015721329265832493092),(1530,63477898215840277688793395428265082942),(1531,1080987063388119065),(1532,881448370804924729788666847273),(1533,14093884482798926438459),(1534,1135043999657599035),(1535,117110941909140),(1536,12433582936723997425730),(1537,119688341966159519812812806),(1538,1445725306757038142),(1539,1135017065582338073),(1540,140204578652364),(1541,954873078675570713),(1542,623997044435154209862859792409),(1543,1153060609606779037),(1544,96718751334931471333040153),(1545,136353803837465),(1546,136905574195393),(1547,144296506903552030783294527347498240049158),(1548,1121528812662235320),(1549,139654621479031),(1550,9999548444),(1551,123151006892057),(1552,1720444884832141391),(1553,140754468937912),(1554,128657491853352),(1555,96716463916148333211803673),(1556,139100904849436),(1557,1657386792259280944),(1558,134153372139668),(1559,96718751334931471333171241),(1560,1008897032951955500),(1561,136904701681848),(1562,96717644530288698228932637),(1563,49186263632001558428172425497808338985),(1564,107598678076773038303813667),(1565,864785694038827049),(1566,77380144799411771899748512),(1567,96717644530288698296041497),(1568,134155787935901),(1569,1135035763589218428),(1570,125906699264157),(1571,14462814868371346866222),(1572,12752044187),(1573,402943173672859391873485260999282112274449),(1574,89464347826477860678557704),(1575,732891939054749633958316810245),(1576,774681262677172264),(1577,12953567382),(1578,564532698138107373520033136656),(1579,9003074084491283210404),(1580,1657386792527921231),(1581,2150173129678439523142843855552528),(1582,14020088513050473832525),(1583,123155302318108),(1584,106115556016156),(1585,792315780876008606474164346905),(1586,9482653343878499565664),(1587,1008910226822627356),(1588,1080967821934297116),(1589,107599010100150317097525289),(1590,83573017853976),(1591,16980074649),(1592,96718751334932021089001513),(1593,96717644530287598515912729),(1594,792310943992116007042155880473),(1595,250093812170447533426222350340),(1596,1153061708514549982),(1597,1711436583582261277),(1598,66497856833787026402869393),(1599,107598678072269438676475945),(1600,126453837250588),(1601,170161456540431890089677970721919457370137),(1602,144294678971621859886364232303472342573062),(1603,137455329886427),(1604,309519165702428369790238531609),(1605,2535603292888287698281255307444256),(1606,309519165554800374005033672729),(1607,136905573761181),(1608,16711647389),(1609,134153372016804),(1610,9482747966750614061140),(1611,16711524509),(1612,16711450772),(1613,1148554809546907849),(1614,8449455563655063371804),(1615,136904298897601),(1616,16711983305),(1617,2535603292889062637183731960750121),(1618,9003020017653234008092),(1619,1121519458960375836),(1620,139104932831380),(1621,9445818439364708245664),(1622,136904567005341),(1623,2535603292889062664220725840838716),(1624,14093884496544365551703),(1625,13171538285660035973180),(1626,309521885896220999688657412137),(1627,134152768037021),(1628,136901547106461),(1629,139653413519479),(1630,2097401),(1631,2535603292889062664220725840674864),(1632,2576175539736601717350269737992240),(1633,14020088509750462349341),(1634,9445881521098995515567),(1635,869298644414054428),(1636,8117414166479666126993),(1637,2535588435189964634488698168541216),(1638,124808865546388),(1639,1148541614467752134),(1640,11141324950),(1641,7859182271293958594710),(1642,8892375602350102446216),(1643,76171514163677233965932569),(1644,38387305919409498479984711),(1645,1157562006384918624),(1646,338946162871772388257549729718718932844576),(1647,1121530463808921799),(1648,1126004373065261213),(1649,128654404575399),(1650,9482747975546706886752),(1651,1121501870868135980),(1652,17181909145),(1653,11843372712352948256828),(1654,309521886338996882511407456288),(1655,3023169),(1656,134152767963197),(1657,96717644530288698296041503),(1658,97020134199069293020495880),(1659,1157562001888378944),(1660,9003038045797384519828),(1661,89464679944441726964629529),(1662,140204713124024),(1663,9335174031759499567288),(1664,1031441425005576340),(1665,2576168111189487141387865214869552),(1666,89765140462371964467937312),(1667,139104932995303),(1668,125359158362309),(1669,16711991449),(1670,1148552060566388923),(1671,837753100084879418),(1672,84630378541953475510697992),(1673,1144036915530088609),(1674,140754200436965),(1675,139104932995301),(1676,16980582625),(1677,9445872510601273368764),(1678,886400735498763035597200875593),(1679,140204444491929),(1680,17181909205),(1681,1126034063033688274),(1682,136904768659640),(1683,1098999269787607236),(1684,9408961008055680303288),(1685,1022595903215089106313739559010),(1686,96718677547956825762431021),(1687,3121449),(1688,1139544858492772505),(1689,14093884494345342271579),(1690,1582216129874555527191914881269764),(1691,314473646385435442613838135344),(1692,616538874431617582547755352156),(1693,84630304754977180672507912),(1694,2576175539736601708340871392886832),(1695,9445818464106941358256),(1696,170158797617887948390144828080598986915846),(1697,40545774544665063296724337208698093628),(1698,1099002018432434333),(1699,77380587633873826204000444),(1700,633898146455031147735266369681),(1701,115758226189219107797663769),(1702,38388006967746293205008420),(1703,38388006967746293205024816),(1704,14020088509751536091181),(1705,1121517267924459668),(1706,114852565071885135562563644),(1707,614092012852929720479681036489),(1708,56825859922511189674983568),(1709,1085496718316462281),(1710,9335115478367811158212),(1711,1053968221517553861),(1712,25390246441303525124259844),(1713,1711436585059000380),(1714,777463219196379063835288641562),(1715,134153372139673),(1716,138002401026172),(1717,1416267480067549217976298903756539765817999366),(1718,114852638899398225428971549),(1719,114852638899389979091763229),(1720,128106528039079),(1721,1153061707440677054),(1722,1139547057851195455),(1723,73753109104164151305625813),(1724,128657961754837),(1725,123159665344537),(1726,108203214796077944535818278),(1727,115154538258862062290378790),(1728,14056991003448674394150),(1729,14295769245),(1730,828757450199113876),(1731,38388006967746293205270566),(1732,9482747966749674209344),(1733,1157562000948854848),(1734,1157562001888510016),(1735,13208440776058035019814),(1736,107598678099293235598630948),(1737,13134644792563942072356),(1738,9445602263834016809136),(1739,9482747966750479515712),(1740,9482747967849185853504),(1741,9482747976645279006784),(1742,1157562008532287552),(1743,1157562001754292288),(1744,134153371885716),(1745,7822284272946888998961),(1746,9482747944760381505580),(1747,9482747966750479745108),(1748,9482747982143776850032),(1749,14020097521898190544941),(1750,9482747973347549511776),(1751,139100973129882),(1752,125354325606428),(1753,5132066180989867623318502043418656),(1754,1098981125764915348),(1755,1121512865984577580),(1756,13577880060690826919984),(1757,314474553079809160784839671856),(1758,114857140193205128579154028),(1759,5756068751471416713240),(1760,14093884496543895527471),(1761,13614260143429065211996),(1762,55615273738279747003916336),(1763,114852638899398226502713389),(1764,37783433377474536360345636),(1765,134152767832101),(1766,134152766922773),(1767,140200283291799),(1768,124809335447703),(1769,8707908163812835491988),(1770,2393604140929220610521119094079558),(1771,107905816730421010824593516),(1772,29324231431935143736348329070281294354132108681248),(1773,12349391007),(1774,8117409660680814100620),(1775,14056991003448674074683),(1776,130871274849560556856459300),(1777,14765695133),(1778,1139541013557977306),(1779,13245334264205453803579),(1780,106115422945446),(1781,139104127590618),(1782,136353602519124),(1783,107901241636127014692552764),(1784,77380587633871627247648941),(1785,1031441426750709908),(1786,14026997897),(1787,9224430486133851660442),(1788,1144036915731415198),(1789,136355147104460),(1790,125906632155284),(1791,1148554808472903833),(1792,1121530463808921801),(1793,1126004372998037661),(1794,89766911556991165378666532),(1795,5111783752647349267043241450471472),(1796,1098981125764915353),(1797,1802453),(1798,77380587633871627650687164),(1799,633901773675229847294701453397),(1800,1157561452132696160),(1801,1139539363418030293),(1802,1157562001888378887),(1803,1711436585864364092),(1804,1157548810836099116),(1805,9445872513900344877244),(1806,9408979025203169960124),(1807,881451091183207301929778053156),(1808,1080989268317118505),(1809,131956832239721),(1810,900825485100638272),(1811,75264413961645524031684761),(1812,14093884498192760496190),(1813,1080987062314213425),(1814,1135043461647204461),(1815,1148547112965415122),(1816,9187518994583979065480),(1817,107599010140682712871411717),(1818,125358553669749),(1819,314474552636884617939814580269),(1820,2535568624824531810044838058237984),(1821,136903627317287),(1822,9335178538108174434461),(1823,11843381721201470439484),(1824,139100771778708),(1825,144294678971646624732516993322805295824902),(1826,1144040759390822424),(1827,1144031965982154816),(1828,96716463925156081215733777),(1829,102263104741439),(1830,134153036398747),(1831,134153036341401),(1832,16376103065),(1833,134151425695892),(1834,14295769276),(1835,905319193217540233),(1836,309521885896220999688992956457),(1837,117661972889697),(1838,117661166739541),(1839,9224403481030506987717),(1840,1148555909058437317),(1841,9150639026582633267413),(1842,77380144857966264442298513),(1843,9445818464107210014865),(1844,76473302856242410617045036),(1845,1117025214645706970),(1846,1117025214645616684),(1847,968380035307602073),(1848,1144052859253260407),(1849,1144046261109710960),(1850,106114550341785),(1851,1148522371202113693),(1852,1148548761561784510),(1853,77380144848956864553558161),(1854,945858736622321812),(1855,963875879145381913),(1856,1144031963566235676),(1857,1139544861915799762),(1858,628949711471186455311823667384),(1859,9372081033455251226816),(1860,11678236689),(1861,115154464449364470645948452),(1862,119686534126683053747314694),(1863,65803276476886850673590164046534123526),(1864,9224407969235293659286),(1865,4868332940401195986535457963335736),(1866,136354743623765),(1867,16711647385),(1868,16711450777),(1869,34894767854672817126366638836999545505940800405510),(1870,118209849270420),(1871,12349284455),(1872,136353803935829),(1873,1253479),(1874,13134644787066249257001),(1875,101165808427156),(1876,6490826681349864684877731915472937),(1877,1099004217455616148),(1878,125908377215124),(1879,1135011022496563244),(1880,14765695124),(1881,14429913241),(1882,1761433),(1883,136353670176865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fc6ec89e50601 0x218c44f812b08a2 0x9ec2428e090532 0x18e411a8a8312da) (w 0x3ad44a18253013a 0x218c6b789589bb3 0x3aa444f82ad114e 0x1ffc3fc8775133e)) (q (w 0x376445d82bd17e2 0x9ec54186eb12da 0x3adc04e8639046a 0x220c1298eb51286) (w 0x253c46a8ea312c2 0x229e0568a428dd7 0x8345ed4a8384b6 0x1504314864697e3))) (q (q (w 0x8346e24d6f8dda 0x24fc5f889409bb3 0x35f45818a8c9d53 0x3ae62d5899313aa) (w 0x834095827f1415 0x24fc4a088591302 0x32745844a0b857a 0xd1c5418e5a9d77)) (q (w 0x30cc0488bea9d7b 0x2fae375825b1d7a 0x2c4c1ab81570181 0x270412d80ad1506) (w 0x282e505887882af 0x369a75ec40d10ad 0xc042068877041a 0x1dd475e812b04fe)))) (q (q (q (w 0x55c5058a630ffe 0x197415e8beb0a6e 0x19cc4e08c6f001e 0x18b432386d500aa) (w 0x26da505c6eb04b6 0x26de316809d1952 0x232a531c4191185 0x298c0ab8beb881a)) (q (w 0x26dc6378a0b1192 0x33e20abc6eb00aa 0x369e04e8a0b87c2 0x14fc1a38a831cb6) (w 0x55c74386ed0a72 0x96c31689c10c8e 0x103c49d41578dd6 0x23e41a38a831cb7))) (q (q (w 0x35f40bb871a9d7b 0x14f41df89490f22 0x47c1c08ebd0696 0x1c8c18085dd0252) (w 0x1ffc3fe87750e3e 0x252c2d589811a6e 0x83428b8815121e 0x1c6e13f82bd0cba)) (q (w 0x14dc75a8e5b11f1 0x24b463788b30e36 0x36b402a89b710b6 0x19cc31386470c92) (w 0x233443d86eb04b6 0x369c496471b82ae 0x14e4541893b081e 0x2b246b788f9068e))))) (q (q (q (q (w 0x1c6c31689c11d0e 0x55e375825b02ae 0x1bae04880a5017d 0x1c6e0528a330179) (w 0x1baa3c8c15712dd 0x2a0a6b7c79104b6 0x10644a389050686 0xd1a6d3c953081a)) (q (w 0x10344a34dad86ae 0x1e444e08dad1506 0x35bc0ab89531272 0x55c49c87911b4e) (w 0x26dc5648a0a8f23 0x27431c896f073e 0x55e3c8815704a6 0x24d23c8c3e51cf9))) (q (q (w 0xca426e4a839d2a 0x13b627686908653 0xe9209ac0650269 0x7fc6964d6f864e) (w 0x396e29189009b4f 0x39f63288c5d0d61 0x2d8a74ac7751b4d 0x188c75ec28d1352)) (q (w 0x7fc14482fc9d7f 0xca60b683289d83 0x36d25d4cba90a01 0x36d604c82610c5a) (w 0x3b0e0678df706f5 0x3b1604c82610179 0x8d2763c53713d9 0x29ba764c09904c2)))) (q (q (q (w 0xc0a537c09904c2 0x301610685ab180a 0x196635886590d45 0x30d661a87f517d1) (w 0x3b2e45082811111 0x22f66d38c2f1179 0x3af609584511d79 0x29ba766c53d14fd)) (q (w 0x1f9c33c4a6f8c56 0x136c2fe84e09d9f 0xdea768ca2b09b7 0xee45c74ed38afe) (w 0x349a5c7c5250ade 0x163c7694ed58672 0x264c4ea8bf49da7 0x58426d4bf58b56))) (q (q (w 0x2fb404c88669daf 0x2646c24ed9851a 0x3b6e1568a229b0b 0x1ac276ec59b0d2d) (w 0x1dec1954edf890e 0x3afe22a8ebe9dc3 0x390a771c85b179a 0x3b7c3524e439aa2)) (q (w 0x1c443cb4edf8d46 0x3b9e2ca86969dcb 0xbf2774c1d909fd 0x174e13d82af0ba6) (w 0x27fa775c1571081 0x80476f4eed8c66 0x1f40958cdc9ddf 0x16ac26280931046)))))) (q (q (q (q (q (w 0x20e41158bc9107a 0x149c10685cf02ae 0x1db42b78ed09793 0x27fc15785d3104e) (w 0x209441d85270c66 0x11043aa8eee99bb 0x1db42b7865d13aa 0x208c413800f0ed6)) (q (w 0xac4157829d0ba6 0x33741938eed04f6 0x209441c8801105a 0x30d400745d39076) (w 0xac414e883d1046 0x2f2458482550c2a 0x2094650883b0ba6 0x20e45ea8419105e))) (q (q (w 0x174e77585cf02ae 0x954589807d1c81 0x2f2615b82bd001e 0x174a61ac2b11dd9) (w 0x209a2e9ceeb1792 0x9ec15782fd03fe 0xa740588e9099bb 0x1fc6d74e918cce)) (q (w 0x106452e882e9da3 0x3bac31986d51072 0x174e0ab85d3107e 0xac40aa8ca902d1) (w 0x3904319867313fe 0x281456f4eed8496 0x1b5430a8a0580fa 0x2f5420c8647105e)))) (q (q (q (w 0x3bb412588390c66 0x174e0ab85d31082 0x250a1f1c46307c5 0x7fc4b946158d52) (w 0xc6c26f88e49ddb 0x9344414eef863e 0x3bce67088629de3 0xa241828a1b01c1)) (q (w 0xe0018d349437 0x27fa77ac55919c5 0x323c4234ef780fe 0x106c2e94ef98c66) (w 0x32963198ca49df7 0x329277ecefb129d 0x329642d82b104aa 0x3bf223bc4771dcd))) (q (q (w 0x2e6a652cefb194a 0x2e9c4a68e2b0a4e 0x9140f6817302fe 0x27fc618807d1626) (w 0x18cc44b82af1492 0x5a25cdc25510f6 0x13344e2861d0d06 0x14f40f6817f130a)) (q (w 0x2040b88b13048a 0x19cc4ff8b0900fa 0x2532341c2550c66 0xb4018853f0d62) (w 0x47407289850192 0x1a8c21f868b1436 0x2054471867302d2 0x1db4399876b13aa))))) (q (q (q (q (w 0x21ec0ff828905f6 0xa74459865d024a 0x107447c81af0d06 0x2340928b9b0d07) (w 0xe3c0f589aa938b 0x21ea0f5cb730736 0x5545e489c5049a 0x3bec77e8ca501ba)) (q (w 0x21021c7c1570ba6 0x174e0ab839b8836 0x26ae1f280b10809 0x209c4cf876d1179) (w 0x9ec156829b16c6 0x24c5f648bd9086 0x3af46488822938b 0x3af441188bd0c46))) (q (q (w 0x210c311844b0ba6 0x208a45ec157071e 0x323a4e2c28d138a 0x2dce3168a1b8536) (w 0xadc589840d18d9 0x174c0ab8825117a 0x72c0d28b42917b 0x5bc2c689af0be2)) (q (w 0xfa420d88bc8397 0x8d245ec69b05da 0x2e0c43c49af95ce 0x2d0e14d884695cf) (w 0x2e6e1468c1d17d9 0x1c2a009c0130145 0xa6c3cd40a38532 0x2b265648bca8e17)))) (q (q (q (w 0x55c45e824b0836 0xfa42e9838f0c5a 0x210a2e9c69b05da 0x55c56448bd8836) (w 0x18b433982ed0d36 0x1a6c7754ac98836 0x218a564cac905da 0x106c5644bcb8126)) (q (w 0xbb40ab884104aa 0x2102564c41b0d36 0x8cc45e4c1d849a 0xa747268dae8467) (w 0xbb40ab88430c66 0x2b2415b841b02c2 0xaf4687869b0ba6 0x22f634d82ed02ae))) (q (q (w 0xbb434d81570465 0x8ce56485d302c2 0xac40aa8cff02d1 0xfa412688431612) (w 0x584176869b02ae 0x8cc3168ac90ba6 0xc476f883e9863 0x1a2c07288af005a)) (q (w 0x275422087331076 0x5ac095844d02d2 0x208c0aa876b0eda 0xac466e8089104e) (w 0x2c2464c8a4904f6 0x22f42e9816107d2 0x30c4119800f0cba 0x20b456488431002))))))) (q (q (q (q (q (q (w 0x106c176869b02ae 0x1a6c0ab88248467 0x8ce20d823305da 0x8ca226c41b1049) (w 0x1a6c0ab884104aa 0x27fa119c41b05da 0x174e3168b1300fa 0x22f60ff84551915)) (q (w 0xadc524c5d3129d 0x194445e4ac98466 0x225c42d8bcd0c46 0xa7414c829b12a2) (w 0xaf44598ac904f6 0x55c1198839049a 0x27fa459c2ed0d36 0x3b8c06e862d18be))) (q (q (w 0x934459838f12a2 0xfa411981571072 0x2c221c7c69b05da 0x253c1c788bd82c2) (w 0x3b8c4a8438f8466 0x2532564c2af055a 0x267c6de857304ee 0x34b471b876d1292)) (q (w 0x225c0ff86231dc6 0x934459838f1592 0xbb411981571072 0x2343414c318d36) (w 0x2544158885b02aa 0xe3c56488971862 0x20e41f4824d1166 0x8cc176869b02ae)))) (q (q (q (w 0x8cc43d8233129e 0xe3e3168a228467 0x21043168a8f0469 0x276a341c24b056e) (w 0x22ce15b86830496 0x2b264148299104d 0xadc14c86af113d 0x22cc56482bd1176)) (q (w 0xa7475748b3857a 0x20fc2b98ba09863 0x30cc5968517107a 0x317e311824b1382) (w 0x145c63f8c390345 0x5ac2bb81b51382 0x1d3c1278c5f1076 0xb4601871d0eba))) (q (q (w 0xaf464c808901ca 0xbcc17a82c1057e 0x20c4400862305de 0x1cdc119884108aa) (w 0x1fb43da87f30e4e 0xa6c41184550cf2 0xaf441488b30d06 0xbbe17786230ca2)) (q (w 0x328441b840f105d 0x2c4c0d781710162 0x210417788b3056e 0xbd615b86ae85df) (w 0xbbe177824b13c9 0x1a0e262851d17f1 0x2fca357cb4310d5 0x18943aec16b0ade))))) (q (q (q (q (w 0x210c7688e4090d7 0xadc12589db1052 0x34f2177c2ef057a 0x14646dd48b38ae6) (w 0x1b8432349e58b56 0x28c2b9882698bf 0x148441d8ba118db 0x92c4e2820d1a9e)) (q (w 0x209c65b88229917 0x20a42b9899f18f6 0x16ac6458cc10ff2 0x20fc1068bc70a42) (w 0x188c177823318be 0x92c31689c50ca2 0x1b8429989849917 0x32640448a7c994b))) (q (q (w 0x2b3c07e81610cb2 0x1dd434c87b50602 0x1f9c3f987ed13aa 0x295c1dd83b30b5e) (w 0x15ac19282471b76 0x8342958c331076 0x165c4178ca5107e 0x19444e28c8b107a)) (q (w 0xbbc12582330c46 0x18b4418882d1002 0x196415988428cb3 0x19661258233104a) (w 0x210253ec4450cf1 0xbe45d046598cb2 0x322e1258dc50ad6 0xc042ba81290749)))) (q (q (q (w 0x14040c1818509b2 0x264c474881b07fe 0x370459e87f30eea 0x1a8c2d887ed0f6a) (w 0x115433c87e713aa 0x22741bb8861051a 0x322c31684c51cb2 0x1b844e085170c4a)) (q (w 0x616328823319d2 0x1c3405681731751 0x2cf423f81851282 0x19e43f3899313aa) (w 0xddc430828d08aa 0x322c4408e59113a 0x189428b862d0ca2 0x270467486e1098a))) (q (q (w 0x196c60041858466 0x2f1c094856d077e 0xc042ec85dd039e 0x1efc3ba87d10ff6) (w 0x73e2d587c31326 0x177408f812915fd 0x1ff43ba87230602 0xb7c74443ff8ffe)) (q (w 0x2fa4353800f074a 0x2fcc2af856d07fe 0x60c0bb82411bb6 0x92c0e7803502e6) (w 0x25120c1c20d0b56 0x60c01a83ff9c76 0x21941c7827b039e 0x8343ae88a106ee)))))) (q (q (q (q (q (w 0x23b44918969110a 0x15041a58185103e 0x13ec25184d50c4a 0x1b8412582b30c5a) (w 0x8cc4e0851719d2 0x21641bb88948307 0x7b405182ea830b 0x125c04c8b131092)) (q (w 0x61474e870d015a 0x115408d84b9081e 0xbb433c8301087e 0x188c31682330d36) (w 0x267c3ff87750ca2 0x327467841cf8ff2 0xec40e7827b051a 0x18b469b85dd0ae6))) (q (q (w 0x1c8c2d589c10a2e 0x73e3288bc70ffa 0x93c222875f0f19 0x19e4455886f10e6) (w 0x317431182f9041a 0xd2c0e78540849f 0x33a437089c109f6 0xc7c27e41cf8466)) (q (w 0x19462d42f9863a 0x188c33c8301088a 0x393c64e885c863b 0xc7413d828d19e2) (w 0x15842b981cf05f2 0x93c69b8c2b0bba 0x267c38f872318ba 0x1ffc3fc87fd0eea)))) (q (q (q (w 0x92c25185ab178e 0x8cc4e085170c5a 0x194417786590306 0x2dbc2078940839f) (w 0x1b844ea8b3d08fe 0x294762424f99d2 0x93c767431d828a 0xc74430828d08aa)) (q (w 0x255c65088ff068e 0x13ec3118651039e 0x60c1198ce90dc2 0x140a0e7c2ef0cb2) (w 0x25143868173069a 0x1c7c39185dd081e 0x8cc1598bc70ffa 0x25121a6c20d0b56))) (q (q (w 0x12e623f8b6f081e 0x1c7c20783ff09fd 0x181c25c86a70ffa 0x32844818347069a) (w 0x25a4442895b0b56 0x13ec1778183039e 0x33a4370824b0566 0x8cc32c89c10a2e)) (q (w 0x73e3398e2c8307 0xd3644f837710c5 0xffe311828d1369 0x392225cc28b1b8d) (w 0x26475344fd8252 0x157e431814509ff 0xe2a2b0c40f1285 0xd6c2bd80310642))))) (q (q (q (q (w 0x23ac4a18349074a 0xff4211438b903a 0x1e043cb83c30716 0xc0407e8e8d0e02) (w 0x207432884a303fe 0x259c48083cd123e 0x13f422a8b3d0466 0x5bc50140fd851a)) (q (w 0x46c27f438b8c6e 0x16c407e830110c6 0x27543ba86a31b82 0x13ec3f387f30fe2) (w 0x227c0ff828b0ca2 0x259c480853b0716 0xe2e3198d3081fb 0x19641258eb30ac1))) (q (q (w 0x5cc0c743c38306 0x7840f1824089ff 0x37ec54985bb0be6 0x12fc235845b1366) (w 0x2a4a2b6c6db096e 0xa740ac869108b6 0x18cc327865d1176 0x9451945bb8db6)) (q (w 0x24405286eb017a 0x60c1e1824b1202 0x1edc70f41838cb2 0x21644a0832507fe) (w 0x103c1e1c623127a 0x375c70f465b8132 0x25041e183250ad6 0x387a353c623127a)))) (q (q (q (w 0x188c192856b1966 0x27fc20786a68ebf 0x145c31686510cb6 0x33a43708e9902c2) (w 0x196e75982331382 0x36ac2bb816b1d15 0x1efe75a89428d4f 0x1fee32d87c3881e)) (q (w 0x217c59e89fd07fd 0x3a745b7809908fe 0x30cc1a3840f127e 0x1fec3e186510696) (w 0x103c75989448ff7 0x8cc3e188ab8566 0x58464c47c38ff6 0x23b612587c28ff7))) (q (q (w 0x2cf427e8d6f07d9 0x1fb44ea87750d32 0x11541ff87e70fe6 0x22404c885f051a) (w 0x239c40c86510c46 0x19460b49b587b2 0xc0427084890916 0x27543ba87b5167a)) (q (w 0x2c843f387f30fda 0x32645f681610cee 0x2ebc2d485af136a 0x145c4af820d0ad6) (w 0x23f43168649164e 0x245c4738955127e 0x8cc43f89611032 0x165a245c6510c46)))))))) (q (q (q (q (q (q (q (w 0x250c47b89b58c5a 0x220c48e897493fb 0x13f46b784e095ff 0x27543ba87b5167a) (w 0x19dc3f387f30fda 0x33042d485af10a2 0x23ec18e820d0ad6 0x145c47f88db101a)) (q (w 0x8cc3248ca50b2e 0x5845f686510c46 0x2a472b431d846e 0x13864d980bd0186) (w 0x2ea6270817d1329 0x2444fe831d1202 0x92c245823315fe 0xbbc32c818311da))) (q (q (w 0x83457e8676863b 0xd5c4b381cf0186 0x143c28a82810a6a 0x90416f81f11176) (w 0x18b448084e102fa 0x2bfc048831d0c26 0x23b412582330916 0x188c17786590306)) (q (w 0x19641258eb30ca2 0x258c36b8ce8839f 0xacc481431d92c2 0x2ea21abc62d0b2e) (w 0xd5c245c9010122 0x23b41258233063a 0xbbc32c8183039e 0x258465088fc839f)))) (q (q (q (w 0xc74619848a863b 0x92c11981cf0917 0xbbc32c818311da 0x191c37085408307) (w 0x81c4e941cf8c92 0x37ec5498d1a85df 0x19660ac846b08b6 0x3c1ff82bd1bbd)) (q (w 0x21a465680a3108e 0x194431687870ae6 0x328443848ed9102 0x23b45d08e230a3e) (w 0x92c5cd86231102 0x92c62f887f0c5a 0x21c257ec62d049a 0x2fce2cb8ba9883a))) (q (q (w 0x934125888515fa 0x14943af4afd8c5a 0x60c57e82328ebf 0x3006119824b0566) (w 0x21e05780cb010d 0x15e15e827f00ad 0x60c1268c011105 0x20f46ec883a8307)) (q (w 0x73a600c843107e 0x31b46604c178c5a 0x14845f885ab1052 0x20f431189c5041a) (w 0x93a62dc843107e 0x1f9c4ea82f5178e 0x93e328823307fe 0x18b40c1809118b5))))) (q (q (q (q (w 0x264127884685eb 0xbd4412888510fe 0x8cc1a58c17068e 0xbd61068bd8849f) (w 0x20925ecc0911801 0x22325eccbd90122 0x3c66080a30ae6 0x16ac4288e07051a)) (q (w 0x141404c820d0a42 0x20bc48188ff10e2 0x93c5ec8ca1063a 0x1c6a127c62d0306) (w 0x300438dc4e1009e 0x2f661198c17049e 0x220443f8d4d10f9 0x32640b08bd9110a))) (q (q (w 0x18b412789ff04f6 0x60c5048c5a97b3 0x3302504cbd90c5a 0x23b428f85ab040e) (w 0x21fc43888690c46 0x5bc50488851102 0x27fc13d8bd91942 0x93e316824f1932)) (q (w 0xffa407c80f02f1 0x282614689cb1342 0x27fa1d6c28b0759 0x217414d8bd99b62) (w 0xa6c75d4c178c5a 0x18b460b80a31092 0x371450483ad182f 0x148410686230ca2)))) (q (q (q (w 0x2be44ff4c5b8b56 0x31b63168c3118bf 0x301a435c52110d5 0x31b4435895b1942) (w 0x834703800f18b6 0x317a603c24f0306 0x396262dc62d0532 0x388c4ab8c6d898a)) (q (w 0x327620e88fe9917 0x32b644e8c8b1942 0x49475f4c5b98b6 0x218464b8cac9967) (w 0x316c00782bd1966 0x60c60389690ca2 0x32044ff4c07849e 0x268425c4c5b8c5a))) (q (q (w 0x3c44d82bd0f16 0x217c62d829b055a 0x188c3288c819412 0x60c603896312be) (w 0x147c1d6424f849e 0x3284051887110d2 0x9040b98d7d10fa 0x26045e3800f056e)) (q (w 0x19dc3f3899313aa 0x188c31688ed1736 0x21fc44085ab0ca2 0x288a127c24f110a) (w 0x32e443448ed8532 0x3b0c337837a980f 0x32e622e846d195b 0xdc51886711959)))))) (q (q (q (q (q (w 0x32e46ee80ef0076 0x27846154a31819e 0x95412749e19842 0x30ae0498a30849f) (w 0x2b240b58c331075 0x1cf40c681611612 0x20bc1ff852b0fe6 0x18b42cb820d1046)) (q (w 0xe3c14c8170995b 0x2dcc6568e991866 0x60c007824102e6 0xaf415b8651049e) (w 0xd4c0104cad84aa 0x1c8c00281930bbe 0x19d43f987ef0e7a 0x174a002c56b0c46))) (q (q (w 0x2fba1a9c27b056e 0x30de29784cd186e 0x15742b585d11076 0x1d243518a570b4a) (w 0x1db43b789d5133e 0x83432882fd0ed6 0x208c615800e99bb 0xa2c140828d104e)) (q (w 0xdda615ccdd04f6 0x30cc42e88990c5a 0xffc52b856b04b6 0xbf43b6899f0972) (w 0x83432886230306 0x33c65c80ee99bb 0x33fe13d8e969973 0x8cc6568c2b19ba)))) (q (q (q (w 0x30ae311824f0306 0x98457f8c330cb5 0x196e1278c2b104a 0x2dc0c98015088d) (w 0x1cf415f85271872 0xc1432f87ed0f6a 0x188c33b87f30eea 0x26ba223c20d0ca2)) (q (w 0x217431682550536 0x111e2b58446935f 0x26bc57fc2551865 0xaf400786511412) (w 0x26be0c184fb088e 0x313c0c98c390df5 0x1fcc3f6873d0f6a 0x2e237dc5270c46))) (q (q (w 0x1d0c047804b003a 0x9240bd80a10e7e 0x1c243da81731872 0x188c3f987ed0df6) (w 0xd4c4d7404b8a4e 0x2f62047c65b049e 0xd4e42e82ad0c5a 0x15ac61b873f9132)) (q (w 0x295c2d285d10aba 0x267c3a486a30972 0x1dac3b6876f13aa 0x834311818305fa) (w 0x33ea2e8c6511412 0x1e6c42847439c0a 0x165c0b08db10e86 0x18b412a8b0913fe))))) (q (q (q (q (w 0x9ec3288a090e87 0x15ac39f49af8ba2 0xa2c3288a09135e 0x196c0478aff0ba2) (w 0xc7c26b408f849e 0x6ac0c945d18636 0x30e4090812d016e 0x1dd439e87b50606)) (q (w 0x8340c187f30fda 0x312c1df473f8a4e 0x1e343bb87450f26 0x60c11984a3083a) (w 0x19d42228c5d0b52 0x19445d785af0e7e 0x28ac61c876f0e92 0x1c8c2ef86230eda))) (q (q (w 0x1d1610685270ee2 0x217444c8db11461 0x39f422286748f27 0x16bc090812d0e7e) (w 0x64a096cbaf0606 0x1cfe3f9873d016e 0x1334447855d0f39 0x244c25c85db0c52)) (q (w 0x145c293899f0e46 0x30844f087f90ffa 0x83404783a1074e 0x23e3288623049e) (w 0x23c316825517e5 0x1f0a047c24f0cb6 0x2274476800f057a 0x145c47f83250d4e)))) (q (q (q (w 0x30cc324859712ae 0x188c27d82610c5a 0x327232dc881107e 0x1a9e31682550b2e) (w 0x23e127808f0cb6 0x93c13088ab06ad 0x143a1abc233011e 0x210a32dcbef17ba)) (q (w 0x30321abc08f06ae 0x93c316879d84aa 0x8ca047c357011e 0x984596424f915a) (w 0x23e127808e86af 0x93e50c862d19bd 0x33a2447c16d0df1 0x346404749af8dc2))) (q (q (w 0x116c42a408f8466 0x166c34a49e18b0e 0x27843484a1988d6 0x19941bd49e18d26) (w 0x2bfe2c7837a9463 0x2cb64308bf110bd 0xe0c0108ee5077d 0x6f40ca85df005e)) (q (w 0x1d543a487230402 0x1e2c3b6876f0ee2 0x7fc15e85270ade 0x2fc444d4bd982d6) (w 0x2fc44ab4bdd913a 0x27143f04c0d92aa 0x56c40747e19086 0x275401a86a3002a))))))) (q (q (q (q (q (q (w 0x8440fe83a11326 0x35344f28caf0fce 0x16ac2b5865114ae 0x153426940358a32) (w 0x7f62c882a082b7 0x16ac6dd820d0069 0x846311808f12b2 0x203e13d8a231389)) (q (w 0x1f4c515899f0389 0x1944311820d0bb2 0x7162b584c50b56 0x220a45ac7931169) (w 0xa3445a808f038a 0xeb4108827b0502 0x13ec71182330b56 0x15d433a41c58c46))) (q (q (w 0x259a108c62308a6 0x25b20e2c08f038a 0x22ea0e2c1c5011e 0x94c051880f17e2) (w 0xeb4420889f0c6e 0x188c04781830a42 0x259c04788830b56 0x23c4b681c5011e)) (q (w 0x30861408bf0916b 0x227c45d8bcb1bf9 0x197c6a08b629857 0x30846154c378c46) (w 0x60c2908a09075a 0x16ac3288623011e 0x23c4b3808f1106 0x23c0e288b512da)))) (q (q (q (w 0x11543878004838b 0x90409a8c0302e6 0xc1415b82c100ca 0x1fcc129877505fa) (w 0x36ec52b8b210b5e 0x207410686510c46 0x3342938841123e 0x128c4ac8e2d1082)) (q (w 0x1604781830466 0xadc032c25313b5 0xffc25c834c819b 0x60c17e876d133e) (w 0x23c31b86510c46 0xa041468c2a869b 0x3341a688b58516 0x18a1a6c08f1082))) (q (q (w 0xd3400240638022 0x3ad443c4005841a 0x23c0028882869b 0x308601d8ddc800b) (w 0x2db433a8dfb087e 0x2f2c069889f0096 0x22ec13d828b05e2 0xaf415f82c1088e)) (q (w 0x23ac1068623056e 0x2824431891f103a 0x1d14096404b8ca2 0x256471685270096) (w 0x60c475881d123e 0x8343288623011e 0x2dc626817a8097 0x2de3f9873d0e7e))))) (q (q (q (q (w 0x176c2d28bb91825 0x3382096c52b077e 0x4b41be8dfb0cde 0x1c043a08797016e) (w 0x1c8c32f83051806 0x34c3f987ef0eea 0xa6c14584b90ae6 0xafc16088bb1856)) (q (w 0x83431182b7057a 0x2824431891f103a 0x2de4b084cd0ca2 0x369c17e82811855) (w 0x5ee620889e825b 0x4b43b6899f0972 0x128c4318637016e 0x188c04781830466))) (q (q (w 0x12c3288a09041a 0x23c4418005038a 0x23c4b6808f12ce 0x81c3f484b8800b) (w 0x18dc385404b8516 0x18cc6ba8e50816f 0x4b6002808f1082 0x17642ee8381077d)) (q (w 0xb063178476838b 0xe2a178c08f1081 0xe2e44f838184a6 0x111e1788c6f0009) (w 0xce223bc05510c5 0x189c70e4339872e 0x1d1631689fe8bb7 0x39ba1f5c62d07d5)))) (q (q (q (w 0x94c37547e984ae 0x27fe3168ec88dd7 0x387a051c6370145 0x18bc0284bb98c42) (w 0x300e31a8d7680a3 0x1962194c6250651 0xa7c65c46598db6 0x26ee14689ba9883)) (q (w 0x31da05dc1130175 0x1740014113863e 0x17631d8bf48007 0x4d218fcc291df1) (w 0x188455d41358742 0x24a631889289577 0x390a3aec51d0eb9 0x1b740284bf58516))) (q (q (w 0x142e12d850a80a3 0x1d72001c0110005 0x18b477b475d8406 0x31360b78a0a9897) (w 0x25620fbc1f717e9 0x1f0c1c5848b17b2 0x128c002808f04a6 0x4b417a82f10466)) (q (w 0x111c45d865d04fe 0x23c44181830b9e 0x140478476825b 0x4b609682f10b9e) (w 0x123419383d907d9 0xfb4192842285e3 0x27e21ecc3db0912 0xf6438087ab05e2)))))) (q (q (q (q (q (w 0xf662668bce85e3 0x21041d68ac90ba5 0x92c2fc89db1086 0x4b415e869d056e) (w 0x21044da882e87b7 0x27b44a144479c8a 0x111c1258acb08ef 0x1a6c1ed85170a56)) (q (w 0x4b415b824b0c7a 0x2094565887887b7 0xadc125863d07b6 0x2f2442043db825a) (w 0xadc1ed80650913 0x20ec2b58b6687b7 0xffc3f687b51866 0x26d641188250a56))) (q (q (w 0x14ac65184190269 0x2a1c07c8199104a 0x33b43f3876104d2 0x3c65b88270972) (w 0x27144da80dd16e6 0x391442084470c5a 0x17e434d88431002 0x4b430186010c0a)) (q (w 0x32ea07cc3db0496 0x5841e14135940e 0xfa41a28bab1d32 0x2f21e1c34b0c02) (w 0xf0c25cc0ad0122 0x1fcc3ba83010236 0x3a121e1c60107fe 0x18b417683c31156)))) (q (q (q (w 0x46c25c89fc8787 0xffc2cb89028973 0x12e4180876d133e 0xf0e31686010786) (w 0xe3e1e1827b071d 0x36d410685cf026a 0xf0e7598e80826b 0x4d425cc5171381)) (q (w 0x306a09acdb50786 0x276e09a88ab9d6a 0x36b406049fd8496 0xbac376810b0156) (w 0x1c340f68ce91382 0x2ae65d8acb015a 0x24f2175c0dd071d 0x3a744a281851cb2))) (q (q (w 0x180417583c30132 0x616619862d0c06 0x2ac0c2851713d9 0x173c455818585da) (w 0x27f412582eb841a 0xf6c096863d0d36 0x18f407c834d01f2 0x106422340f9825a)) (q (w 0xf0e159838f9072 0x92c07c869b1082 0x2eb423b43db825a 0x3ad449f893b0832) (w 0x22ac12584778566 0x18ec34d80f907b6 0x26d207cc12d0c7a 0x180c30085f916e6))))) (q (q (q (q (w 0x210c34d84471c8a 0xf6e096884104aa 0x26d40258cb7104d 0x18042fc88bb057a) (w 0x111c72280f90c06 0x95431688430d36 0xf0c1ed812d1082 0x4b442082550d36)) (q (w 0x2b2c15b813481f3 0x173c1768cbb0156 0x149c6dd40ab84c2 0x2b2c4a2893d101e) (w 0x83431e82b70d3a 0xf0c09a81848787 0x1a6c10680ab1866 0x18b4096863d0b9e))) (q (q (w 0x18f41a680f904c2 0xbaa055c0f9025a 0x2b2c15b888313b6 0x1a6c0558c1b04a6) (w 0x2ae07c812d0c7a 0x2ac31e863b08ed 0x22ac09680f904a6 0x2ae07c812d0d36)) (q (w 0x17e434d8c811ce1 0x173c002863b0c02 0x3a0207cc0ab049a 0x18044a28a090e16) (w 0x2e0a096c62d04aa 0x1431e812d056e 0x95434d80ab0b9e 0x18b4504879c825b)))) (q (q (q (w 0xa642b58742826b 0x12c42480a306a6 0x95412685f910ca 0x180407c812d026a) (w 0x1c2c05585cf000a 0x2aa096c62d04aa 0x12c4464185883a 0x6144288903196e)) (q (w 0x22ec15e81350b2e 0x2ac12680f9025a 0x95431686010bf2 0x21fa07cc5cf000a) (w 0x3e42e780050c76 0x95431680f917e6 0x2c43c840f98156 0x1a6c60d812d9796))) (q (q (w 0x18044b68a0910c6 0x3e42e780050156 0x13e457d8336826b 0x18dc266816f18ae) (w 0x385c0cb855d1c5a 0xab43b0899f150e 0xbf444f876b0eda 0x22ec15e82810096)) (q (w 0x9345048863026a 0x17e405583e9041a 0x25844b686010c0a 0x173c002863b01f2) (w 0x2f92002c0f91106 0x6145cf40f98566 0x18ec07c82b30b2e 0x14319808f04aa))))))))) (q (q (q (q (q (q (q (q (w 0x31246d740f98156 0xa74333827303ce 0xaf445d82b7000a 0x250c20880aa826b) (w 0x2f84480418581f2 0x2ac0c282eb883a 0x4d609a833781f2 0x7121a6ce910009)) (q (w 0x17439183410e9a 0x1074181876b0ee2 0x2ac126820d024a 0x31f202ec5210b56) (w 0x218c5e5846f12ee 0x2564435889f00ba 0x1414e84a3041a 0x11fc4d5405d80b6))) (q (q (w 0x9340928c05038b 0x26fc24783e28787 0xf0c431846f0d2e 0xb8416f805900ba) (w 0xa740c283fd069a 0x1431980ab0cce 0x3e44b081350466 0x11bc08d816880bb)) (q (w 0x9fc3ba88630606 0x22ec4c08bdb0ffe 0x2d41f4896100ba 0x93410680050ce6) (w 0x4d411980f90156 0xbac0554005866e 0x18ec4b0869b1836 0x220a002c00501f2)))) (q (q (q (w 0x134a002c00501f2 0x3144182405d8ab2 0x4a055c1251396 0x2b2c65d401381fe) (w 0x329442040f99c8a 0x329473940ff907e 0x3e407f8acb1836 0x2b2c7438c1a826b)) (q (w 0x3e607c82ed071e 0x33604780cd1081 0x391407f825501f1 0x1434d88410912) (w 0x31bc07c40ff856e 0x1a6c07f8253026a 0xaf445d82b7000a 0x3a5444140cd819a))) (q (q (w 0x295207cc3ff0fe6 0x218c5b783ff08fe 0x3a740128099068e 0x94c04780ad0182) (w 0x22427040ff8ca2 0x103c3c082f11202 0x370474789590b62 0x1a6405186a30d4a)) (q (w 0x220c44f89d50eea 0x47c3f387f30fda 0x3afc22a83ff01f2 0x20742518183051a) (w 0x188c129891f11d6 0x250c4b0805b0ca2 0x16411989b301fe 0x210403282df05c2))))) (q (q (q (q (w 0x103c48040f9811e 0x218c04c84e1026b 0x94c07f894301f2 0xb7c4d982e100b2) (w 0x210411980cd00ca 0x12845bd40f9811e 0x335419d83710726 0x240429a8e571d6a)) (q (w 0x3e427d87c30916 0x19417082df1366 0x8cc066869b07d2 0x2104129800512ce) (w 0xa7432c4065811e 0x8cc032896d0c66 0x196047800512ce 0x1474193857509ad))) (q (q (w 0xe9407e8959098a 0x1a946e085b1081e 0x220c4ea87b50d46 0xffc09487e70fda) (w 0x20740c180051d7e 0x188c420825311d6 0x8ca07cc08f12c2 0x3e442082530abe)) (q (w 0x22ec32e808f12da 0x108a07cc065019a 0xd2c3ba8e8f0f02 0x3041ff80290fe6) (w 0x2644d9886301fe 0x334474e888303da 0x3e44a180ad1596 0x8cc2518183019a)))) (q (q (q (w 0x2104129891f103a 0x23c4b682810cba 0x138207cc0651176 0x265c129817d0122) (w 0x8cc27d87c31202 0x158207ec253011e 0xf342b640ff811e 0x1a9423f80ff1202)) (q (w 0x220c3c5876b13aa 0x144b382330306 0x1974047884104a6 0x3f407c838b1d66) (w 0x33412980651176 0x2502032c08f1082 0x229a066c83f1d66 0x2704370853f068e))) (q (q (w 0x3e67228cbb19d2 0x1434d80cd146e 0x33612a80650c7a 0x19406688ab1081) (w 0x5428040658d36 0xadc6954015802e 0x17f42ec8baf0fa2 0x18ec32883ad0ae6)) (q (w 0x25c64c40178b56 0x5c413816f019b 0x300441f8521041a 0x266a07ec4fb0ce6) (w 0x13f474d40ff8dc2 0xaf44ea8775167a 0x15d456487e70fe6 0x131469c8c6d0cf2)))))) (q (q (q (q (q (w 0x270429c883b0c42 0x20e422880970e8a 0x3064417852301fe 0x200431d865101fa) (w 0x3f631c89c5105a 0x4a60ff8521002d 0x148c63682771075 0x4a441f8c19105e)) (q (w 0x208c58582ad104e 0x19441a884101fa 0x313207ece9f0ca2 0x18e404e82370e36) (w 0x9de28e8c6c830b 0xb8604e80a500dd 0x131426e87b70cf1 0x24d2175c6210a3a))) (q (q (w 0xd3c5dc42e185c2 0x1ed404b823702c2 0x188412387e10fda 0x20bc619852b1076) (w 0x271432886730b2e 0xbc641f820d0c72 0x20f41788ca51d0d 0x1a6c17688351082)) (q (w 0xbc607e867300ca 0x130c0c781731c4d 0x1ed45dc891506a2 0x1fcc3f681610e7a) (w 0x2c8433b88f51d32 0x36ec2b585970b4a 0x24bc71a8931041a 0x145c31686511266)))) (q (q (q (w 0x1c6c0e743379382 0x5c21c5c09d069b 0xe2c2cb838f989a 0x203c19b809d046e) (w 0x2744c643378c5a 0x24d40c286390717 0xbc407e8065066e 0x30cc1cf8930830b)) (q (w 0x3f4032818505c2 0x26b445540fd85e2 0xbb407e81570dda 0x3f617886730d36) (w 0x26bc0ab8e8701f1 0x3f417080f98d36 0x194176867305e2 0xabc4c7874481fb))) (q (q (w 0xbbc6c7882702e6 0x3ae43fe87d10e3e 0x18ec5e48837151a 0x25c72041858b56) (w 0x208c09580571052 0x14f441742e194ce 0x20dc0c284131076 0x148410689c105c2)) (q (w 0x266a0c2cd191072 0x6160c2883f0daa 0x8d41588dbf1b65 0x346441c8837012e) (w 0x25c6548d5285c3 0x2e9c41f820d05c2 0x21044218185107a 0x19407e8a15106a))))) (q (q (q (q (w 0x2741cf834c830b 0x18ec0ab82b3126e 0x285434d82ed09f6 0xbc629b838e85c3) (w 0x2745c4839f046e 0xb8450a893712c6 0xb8603280fd030a 0x55c4db8eb51255)) (q (w 0x1a6c17682e10566 0x55a170c18500ca 0x25b475a8c1b13b2 0x28540c282e1126a) (w 0x19434d82ed01fa 0x188431d803481fb 0x6162098836806b 0x21fa170c0fd1049))) (q (q (w 0x3e4440803505e2 0x2e2411b839f10fa 0x19cc5cd8877013a 0x18b417080fd05da) (w 0x26dc442403580ca 0x3f4032803510ee 0xd607e888305c2 0x38da032cc4d046d)) (q (w 0xd442ef40f983fe 0x1d2439184db032a 0x1db43b787711456 0x209a07ec56f02d6) (w 0xa0414588291bfa 0x3b044d384da85c3 0xbc6293816b0ade 0xd412a82531081)))) (q (q (q (w 0xcde3708a40806b 0x6860ff820b0341 0x19c41a6cd5f07e1 0x18721a8c6190cde) (w 0xd1a1c7c3f109ca 0x116473143a59362 0x224c64b8856875b 0x267c52b8dab051a)) (q (w 0x18842b58cfb0e8e 0x24dc49788771266 0x24521e1c08f11ea 0x24bc43b856b118e) (w 0xf6e00288f5126e 0x24cc1f1c6a712bd 0x17e4301863b07b6 0x33ac4e543c38786))) (q (q (w 0x95464b8cf110ae 0x18840b5856b1126 0x24bc43b89330ca2 0xf6e0b0862d126e) (w 0xf6c211c0051939 0xf0e01a88ad0786 0xf6e31085771651 0x320a223cc0b0069)) (q (w 0x934310828b0aee 0x111e223892c88ef 0x111e22389250069 0x1c2469d43c38786) (w 0x2d8c19087f307ee 0xbae310865105d6 0x13ec3158255039d 0x107c20b893a839f))))))) (q (q (q (q (q (q (w 0x122e12a8b0a8913 0x2cc1b8842b1da9 0x2ce31583dd1372 0x23e4270c41511ed) (w 0x73c05984e58912 0xf0c27d83470d36 0x38fc4e541cf806a 0x122227cc6210ad6)) (q (w 0x13e44a0825501fe 0xbfc4c581908913 0x2c4c12282b702e6 0x18ac19b419184aa) (w 0x13f60b080cc866f 0x122601a84170911 0x22ec44a82bd01f1 0x954585829b055a))) (q (q (w 0x157e01a824d10b2 0x15ac67d8d2f14ad 0x27c4f945618c42 0x180e20b80348adb) (w 0x12261e184890abe 0x2cc2afce87068d 0x13f405881908167 0x14a400f824d024a)) (q (w 0xa6472582fc8323 0x1fcc58488490eea 0x158452b816102d6 0x3514430856b041a) (w 0x954059899b0dc2 0x1884315869b05da 0xf0c1ee8035049a 0xd41e184890322)))) (q (q (q (w 0x13e42b688508323 0x1226315833711fe 0x23dc244841511f1 0x13e447f4489806a) (w 0x2cc6a2833710a2 0x1a6c176848907ba 0x23f41e1862b006a 0x1920c8c1cf0322)) (q (w 0x122643481cf812e 0x64401a841710f1 0x13ec1a388088c0b 0x95431584888c7b) (w 0x33b409288468913 0x2f8c15b84891a8a 0x18ac43f83371102 0x2cc1ee86210ca2))) (q (q (w 0xcde34d82ed0c7a 0xd419b860510e1 0x2c2a0c8c1910786 0x9ec55843378536) (w 0x6460c883c30913 0x23ec01a84171279 0x22468882448c0b 0x5840c98c9902e6)) (q (w 0x1dbc576872d0e92 0x255c09289cb041a 0x351407f851710ba 0x95405984891382) (w 0x9341ee862b05da 0xd434d88fb003e 0x64443e83c30c0a 0x64620b894481ff))))) (q (q (q (q (w 0x181607f8903006a 0x2bb234ec1ff15d9 0x834126812509fa 0x270428b8903003e) (w 0x25a443288850912 0xbb405988ad1a8a 0x18141ee862b0d36 0x3fe1e1803501fe)) (q (w 0xf0e1268afd10ed 0x272c47a898b1775 0x24ca244c005041a 0x18a44798489193a) (w 0x218412a80b68913 0x305c0948c5a816f 0x215c12a829b1866 0x135447980b7000a))) (q (q (w 0x22456044fd8c52 0x2c4c64c89cb0142 0x108c47a8933003e 0x18a4244816111e6) (w 0x108e27e828d024a 0x21dc00288ad1101 0x108e15b83c30846 0x95417a8c331261)) (q (w 0x2da244c6511266 0x224a27ec0051966 0x122412a828b0146 0x242427e887709fa) (w 0xf8a211c4230786 0xf8e002808f0c76 0x24241f1848910ed 0x22ec15e82810786)))) (q (q (q (w 0x108e07f80350846 0x3aea244c255182d 0x107c49644fd84aa 0x108e21184468c0b) (w 0x21fc4348207002d 0x22040518517002f 0x92c1268a451866 0x316c14d885e888f)) (q (w 0x1dbc4e584890252 0x95410681930e92 0x7fc67a83048913 0x122405b889d024a) (w 0x122612a80a309aa 0xc7447f81291119 0x28c01a8489003e 0x5c440431d84aa))) (q (q (w 0x2d4423f89b8802f 0x12c4ea85f9167a 0xbd417e889b0ed6 0xbd61a38651041a) (w 0x5843968d3b1931 0x3b040ff8ae30ede 0x2dc44e801f024a 0x28415b82f511fe)) (q (w 0xc740b982450482 0x30cc0518517002e 0x23cc22382551382 0x13f205bc0350c52) (w 0x2dc13d828b051a 0x3aa205bc42301fe 0x2cf423f84171372 0x23fc4af89d50c76)))))) (q (q (q (q (q (w 0x6bc61782f50ed6 0x9341a38281057a 0xbd40e78bdc85eb 0x108c3148035049a) (w 0x95461988bb0502 0x73c00b42f581fe 0x2704619851705ea 0x108c07f862904aa)) (q (w 0x5840b9865a802f 0x23cc00b41938326 0x5e05b80ff0c52 0x7c295819319f5) (w 0x2de10684cd0a5e 0x64e28f852110e1 0xf7455087c71805 0x19bc6bc8350839f))) (q (q (w 0xcda17ac3dd0c3a 0x157c404431d84aa 0xd434d82ed09ca 0x13ca00bc0170846) (w 0x22b44b444238b16 0x1c8c05b4447800a 0x258c3b787710e92 0xaf45fe8bf105fa)) (q (w 0x240a05bc20d049a 0xd440e741918322 0x310c6b487c6839f 0xf7455081cf08ca) (w 0xd1c26682f486a3 0x2dc45d819106a2 0x18a401a88f312d2 0x111c49b890301fe)))) (q (q (q (w 0x2de00b8885002e 0x2dc4a8841f1205 0x308200bc035002e 0xa7c0698dfb08da) (w 0xb7c4bb8c40816f 0x646301894281ff 0x4944318bcb1881 0xfe216fc89f0236)) (q (w 0x105c4a142f58672 0xd460c889008673 0x2dac05b4489802e 0xa3444f88631796) (w 0xc8a27ec27b0516 0x158443181610536 0x2da2afc03509f2 0x2de44f88631796))) (q (q (w 0xb7c6d58d2f12e5 0xd400f824d05ee 0x3fe5e580fe85ef 0x227c14684fd10c6) (w 0x180e1d6872e8ac3 0x2dac20e89351bda 0xd413b889f0532 0x25b41fe86511202)) (q (w 0x2db444f465b802e 0xd205bc863016e 0x5ac34e46a7883a 0x227c0d386028d3b) (w 0x157c17b89670d3a 0x258435389351bda 0x9344b684fd0cb6 0x220c00f89590a52))))) (q (q (q (q (w 0xff400b8901006a 0x218a0d3c2b70912 0xd41268cb3025a 0x2d8c21f872e825b) (w 0xbfc3b6899f05ef 0x24d46f682df0ac2 0x12241fe8621025a 0xd412681a701f2)) (q (w 0x5c441895912da 0x25604a8ddc825b 0xa7c5b680d31bf5 0xa7e3448034834f) (w 0xf8417a455f802e 0xab4234809f01ea 0x18e408d812510c6 0x180e1ee872e85eb))) (q (q (w 0x267c5b1843f0322 0x24d417a82ff0eda 0x240414086210abe 0xd412680f9113e) (w 0x22ec15e895912da 0x5c4418017025a 0x11cc01d8094825b 0x64620f894e812b)) (q (w 0x5c4808035025a 0x25604a81a6825b 0x240401a841d1269 0x25c6fe41a7802e) (w 0x349c1d281ce85eb 0x1f1a0e7c3dd0c6a 0xf740e783ad0cde 0x64400b812d0912)))) (q (q (q (w 0x69c00b8901006a 0x15ec2b4878c839f 0x157e11e8a78874b 0x25b232dcb7f10c5) (w 0xbde1ee801705ee 0xbdc2fc81c51679 0x69c2448281057a 0x1db44cf876b13aa)) (q (w 0x22ec441824d185e 0x5c01a896d039e 0xed41058066838b 0x2e43bb872101be) (w 0x123405087a50f4e 0x75c2a3841f080a 0x2a1c23f80c70192 0x17fc59e86a304d2))) (q (q (w 0x267c39682f70bf2 0x1dbc3b9876113aa 0x49456e876b0eda 0x194448f881d11d6) (w 0x240401a801f049a 0x5c4b68281057a 0x227c32d83dd07fa 0x22ec0d38489038a)) (q (w 0x4b400b8883039e 0x7fc6828972802f 0x4b61578bbe80cf 0x13920d3c2b10915) (w 0x352c5fd41c59a32 0x5c0e28034839f 0x3ac0d38860838b 0xd32075c941129a)))))))) (q (q (q (q (q (q (w 0x69e30c86630cca 0xbde47a800511fd 0x18121a6cd19002d 0x107449943b5800a) (w 0x33e217bc2f7076a 0x189c17b83dd012e 0xd40e28017069a 0x18ec68388fc876b)) (q (w 0x19a047c8f5011e 0x1074302406784fa 0xed400b8035011e 0xed436a8d21069a) (w 0x346417b408f802e 0x5c68b8035002e 0x30cc1a342f7811e 0xbdc12a8809069b))) (q (q (w 0x2602047c1c5011e 0x24ec49f8c3f0fea 0xbde0478350838b 0x220a1a8cef10069) (w 0x81c02b43b583fe 0x73e15e81ce80af 0x1cba14fc08f053d 0xa7c49a8ded08ce)) (q (w 0x23c00b82f707fa 0x19e00f8066802f 0x31c2438a851ac9 0x5c0c8429f8cba) (w 0x5e01a808f1202 0x24ca047c3c30069 0x24dc43b892f09f2 0x18b470083e30323)))) (q (q (q (w 0xbde00b827b006a 0xa6c70083e310ad 0xbdc00b80350c5a 0xbdc650801685ef) (w 0xa6c14c884885ef 0xbde14e82f68787 0xaf40c88cb3088d 0x5c12783e28323)) (q (w 0x224a1f1c035016a 0x24cc71a82ad0096 0x6441f1893710ae 0x5c01a80b5049e) (w 0xbdc45d82bd04f6 0x346400b8ca1011e 0x388c3108ba08097 0x22143c3888110fe))) (q (q (w 0x92c126859710fa 0x2552047c017006a 0x21f412a81290b2e 0x258a094c017147a) (w 0xec42d583211c62 0x177c17784db0032 0x15bc293816b0d3a 0x28ac094895b110a)) (q (w 0x1dc4391876d133e 0x93c0478207060a 0x64601a80b5002e 0x165c4408c8b12bd) (w 0x6444b4865104aa 0xd405a8017049e 0x227427c88688323 0x4940c88c311132))))) (q (q (q (q (w 0xd405a8017049e 0x27020c8c29904f6 0x279442f82f78a6e 0x21744328861040e) (w 0x93c14d81910786 0x9ec01a80b5002e 0x149c0b584da8323 0x4a44ad88850ade)) (q (w 0xbf43b68a2b133e 0x5c127808f040e 0x2202094c035016a 0x4a44b4895701f2) (w 0xad404f8b2b0642 0x93c04782ed035e 0x9ec01a80b5002e 0x18ac0c888bb057a))) (q (q (w 0x2c6c17b89548253 0x1db44ea899f1302 0x5c01a8c110ed6 0xab443443e38cba) (w 0xab442e4447908e 0x1db44cf8b1b1132 0xf8c223820d05fa 0xf8e32e82bd04f6)) (q (w 0x27544c082f712c5 0xab44328c110ed6 0x93c04783e31142 0x9ec01a80b5002e) (w 0x4a431581911176 0xcac0b284dc87c7 0x2e4200842082cb 0x1a940b2801b0116)))) (q (q (q (w 0x257c711863b098a 0x197415e80170696 0x4944ab881b11d2 0x1db4515876b13aa) (w 0xd4608876f0e5a 0x1e7c3bc82f71102 0x15d43bb8a910f12 0x267c6b186771986)) (q (w 0x255c60886210eda 0x25a4474891b18d2 0x22ec32e812907c6 0x128c13d808f0322) (w 0x5c127862b07d2 0x287a047c035016a 0x4a629e84f70452 0x23c0948227143d))) (q (q (w 0x2f6a025c04b002e 0x12a047cbf118a2 0x194458d404b9a32 0x5961e188ba8253) (w 0xbb4376853f1381 0x283c02580170d36 0x35ec01a41918c5a 0x81c44042278096)) (q (w 0x30644348db305ef 0x39fc43d82af0262 0xd4176824b049a 0x89c0c8804b002e) (w 0x7140e7894a87c7 0x14fc29b80eb011e 0xabc4e08bc91176 0x12c13d8035053a)))))) (q (q (w 0xf8c00b82270322 0x14dc749894a811f 0x354c0b440eb8a7e 0x190c324868b0452) (w 0x9ec43d824d01d6 0x5c04786270ce6 0xac40aa829d1176 0x12c01a80b50322)) (w 0xeb85da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760000004),(1,23576857594766550171230217),(2,69826572361793),(4,9887797121270665052173),(7,16711630906),(9,3173191286739557343248),(10,13208400238713586335751),(11,13422813249),(16,9740205143287027277828),(17,9740205152083120300036),(26,8523358232),(30,66498447197157976588894356),(37,1121520014957994049),(40,1139543212447015105),(42,16979828889),(43,314470925933212748697122897949),(44,11678236816),(46,126459139874987),(49,237708063293524588113074257929),(50,9002970484654403330196),(51,16782984223636575101623001793100513305),(55,101165338640532),(67,115459392512148),(71,1121513967644041281),(74,9150544431746722930845),(81,125906632245421),(85,792333613122143732613196783641),(89,5152356036371369114573956993056960),(91,9150598474942250319900),(93,7379557918178389729428),(102,16711852196),(105,986392784616775837),(117,1121500219587690561),(120,8117414157133615898764),(124,314474552636884617939814555689),(126,6510933288656862583106005081890857),(127,74961702711230522906091548),(137,30529029805962833669701636),(142,703177749821822150881258446868),(148,14020097521898996146236),(150,1153060609002799277),(151,129661463554701342867070988),(154,136352864329813),(170,1008911880453062808),(171,1144037463540572278),(172,77380587624864428395823292),(173,130307564798179),(175,124825206662251983023669283),(178,103907741499420),(180,8117522257818525302908),(188,1324083581899038754),(189,1117026863375687724),(193,572022029566877753),(194,963853889651154968),(200,1135044007979638849),(201,109958746939495),(207,28683296633139009825909550060605538817114374193156),(208,17613853133046236291952358486117171206),(211,9335183038959291433173),(213,30830486299435568262791184),(214,14093884494344469569567),(225,1098995420020310169),(227,96718677764131256136867865),(229,5152328796552606924261443448996013),(237,9003096601389707141321),(239,314473646385435442063478226985),(242,633902075796053851399440351440),(243,15436439719),(245,42540184510210216843025164645447368877),(251,4237311748179910415010745120905241682000461830),(253,9482774990002478055577),(254,9445872510601608519853),(256,742796666782169733297973993489),(264,14020088513049668526157),(266,132503030833310),(270,9445818464105129156753),(273,107598678099292685909925924),(281,1008876143438897217),(291,309521886228262383120697229360),(295,1121528813467541656),(312,855787295844155549),(315,37783433332437438158970921),(335,7748657933326583041130878101348381),(336,9445872510601272975533),(345,139104932864184),(352,9335178527111715979421),(353,14093884494345543311407),(355,140203706269883),(359,106115691405456),(360,138001259675772),(367,74961702693149045529255961),(368,69216611649737396645765144),(373,12254208430827876697316566099646881900430016746951068541435912),(375,111225344864159682825560109),(376,2292162369654711694153813472911389),(378,125908377100461),(379,1080899647985524776),(380,13208400242012188368963),(398,136903493378205),(399,1139547597875511324),(401,117110606168221),(404,107598235323386772274356229),(405,11953868503918762827780),(406,2150183033198643116711202311913476),(411,117110539223197),(412,136353803739161),(416,179226167279687),(418,14362935495),(419,15436677319),(420,15436792007),(422,1121522214720037048),(424,136347965202489),(425,1121521663151472668),(427,1121528813736173721),(438,2150173131189928875084353894891550),(439,114852565098911132782395437),(442,96718234826099057001693225),(443,134152029708441),(445,15705260236),(448,16979959961),(450,13208440776058035019846),(453,9003038045795639459993),(455,75566866786486915704725714),(458,73753035317191154599526564),(461,136349643186261),(463,136904567333017),(466,123315045777652445849600045),(468,9187528013328910950548),(469,14020088508101262155836),(470,1117021365549637845),(471,314474553079800153035560886345),(474,136343804321837),(479,12396644407632368042000),(480,12396716465226405969936),(481,103916398542876),(482,14093884496544566927454),(490,1008921229187940496),(491,1080978823225868432),(492,1126034062765236439),(493,314474552747727231760134938660),(501,136902151209124),(505,120960574849172),(509,14020088509751603241019),(511,14020088513048594620445),(516,9482702919763586662558),(517,14899929286),(529,73753367372096930460573892),(532,124826092304153396034289690),(544,124826276785104381853261853),(547,103906801942556),(550,83569393967144),(571,309521885785522502704942096409),(574,96718234970215894344990737),(582,12913153249393756520478),(590,1008928926708973726),(591,1144037465621479582),(592,1144036915530088606),(595,943348697831747054072993980513),(604,2039913),(621,13134568226422339960868),(624,963880277930213401),(626,123159665246233),(627,1139539913710731452),(628,619043772567286324618297909396),(630,633901773896676369315980083365),(636,2576175538829464428093153088872473),(638,74961702706726920056741949),(639,89466672332403930195853320),(642,136902620389448),(645,1121523315238412441),(649,17181909185),(653,3346855095777955409303014878740488),(676,37726371512884956802973384372658518878577282498566),(680,1067482317055295675),(687,7859173265745850376340),(688,74961702693182032287604780),(694,134155519828125),(706,71032841529075849917472932),(715,1121530463137636536),(730,13503584176538450182190),(733,9335169526510872682619),(740,1080995317913796782),(741,1144046262788374702),(742,1144045712696983726),(744,13134604257418583777347),(745,16711663804),(746,1144042962843959422),(749,1148557009912176828),(769,14765711573),(773,309517654655852345188011106340),(778,1144050659827548246),(783,111225861386506744732852297),(798,118211795812455),(805,76775977105069128902246584),(806,1139547610493231288),(812,9335169528161214668988),(815,11806208974137992618001),(829,1711436585126035516),(831,12752191637),(832,134153372106909),(833,107598678076772488548032553),(835,16711688349),(836,136352864313369),(842,1153060608667254972),(844,3449173),(846,2109620682314967801158933888106504),(852,139653010874516),(855,103907741466652),(856,2576145827663652890332513010057222),(885,1253512),(887,1135030259721871385),(889,1193490187418648580),(890,27038940060053916451888348754959870716608491257862),(891,1769950939722072068),(892,1787965338231554052),(893,19133372421795540904372709657602131270821192338341790843346950),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089787958356128956422),(897,12752191643),(898,3481897),(899,3514709),(900,3547417),(902,136903627423897),(903,3252489),(904,3350793),(906,3219725),(907,9924726655810712150020),(908,3350797),(910,14462598659850004201478),(912,14794640053176776130566),(913,3481969),(914,32702415028987189600061777988242621852080230498310),(915,3547437),(916,96716463916148333211934761),(918,3449113),(919,14765695186),(921,3416349),(923,3547421),(924,106115624018070),(926,3547433),(927,943341744073021281411797360665),(928,3252519),(930,16711647380),(932,3449129),(933,139105066270805),(935,3219755),(936,262463237744553761434945765380),(937,3350827),(938,3416365),(939,2535558722512516134796365530431500),(940,309521885785355860172880551948),(941,3187055),(942,38387674926352966432956457),(943,309521886228262385869476298788),(944,3383611),(945,3350845),(947,3350847),(948,8032775075259130370905942308388893),(954,3547457),(955,14499618272979467206722),(957,3252549),(959,3252551),(962,131403519107230),(963,1080989263283986472),(964,14610298737421724516418),(965,96716463925155532466659369),(966,15053020595190753755202),(967,8707894651364685938852),(969,68917073599646573250576412),(972,3416405),(973,134153036562589),(976,1148524020469555370),(977,140200350539946),(980,9003078578194030895252),(982,3514721),(983,1031445275242807497),(985,126035128867289459990167588),(986,3449189),(987,3121509),(990,111527760786504077349240902),(991,16644251734),(992,72845197015620544632070284),(994,140200283291802),(995,1126029114828562642),(998,8781695141208057897161),(1003,139105067270348),(1004,8043699254927570722989),(1007,1148547663124029610),(1009,34712057841093647893649775689919039503274707501062),(1010,138003474981012),(1012,118210453528729),(1013,140754200338633),(1019,85838345315541998721253396),(1021,16711319589),(1028,14430150854),(1031,9002839839025536671768),(1049,3006801),(1066,1053962173263609884),(1082,1031445275242733716),(1095,119989614136314952797143046),(1096,1099002568859410642),(1108,134155184283805),(1111,1153058409979617464),(1113,2576175539736601690325920241811501),(1114,1117018610058403901),(1116,14020088509751603519580),(1117,1523770),(1118,16711647269),(1134,11843886117762129264688),(1142,1098981125765046425),(1156,136905372770529),(1158,77380587624864427321819180),(1160,13134617770966043172905),(1162,881448370989410184924271812644),(1164,74962293187203561223266505),(1166,1121524415822626856),(1168,1008916274136915993),(1170,123158724780057),(1172,633901773896604304574043013320),(1209,732891031327367254858969456648),(1210,16712007864),(1211,123706736386205),(1212,14020088509751603200059),(1213,1135036313546424476),(1214,9445872513900345131201),(1215,262470492037476332791580901380),(1217,1126034062429577429),(1218,17181909224),(1219,3481957),(1220,25942680003081725013854013281011702741382419578886),(1222,1099003665753407636),(1223,12349390997),(1224,1139547060871864533),(1225,3383655),(1226,12349391001),(1227,1360025),(1228,77380144799411771899379857),(1229,140754200207544),(1230,140754200207513),(1231,3416445),(1232,3121473),(1233,11843372712352948125756),(1234,2535603287145631800695834573996057),(1236,14056711752231344865312),(1237,1818839),(1238,17181909176),(1244,122060220833990),(1245,37783322624931606324183069),(1246,1126034062429610197),(1247,1139547061073256666),(1248,2040040),(1249,1153058409308528824),(1251,122060220833942),(1252,63475342889754390510394874568748515446),(1253,96718234826097956214775833),(1254,137455329886421),(1255,120960574455877),(1256,134154714316984),(1257,111225344864159682825420845),(1258,3383679),(1259,7708197100478817945883887130083396),(1262,118211594469529),(1263,139101174431892),(1264,42540427933790804225179385271751507996),(1265,1153054008711544992),(1266,38388006967746293205008432),(1267,1126004373065261205),(1268,3121521),(1269,2535588436701712380475322606780464),(1270,16712007833),(1271,76776124665503221772820606),(1272,104465953988767),(1274,15975173134797358104608),(1275,1153058409979486409),(1276,2150158270771006118235229424582662),(1277,500914421643819640010762882085025894088710),(1279,136901815410841),(1280,137455329886357),(1281,134152767963289),(1282,1121522765482360981),(1284,309521886228190317278174355481),(1285,1099003667699794068),(1286,140754200355045),(1287,17181909236),(1288,12416393256),(1289,1157541660923265108),(1291,117108324352148),(1292,9445872500153832145069),(1293,136905573752989),(1294,125907034898605),(1295,136904567234744),(1296,9445872513899338105005),(1297,134153036562585),(1298,14295449750),(1299,9335178538109248176301),(1300,1135009364772757533),(1301,3416421),(1302,3023205),(1303,34155881083312061513310249),(1304,139105067155660),(1305,101165875511440),(1306,1148557006153941176),(1308,14020088509750529458235),(1309,134154714382484),(1310,14020097521898190503981),(1311,1040449725517078678),(1313,9371954913971772260502),(1314,136904768790712),(1315,9445881522748867313884),(1316,123158054535264),(1317,9445872513900344877253),(1318,633893310308972270357711093904),(1319,9003074085041173471428),(1320,132504104607902),(1321,106115422945430),(1323,14020097521899197530172),(1324,139105067114622),(1325,11806776430441095626784),(1326,1153058410181042377),(1327,140200283406486),(1328,16645005436),(1329,900825485100621888),(1330,1098999269787607188),(1332,138003609215126),(1333,9445881521098324631742),(1334,9408979025751650787518),(1335,1139547609217867929),(1336,9297996750854388424749),(1337,77078356178970719337283772),(1338,1126003273486426285),(1339,1126004372998037658),(1341,111225861386506744800010320),(1342,114852565098911131306205244),(1343,8707908163813708046537),(1344,1711436584052031539),(1345,136354744402037),(1346,1720444882952634419),(1347,94905362591999278646181930),(1348,111225344855152483302244369),(1349,17114325136),(1351,16711663765),(1353,1139547061341757658),(1354,12953575568),(1355,1153060609606779073),(1356,9003002017000365596873),(1357,9003096604688644874436),(1358,1098999270056042692),(1359,127006546272400),(1361,1085496718383702214),(1362,9408979020804519690448),(1363,136354474926105),(1364,1040457422299799716),(1365,1139531116543770772),(1366,1098999269653364932),(1367,9003042553245503996109),(1368,16711852220),(1369,311984466277949301900057903110),(1370,1098984424501346468),(1371,20771662175345689708212642910390583321),(1372,1157565308677783648),(1373,940942028867007175288410308644),(1374,118209849376921),(1375,63145550647122476612680803369643114532),(1377,128655344099495),(1378,732891937394506636878170759173),(1379,140754200461465),(1380,851263896349409304),(1381,118210252177561),(1382,881447463962981562626609618985),(1383,107598567396306945705582628),(1384,140754200461505),(1385,139104933019841),(1386,106114751766686),(1387,990895282853224588),(1388,64986884103286065670234272),(1389,1157564759191330942),(1391,14429913254),(1392,1143983578947199001),(1394,1157562001888608352),(1395,104465953374248),(1396,828750302635262088),(1397,125906699264148),(1398,2109531549120834369277268628602888),(1399,134153036562583),(1400,1153058410180968641),(1401,1139547611298857153),(1402,1139547611298537656),(1403,134153372139684),(1404,15436546197),(1407,1139543212782600410),(1408,96718234970215894344867865),(1409,12348547111),(1410,136905573761177),(1411,1153058410180960457),(1412,16711647396),(1413,117110606332061),(1414,117110606332057),(1415,1121501872814792765),(1416,17114800321),(1417,16711663766),(1418,139647976980564),(1419,16846127317),(1420,16980598910),(1421,14020088513050473963580),(1422,968380035106193552),(1423,1148554808472903864),(1425,886400735277397600362400391203),(1426,106115221536912),(1427,1121528813467541688),(1430,39881505214031994121470107920265191452),(1431,139104932921537),(1432,1098981125026775188),(1433,13423091849),(1434,1121514519010639965),(1435,14020088509750864994333),(1436,1148550411634647238),(1437,140754603065531),(1438,14093884498194169839678),(1439,8117409660681015500948),(1440,16040427691),(1441,103916398510108),(1442,138548465336348),(1443,881482825485949666296330518564),(1444,111225344855152483302449200),(1445,1080989263283986477),(1446,15385147574505182167100),(1447,968375085693083784),(1449,1035945574925262912),(1450,1044956623343788230),(1451,121510733471942),(1452,77380144830936419401334960),(1453,5192928282917156301120313385943213),(1454,9298154428528259072029),(1455,118211795796121),(1456,96717644530287598515855377),(1457,14020097521899197399100),(1458,139104597057689),(1460,2292174757820739162940200003551238),(1461,1058450378654703789),(1463,122060220711065),(1464,9408965508355698909374),(1466,1153061707172241598),(1467,118210252177567),(1468,1022603459960732928573298237541),(1470,120406859235476),(1472,9445818456959444811977),(1473,14429962424),(1474,14020088505352818630716),(1475,14295728312),(1476,136904768659609),(1477,837764099160416317),(1478,9187519006129589387428),(1479,111225344823623436009480237),(1480,1121528261026644032),(1481,10957874945921974403120),(1482,111225344855152482161369129),(1483,16980582593),(1484,12961311744027297408778765592730583044),(1486,77380587624864426986274989),(1489,1144037459110830105),(1490,9445854496203099398328),(1492,109956867358745),(1496,107598567364772951415431204),(1497,1053962173263904832),(1498,1157564209166270528),(1499,732891937394475107832152924165),(1500,107599010140684363212816420),(1501,732894658104826098746225098777),(1502,2576128492272046993798200480104454),(1504,1139543211641413805),(1505,9187550532427432140966),(1506,83572883161112),(1507,14093884496544566927422),(1509,16644218908),(1510,1008892082800304153),(1511,137455329886423),(1512,16980123801),(1513,11678310503),(1514,123159665344664),(1515,17181942009),(1518,39881505253646075378602276717037191209),(1519,76775645036654204836135110),(1520,15503909065),(1521,16711868606),(1523,136904634204310),(1524,14093884491596093177915),(1525,963875879883808832),(1526,134152767832125),(1527,1121526065091354788),(1531,1080987063388119065),(1532,881448370804924729788666847273),(1534,1135043999657599035),(1535,117110941909140),(1539,1121497472821461032),(1540,140204578652364),(1542,39881505392295361069859471213501808681),(1543,1153060609606779037),(1544,96718751334931471333040153),(1545,136353803837465),(1546,136905574195393),(1548,1121528812662235320),(1549,139654621479031),(1550,1116976274834137129),(1551,123151006892057),(1553,140754468937912),(1554,128657491853352),(1555,96716463916148333211803673),(1556,139100904849436),(1557,1117018605561937948),(1558,134153372139668),(1561,136904701681848),(1562,139104932307092),(1563,19084350964911919489200982051461658190515723205085250197856262),(1564,107598678076773038303813667),(1565,864785694038827049),(1566,77380144799411771899748512),(1567,96717644530288698296041497),(1570,125906699264157),(1571,14462814868371346866222),(1572,12752044187),(1573,16711647387),(1575,732891939054749633958316810245),(1577,12953567382),(1578,564532698138107373520033136656),(1580,1657386792527921231),(1582,14020088513050473832525),(1583,1121530463070421176),(1584,106115556016156),(1585,792315780876008606474164346905),(1586,9482653343878499565664),(1587,1008910226822627356),(1589,107599010100150317097525289),(1592,96718751334932021089001513),(1593,96717644530287598515912729),(1594,792310943992116007042155880473),(1596,1153061708514549982),(1597,1711436583582261277),(1599,107598678072269438676475945),(1602,144294678971621859886364232303472342573062),(1603,137455329886427),(1604,309519165702428369790238531609),(1606,309519165554800374005033672729),(1607,136905573761181),(1608,16711647389),(1609,134153372016804),(1610,9482747966750614061140),(1611,16711524509),(1612,16711450772),(1613,1148554809546907849),(1615,136904298897601),(1616,16711983305),(1617,2535603292889062637183731960750121),(1619,1121519458960375836),(1621,9445818439364708245664),(1623,2535603292889062664220725840838716),(1624,14093884496544365551703),(1625,314474552046588807581108772889),(1626,309521885896220999688657412137),(1627,134152768037021),(1630,2097401),(1631,2535603292889062664220725840674864),(1632,2576175539736601717350269737992240),(1634,9445881521098995515567),(1635,869298644414054428),(1636,8117414166479666126993),(1637,2535588435189964634488698168541216),(1638,124808865546388),(1639,1148541614467752134),(1641,7859182271293958594710),(1643,76171514163677233965932569),(1644,38387305919409498479984711),(1645,1157562006384918624),(1648,1126004373065261213),(1649,128654404575399),(1650,9482747975546706886752),(1651,1121501870868135980),(1652,17181909145),(1653,11843372712352948256828),(1654,309521886338996882511407456288),(1655,3023169),(1657,96717644530288698296041503),(1659,1157562001888378944),(1660,9003038045797384519828),(1661,89464679944441726964629529),(1662,140204713124024),(1663,16711360573),(1664,1031441425005576340),(1665,2576168111189487141387865214869552),(1668,125359158362309),(1669,16711991449),(1670,1148552060566388923),(1673,1144036915530088609),(1674,140754200436965),(1676,16980582625),(1678,886400735498763035597200875593),(1679,140204444491929),(1680,17181909205),(1681,1126034063033688274),(1682,136904768659640),(1683,1098999269787607236),(1684,9408961008055680303288),(1686,96718677547956825762431021),(1689,14093884494345342271579),(1690,1582216129874555527191914881269764),(1691,314473646385435442613838135344),(1695,9445818464106941358256),(1697,40545774544665063296724337208698093628),(1699,77380587633873826204000444),(1700,633898146455031147735266369681),(1702,38388006967746293205008420),(1704,14020088509751536091181),(1705,1121517267924459668),(1706,114852565071885135562563644),(1707,614092012852929720479681036489),(1708,56825859922511189674983568),(1709,1085496718316462281),(1710,9335115478367811158212),(1711,1053968221517553861),(1712,25390246441303525124259844),(1713,1711436585059000380),(1714,777463219196379063835288641562),(1715,134153372139673),(1717,1416267480067549217976298903756539765817999366),(1718,114852638899398225428971549),(1720,128106528039079),(1721,1153061707440677054),(1722,1139547057851195455),(1727,115154538258862062290378790),(1728,14056991003448674394150),(1729,14295769245),(1730,828757450199113881),(1731,38388006967746293205270566),(1732,9482747966749674209344),(1733,1157562000948854848),(1734,1157562001888510016),(1735,13208440776058035019814),(1736,107598678099293235598630948),(1737,13134644792563942072356),(1738,9445602263834016809136),(1739,9482747966750479515712),(1740,9482747967849185853504),(1741,9482747976645279006784),(1742,1157562008532287552),(1743,1157562001754292288),(1744,134153371885716),(1745,7822284272946888998961),(1746,9482747944760381505580),(1747,96718677547956825762406441),(1748,9482747982143776850032),(1750,128108541304969),(1751,139100973129882),(1754,136901748301977),(1755,1121512865984577580),(1756,13577880060690826919984),(1757,314474553079809160784839671856),(1758,114857140193205128579154028),(1761,13614260143429065211996),(1762,55615273738279747003916336),(1764,37783433377474536360345636),(1765,134152767832101),(1766,134152766922773),(1767,140200283291799),(1768,124809335447703),(1769,8707908163812835491988),(1770,2393604140929220610521119094079558),(1775,14056991003448674074683),(1776,130871274849560556856459300),(1777,14765695133),(1778,1139541013557977306),(1779,13245334264205453803579),(1780,106115422945446),(1781,139104127590618),(1782,136353602519124),(1783,107901241636127014692552764),(1784,77380587633871627247648941),(1785,1031441426750709908),(1786,14026997897),(1787,9224430486133851660442),(1788,1144036915731415198),(1789,136355147104460),(1791,1148554808472903833),(1793,1126004372998037661),(1796,1098981125764915353),(1797,1802453),(1798,77380587633871627650687164),(1799,633901773675229847294701453397),(1800,1157561452132696160),(1801,1139539363418030293),(1802,1157562001888378887),(1804,1157548810836099116),(1805,9445872513900344877244),(1808,1080989268317118505),(1809,131956832239721),(1810,900825485100638272),(1812,14093884498192760496190),(1813,1080987062314213425),(1814,1135043461647204461),(1815,1148547112965415122),(1817,107599010140682712871411717),(1818,125358553669749),(1820,2535568624824531810044838058237984),(1821,136903627317287),(1822,9335178538108174434461),(1827,1144031965982154816),(1833,134151425695892),(1834,14295769276),(1835,905319193217540233),(1837,1117002665797935145),(1838,117661166739541),(1839,9224403481030506987717),(1840,1148555909058437317),(1842,77380144857966264442298513),(1843,9445818464107210014865),(1844,76473302856242410617045036),(1845,1117025214645706970),(1846,1117025214645616684),(1850,106114550341785),(1851,1148522371202113693),(1852,1148548761561784510),(1853,77380144848956864553558161),(1857,1139544861915799762),(1863,65803276476886850673590164046534123526),(1867,16711647385),(1868,16711450777),(1870,118209849270420),(1872,136353803935829),(1873,1253479),(1874,13134644787066249257001),(1875,101165808427156),(1877,1099004217455616148),(1878,125908377215124),(1880,14765695124),(1882,1761433),(1883,136353670176865),(1886,314474553190431056988847144989),(1891,136904701452441),(1893,9297996777242667491372),(1894,9187541524128665870537),(1897,139104396091610),(1899,13134824933800324931652),(1900,628947291221060611174136553533),(1901,1098979475759276185),(1902,76473782561661419192287405),(1904,14647093138680357363716),(1908,886400735498763035597200678959),(1910,732891031327407791653662302216),(1911,13135108664975163940900),(1912,136343804387353),(1913,9224489034028586328092),(1914,124806113878183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c440805710fd 0x18ec352405790d2 0xbc43b5895f13aa 0x2f746068b2d187e) (w 0x26e423f8057049a 0x5a4693832106aa 0x14f429f85370d16 0x19cc13d89c1141e)) (q (w 0xabc00b808f0c4e 0x2d41588155179a 0xaf4176804b006a 0x64414e88bb0cba) (w 0x7b4547404b81d6 0x5fa02bc255131e 0x263c02b808f8b2e 0x12c00b82550e8a))) (q (q (w 0x15c0bf404b8c5a 0x186c3974057931e 0xd846fa835a81d7 0x28417541918666) (w 0x5cc0c081870492 0x18ec28e84c50a02 0x716197837a8143 0x6420e7c2551409)) (q (w 0x18b43cd41918a7a 0x250c2088034844f 0x3fc05b42eb8096 0x30da07fc863113e) (w 0x207447580350422 0xbc6328804b123e 0xd0405c81870a01 0x3a3c070877f0026)))) (q (q (q (w 0x1c2439b865f060a 0x1f9c3f989930eea 0x4941ff808d08aa 0x93428e8277016e) (w 0x207400b834b006a 0x12c27e8651123e 0x258444184c50c76 0xaf415f88bb17c2)) (q (w 0x12c49a8959056e 0x9aa009c01707fa 0x5d424681a1084e 0x1c942808b3d0b62) (w 0x19443b0899313aa 0xd043d582810c76 0x207448f87010f06 0x5d600b834b0096))) (q (q (w 0x5d43f38d6305e1 0x197c63882fd184e 0x18ec0c184c5006a 0x2c8a0bac2810a3a) (w 0x1e243bf86f90682 0x8445b18d63088a 0x264c515899f0652 0xa040ba876b0eda)) (q (w 0x3e428e80ff1176 0x207447580170696 0x12c3118651123e 0x60c65984c50946) (w 0x258444180350c76 0x12c49a895917c2 0xbac009801707fa 0x2a9c025893512da))))) (q (q (q (q (w 0x4e0258935006a 0x338430b866f1aad 0x34e31b829b01a6 0x7fc44f82990395) (w 0x1fcc3ba830503e6 0x34c431812507fe 0x220c45a853b049a 0xadc15e88bb079a)) (q (w 0x194400b80350d36 0x3fe025800512ce 0x2cf20bac04b06a1 0x26ac4b0847f0c76) (w 0x1dac4ea82eb17c2 0x3fc02580171b4e 0x5ec025888302ea 0x5d465988630c6e))) (q (q (w 0x24d402580ff006a 0x2a9c025896d0026 0x4e0258035126a 0x27c234829b01e9) (w 0xac08d812510c6 0xa2c0ff8759060a 0xd415e88bb1106 0x1dd40ba80130ca2)) (q (w 0x25b41458a3d0fe6 0x3e4441402b8096 0x12c4b681750056 0x2dac1d68e0a8057) (w 0xadc15e88bb0532 0x10fc70540f98096 0x1db44cf8b6301ff 0x158416f82ff02f7)))) (q (q (q (w 0x5d44b68621006a 0x12c015889f01f2 0x5ec608402b8026 0x22ec1408621006a) (w 0x25b40ba80130056 0x15b4431402b8096 0x12c00986390056 0x2e1a015c04b12b2)) (q (w 0xf843d740f98532 0x5ee2b9867b087e 0x4c0c1c0971d59 0x220a015c02b002e) (w 0x25b4328803508ee 0x686025802b129e 0x382c0e5c91912c1 0x31cc3bf83410142))) (q (q (w 0x264c3ba89671d1e 0x1fcc4a18ded09f2 0x35b420a88830fce 0x254431835108a2) (w 0xd2c15b82bd1176 0xfa448f881d002e 0xd4015894f0262 0x4c31c896d0c42)) (q (w 0x28602581a1113e 0x27c4ea8e290c29 0x3af461f88630ed6 0xd434d80a102ea) (w 0x1884015894f0026 0x157a050c04b12da 0x218c04a80f91796 0x284140828d1176)))))) (q (q (q (q (q (w 0x12c4b681a1113e 0x25602589590026 0x19ec2ae80971ba5 0x14ec069886308a2) (w 0x1db44cf817b12ce 0xbd444f81ff18e6 0x253c15b82bd1176 0xccc4b688b50056)) (q (w 0x4c04a8883049a 0x28601a804b002e 0x37b4069c09707ed 0x30fc3b589d51c52) (w 0xd4441824d0142 0x22d4015894f07d2 0xccc31a804b12da 0x4e0098017012a))) (q (q (w 0x18cc6ba8659154d 0x144b38013006a 0xdb2015c04b126a 0x37ec06480310a8a) (w 0x104408e80e101ca 0x12dc21f846b08b6 0x23448f88eb08fe 0x258204ac7330946)) (q (w 0x28631d8c1b17c2 0xed417d40f98d36 0x1b6c09280950eda 0x173204ac27b079a) (w 0x2a4c2f9868f0cc6 0x2934247804f00ea 0x5ee36d84b70982 0x16cc064802d1909)))) (q (q (q (w 0x1aac07080e5023a 0x1dac3b689d50e66 0x37ec1da854505f6 0x5ec21f846b08b6) (w 0x10444a18be112c2 0x22ec44f80f9012a 0x196413d829d055e 0x1a6c17683cd0b76)) (q (w 0x20744758017016a 0x5d40028967123e 0x37400986330056 0x24d401a808d024a) (w 0x3e4119402b8096 0x12c49a80170056 0x196405082328057 0x18cc01588630562))) (q (q (w 0x259c00980170d36 0xae0258935000a 0x18c430c8a990fad 0x3ac4e6409588ce) (w 0xac04a84670c62 0x5e00b804b0026 0x10544a180970d51 0x253c01a802b0d36)) (q (w 0x10544a1402b8096 0x5e00b802a806b 0x2162015c2531595 0x2f1204ac8b10536) (w 0x28642182e1051a 0x3b2c07cc28b14e1 0x5d610a81cc823b 0x28c20bdc66f1bed))))) (q (q (q (q (w 0x162434841a18cc6 0x8ce32a8a7c8423 0x8ca135c4530755 0x1b3c53542338c46) (w 0x227444a866d057b 0x29aa15fc8a3112e 0x31944a482df8cda 0xafc575893d12ba)) (q (w 0x2bac1a9895885c3 0x9ac2ba82e085d7 0x385416f881285c3 0xb7e40e8821102a) (w 0x236c31686c914b9 0xbc647588ef11d2 0x253a194c3c30e89 0x25fa05bc329016e))) (q (q (w 0xca61198a8102be 0x23841a8c6cb14d5 0xf0c3c9894886a7 0x149c2b58aba86c3) (w 0x2c240b0816f06c2 0x2a3c5e543618786 0xdb615b841b016e 0x29aa1d5c07f14ed)) (q (w 0x228c44b88951c32 0xffc062864f14ee 0x1154399899f01c2 0x1e0038022875b) (w 0xb2c02081050172 0x1bf43c487650e1e 0x1cd434c83ed0636 0x29dc17080c501c2)))) (q (q (q (w 0xadc43483ab0532 0x8cc04682650c46 0xfb2011c4550cf6 0x65c34c8329070e) (w 0x1cd40c581870036 0x38405c82730e62 0xafc08081050532 0x82c1068ab305e2)) (q (w 0x181c30486530046 0x188c1ff867b0c9e 0x1cac16f841d08aa 0x10441d6876d060a) (w 0xdb404682650836 0x2aca011c017056e 0x384072810100be 0xc1401187f30e6e))) (q (q (w 0x104416f83ad0eda 0x23415b80170836 0x8e132836d08aa 0x5c20d84110759) (w 0x74c182405f811a 0xdb402f876d0046 0x10445734023856e 0xadc011824b049a)) (q (w 0x218415e885a8047 0x99414d809510ce 0x238415e88e880bf 0x221a062c8e311de) (w 0x20140fb41878cda 0x1ae20c5c1ff10de 0x15ec33d41f79572 0x62e31182330316))))))) (q (q (q (q (q (q (w 0x2d0c0c387451de5 0xadc0c3827500fe 0x8c0ff80171686 0xafe625896e857b) (w 0x25bc2bb890912b9 0x19b433b895312d6 0x29ac4a142e18c9e 0x2ae450742f19c22)) (q (w 0xafc178862d0653 0xb8402f82751492 0x8c31182b7002e 0xaf4182876d133e) (w 0x104165405f8836 0x15ec66540418086 0x17a021c62308a6 0xd44431405f8822))) (q (q (w 0xa6c04a886710b6 0x2dc44a1409584ca 0x10401942bf929e 0x21bc3c687190ece) (w 0x6e40da800b04ca 0xadc04a8273032e 0x106182876d0eaa 0x23ac471835311dd)) (q (w 0x1040b1897f0597 0x65c0dc81b50016 0x5c16f809504e6 0xc143b68755056e) (w 0x38e433b864f0822 0x3544021805f0ae6 0xc143b6899f0466 0x1060118623057a)))) (q (q (q (w 0x1cdc07081011565 0x74c22a808d0fe6 0x2e400383ec80bf 0x1cd420e872d0d32) (w 0xe9408280e50e22 0x19ec0c586090366 0xb2c02f823307fe 0xadc00b82df030e)) (q (w 0x115404682650c46 0x8c0ff82050082 0xfb420e832c800f 0xbc3278609018a) (w 0x267c072823307fe 0x15dc2b487330f32 0x10c665876d0ae6 0xadc00b8007060a))) (q (q (w 0x115404680230c46 0x1e208841b0082 0x1fc11a862d1de5 0x92c0c38b4304ea) (w 0x10e0fb82be8083 0x9e202fc55719c5 0x904021805f0106 0x220a021c88714be)) (q (w 0x7742ec85171382 0x394080802d1566 0x1fbc39b872301c2 0x10c2b9867b0fe6) (w 0x6bc13282b705be 0x1ae2021c455011a 0x104402140959682 0x104179824b030e))))) (q (q (q (q (w 0xadc0118007049a 0xca003c41b002e 0x2e0dc81b50016 0x25ba011c29b1ced) (w 0x184433688671436 0x20c5898ef28087 0x2e615b804304ea 0x20c35c805f04f1)) (q (w 0x95458986cb0482 0xa6c4338bcd10c6 0x5c0d780430172 0x10e0038125056e) (w 0x11b401d80f1167d 0x254c45188670baa 0xf0c336866f0ce2 0x2e60418b128077))) (q (q (w 0xf0c13a80b71796 0x5c021803b016f 0x4c4092811b056e 0xa3405b4007800e) (w 0x10e15b80070516 0x219c4bb81a504e1 0x19b401d89531146 0x9ec15b80170086)) (q (w 0x106c003828b051a 0xd44208890a800f 0xee00b89270cda 0x247c01d841b121d) (w 0x2b5a003c2b7000e 0x1646fd846d0072 0xe62e085b912ee 0x25844ac863707b1)))) (q (q (q (w 0x176444185210a4e 0xff415f85a50077 0x1fbc391803a8087 0x16942b982070cee) (w 0x128c1fe82bf05e2 0x188c00b8c13113e 0x10a01dc6570502 0x2baa05bc67713d2)) (q (w 0x83405b8e2d1796 0x29ac44182f10d9e 0x188c339801707fa 0x2de15684a301ba) (w 0x1ae46b984990071 0x128c70889670d76 0xec05b8c128073 0xee45d86570502))) (q (q (w 0x2a9a05bc24d18e9 0x272c441403b8076 0x104455384a305e2 0x218c63d87f30eea) (w 0x22ec14080170076 0x7bc284817e8077 0x1ae412a89850482 0x103443d40c58d96)) (q (w 0xec0628be310f2 0x112c4d180b681c3 0xa04311894d113a 0x14ac39f40e58cae) (w 0x1dd450f830511f2 0x19dc37d87f31292 0x238c40a88970ae6 0x394646820d121e)))))) (q (q (q (q (q (w 0x93432b82810c46 0x282463385d281cb 0x3940d78bf7191a 0x5cc32b8cbd0d92) (w 0x31407082550482 0xaec15c82b70076 0x221a01dc0071176 0x1cfc4fa40c5802e)) (q (w 0x228c2b986770fe6 0x28241068867196e 0x145c4b580c5049a 0x188c32386490dc2) (w 0x316140862d002e 0x9040b988bb0cae 0x2e8c00b896f04aa 0x1c15b803b002e))) (q (q (w 0x25dc23689988077 0x954365864681c3 0x2c424a8a6881e3 0x25da082c03b0203) (w 0x58e35e84bd0b82 0x7fc2f98593113d 0xab40b8417f83e6 0x18440788c12830f)) (q (w 0x2a9c082c03b020a 0x6ce3648a0e8317 0xec308818b17ee 0x3234441418b820a) (w 0x325c07241b9929e 0x307c6468a0910b6 0x6e412a824102e6 0xadc082818b0b9e)))) (q (q (q (w 0xaec15c803b0c9e 0x58a072c0071176 0x17ca082c3c908da 0x12643598163842a) (w 0x1074482418b8d9e 0x22fa0dcc0b5049e 0x9040b98017018a 0x25bc00b8ba304aa)) (q (w 0x1c01d864f01ca 0xdea003c2b7002e 0x1b0465e403b8b72 0x149c0b5818c818b) (w 0x74e3628e0e81cb 0x25b44a8862d01e1 0x29b4062894e83ef 0x2f5468c8942840b))) (q (q (w 0x106c0fb874b040a 0xadc00b83e9016a 0x383a003c411000e 0xdea102c6330562) (w 0x2dd470d86910a96 0x1d12127c6b90d26 0x2e413a4271968a 0x92477a8d0c8173)) (q (w 0x9d47018083010a 0xaf6160837a810b 0xafe31686c1049d 0x253c14486c51219) (w 0x2bba165c27b10c6 0x5c4b742df8c66 0x251c15b8be3000e 0x1e2088007002e))))) (q (q (q (q (w 0x1f8a170c2b1191d 0x30f2119c26b0466 0x1adc2dc837b08da 0xbc633686ba84d7) (w 0xbce2b98c2b1c59 0xbfc17e81210465 0x8ce17182f08243 0x4064a1810114d5)) (q (w 0x11746fd866904d5 0x3864bb899901c2 0x12f401b807903a1 0x38b421f889f02de) (w 0x19dc33c855d0ae6 0x83417e876d133e 0x195c4bb80e112ce 0x40445d82e71516))) (q (q (w 0x125443188830466 0xbcc02140799286 0x10e132866d05c6 0x15cc7168c45113d) (w 0x10c45d86570cee 0x1db43b8899f0e46 0x3844367820d05fa 0x1c00b84a300f2)) (q (w 0x250c43188830c46 0x1e61718ce08087 0x269432786571176 0x212080c007129e) (w 0x21633687a305c6 0x15dc4ac81db0269 0x19dc2ae818b113e 0x5fc17e876d133e)))) (q (q (q (w 0x37ec08283c90d66 0x173c01c86170cd2 0x35cc45d86570c46 0x227c04982ea8073) (w 0x267c33b8b1b0ae6 0x259c10682fd0eda 0x4164318623000e 0x7cc0bf8b5b113d)) (q (w 0x17ca09ac2fd1b4e 0x19e42ae843f1992 0x4d43b6899f0cee 0x3841e984910d6a) (w 0xe41738a8b12ee 0x22ec32b88830c46 0x22ec32b81050d9e 0x5c0808043010a))) (q (q (w 0x25b44318883000e 0x10e4d486768073 0x259c7088b810d11 0x19dc33c8573087e) (w 0x12546d3876d133e 0x253c31180171286 0x2160038657134a 0x3862c5853b0bd9)) (q (w 0x227c44184110109 0x218c14d88bb055a 0x307a01cc03912da 0x40601c808581e2) (w 0x8a082c2e30481 0x33ac3c5402385c6 0x2694653894d0ae6 0x6cc01188bb0cae)))))))) (q (q (q (q (q (q (q (w 0x4d6311800701e2 0x4d4078841b10b5 0x7da01cc0390202 0x14fc69441018946) (w 0x5fe2908acc826b 0xe601c81010ddd 0x30a442485db13c1 0x346443141018d8a)) (q (w 0x5c01c86c5040a 0x7465078aa68317 0x62c0e886c1154d 0xb8c12740398072) (w 0x3bc401c418b8546 0xe4125864703a3 0x22ec32b8cec83b7 0x8c44086230262))) (q (q (w 0x2214423887b180e 0x74436086cb0d92 0xe4125824d03b6 0x15fc3ef4039800e) (w 0x76e24a89aa83a3 0x3c40fbcaa71826 0x1b2452e8924840b 0x332a119c20503ee)) (q (w 0x189422a824f8ad6 0x33f43238ce519ae 0x24847158a1f1382 0x5c01c8125129a) (w 0x7dc12a8233040a 0x33f444240398836 0xe41268084840b 0x76c553403983ee)))) (q (q (q (w 0x482042c0390c5a 0x1eec3da87750fda 0x268433d4121800e 0xe43168c1283b7) (w 0x18b45304039810a 0x18b431b8958810b 0x8ce21984a083ef 0x2e8c01c80170371)) (q (w 0xe44b780170072 0x116c2ea41b9802e 0x9ae3498a190b0e 0x195c22a8361117d) (w 0x5fc58d867b1146 0x165c4ae89650ad6 0x267c20e89051942 0x48444383750eda))) (q (q (w 0x9545078ae50c46 0x23bc4938821000e 0x25bc25181b912d6 0x5c5d18039002e) (w 0xe44b7862d0072 0x5c01c8ae1002e 0x9ec03c88628073 0xa0445d866d051a)) (q (w 0x486303891480f3 0x19b403c82e30171 0xe413d82811176 0x22ec03e8a5e8173) (w 0x25b45fe82550e8a 0x2e601c827b0172 0x9ec04281d3154d 0x5c05c86730072))))) (q (q (q (q (w 0x21420d82ca8373 0x2e433980390372 0x189c360818a8373 0x2e400b874b0372) (w 0x9f420d8e688317 0x1a442ed818b1176 0x1b0434984631c7a 0x5c3a5803904f6)) (q (w 0x62e05c81b90c4e 0x9ec0dc82e3057d 0x5c05c874b0072 0xc0c46e86b683a7) (w 0x2f3410685270856 0x211c430885d10aa 0x289c51085870202 0x22ec5c5827d04fe))) (q (q (w 0x157434985db000e 0x6e431386c10d22 0x2e43a5803904f6 0x1e0e9818b002e) (w 0x220a020c2e30081 0xa0413e8885063e 0x297a020c0411176 0xa3445d888505be)) (q (w 0x92c126804104fe 0xe413d8017000e 0xe413d8c90800f 0x106003801712de) (w 0x9ec56d826b0541 0x18cc14488a305a2 0x104433828d12e2 0x2e8c00b80070072)))) (q (q (q (w 0x25ba020c007002e 0x18cc13f886705c2 0x10445f828112e2 0x1e00b80070072) (w 0x21da01cc6cb1335 0x3452020cc0f08ea 0x18ac07840b98d92 0x13a2078c00710ee)) (q (w 0x95404f823707c2 0x39841fc41018c56 0x10fc04f83e10202 0x318c3b6899f0cf6) (w 0x2e444080f110f6 0xa2c00388770c56 0x15cc05c888081e3 0x14cc5a340b981e2))) (q (q (w 0x27dc69487b510e2 0x36f444087ed0d92 0x195c43d8ab7040e 0x8dc45d803902c2) (w 0xc7412a809f1616 0xa2c00388770c56 0x2e443e86210aee 0x2d3205cc883110a)) (q (w 0xbfc45d876d0cae 0x21a2078c2b705c6 0x1b0402040b98172 0x1c44180b90cc2) (w 0x15cc0ed8c628083 0x18c47068d468173 0x62e6af84228203 0x21da0dcc4510171)))))) (q (q (q (q (q (w 0x220c69081d3800e 0x220414481b883b7 0x211c434888510f6 0x76c36086cb0d92) (w 0x351a020c0411106 0x24ba0dcc6311be2 0xa6455841db8ad6 0x9ae0e988830082)) (q (w 0x333c64d8a0d068d 0x107c43842a18d96 0xa8443d8255143e 0x6ca150c1d31106) (w 0x6ce0e988830c56 0x37412a84471615 0x4940788be28547 0x6cc3c382a3108e))) (q (q (w 0x6bc150887d0c42 0xa0444181d30082 0x3c6442826b1176 0x95401c841510f5) (w 0x3c443c81d31106 0x161c22f8c2481e3 0x19842ed86910d26 0x21dc15786270d82)) (q (w 0x1c020888301e2 0x19b404a87c48083 0x3c61288240812b 0x6ce35f86cb0939) (w 0x74e0a68e7502ad 0xb344b8801711ad 0x154c35f426b85c6 0xdec11e86690c3a)))) (q (q (q (w 0x348a11ec639142e 0xec37842a18cd2 0x1afc35d847508e6 0x5c407381748077) (w 0x27c3cd8323047a 0x19a430e85590a9a 0x11841bd83e10c72 0x11a401d417588e6)) (q (w 0x154c35b403b88c2 0xf840ba861d0de2 0x1d1423484751b06 0x11cc230837b013e) (w 0x1184234849d0c72 0x5d41f087c682eb 0x5d6230847306f6 0xa8e23984611811))) (q (q (w 0xec0888115142d 0x360c151817505d2 0x350a01dc09f0e8a 0x25644b68e2d00f2) (w 0x854711863911aa 0x130c2a68559039a 0x285c30e817101ce 0x2c433482a10f8e)) (q (w 0xec1ee808706f6 0x27c31c87450646 0x11cc23084751b06 0x127203cc1870077) (w 0x21c50b823d0162 0x11cc2308469013e 0x8da01dc03b01d2 0x18e404f803b00f2))))) (q (q (q (q (w 0xec717837a8077 0xee1f0847308c2 0x235c44582851149 0xec6f14079823a) (w 0x21e0ff82f68077 0x137a073ca8b0d75 0x2dc303876d1456 0x18840b5857708ee)) (q (w 0x222c0b5886c81d3 0x15dc55d411d919e 0x227c36c888a82eb 0x25c5984187802e) (w 0x8f62948c6a839b 0x27546c78b03178d 0x80c07242a19326 0xdc41bc85a281cb))) (q (q (w 0x6640fa81b48547 0x1c9c100898903eb 0x195c33e87f30e6e 0x114414186210aee) (w 0xde42cf42bf824e 0x160c5d942cb86e2 0x1a4c3488e1b08be 0x24e4003884485a3)) (q (w 0x367c45742df802e 0x95402b42e191a6 0x192c6b88a4280af 0x287c38680ad19fa) (w 0xb842e78beb0566 0x95415988cd0ce6 0xbae29e89ec85c3 0xbc609582890609)))) (q (q (q (w 0x1a92179c2a915ed 0x40e16282690206 0x297a17bc3d10be9 0x1dec3ca430384aa) (w 0x194c2b28674863b 0x15cc147867a863f 0xcb66da884c8647 0x222c339828f00f2)) (q (w 0x114419688a480f3 0xcb633b867b0cae 0x229414389ff1099 0xcb413d807911da) (w 0x233a03cc2610c5a 0x188c31088c9073e 0x236468f88cc865b 0xcb467f8a5700f2))) (q (q (w 0x55c74e8e4680f3 0x1064466432d84c2 0x372c3af43519186 0x33fc3288ce91b3a) (w 0x347c46c82610c5a 0x233c461809106a2 0xd4c15988d686a7 0x55a1a8c26106a2)) (q (w 0x33f446c863b0566 0xd4476388d104c2 0x4a40c08d7e86a7 0x18ec6a689e50b56) (w 0x347c59388d911a6 0x33fc76388d104c2 0x236431d815686c3 0x2a2c02d819e82af))))))) (q (q (q (q (q (q (w 0x23045a9802b056e 0x14020cfc80b118a 0x10341a088cb1c76 0x21340cf80010f06) (w 0xc9c4768d85114a 0x135c61c888b02c2 0x1ed46358e331b26 0x1f9c3f687611326)) (q (w 0x4d4469856b00f2 0x33fc1b088cd02ae 0x1474262835311ae 0xd2c763886d11a2) (w 0x2304467862506a2 0x6130862d1016 0x55e4668a6305d6 0x11fc5b7840f1195))) (q (q (w 0x2d8c3f389d50d42 0x194431d862319fe 0x23441ab88d30b56 0xd1c4618d1f11b2) (w 0x40ab8c33143e 0x5bc6c2419f84c2 0x30ec2b98cbe8683 0x115442683411116)) (q (w 0x145c43685ab033e 0x192446888d30ca2 0x347c619835711b2 0x18b467f862302ae) (w 0x235a0abc00104c2 0x6000815705c2 0x98467e82b30659 0x55e00088c9013a)))) (q (q (q (w 0x364c4688ec71c49 0x3a7464c88cb02c2 0x15ac03c87ed0f6a 0x266c1cf8d8d119e) (w 0x984466832d0d36 0x235c00088c9013a 0x1940b8407982ae 0xe7c43688cf06c2)) (q (w 0x274130862d1932 0x55c46b80011192 0x10bc30e406580f2 0x234c29c864880f3) (w 0x23220abc2550c5a 0xace6c5819f8836 0x2132170c7b71d49 0xacc415432d8536))) (q (q (w 0x2cc46542b380ca 0x55c032882b082a 0x1b5412a82b31832 0x367446986c91b16) (w 0x1ae40f4855a8167 0x2ce0598cbc82af 0x7a612d80ad14bd 0xd1c20988091195)) (q (w 0x14bc29e88cd1186 0x2a745d942b39382 0x16542c184eb0d1a 0x1b5c0d3868f05a2) (w 0x18ac4e082b308ce 0x17642fe87bc834f 0x140a159c5ab1982 0x136a0bbc5ad02ee))))) (q (q (q (q (w 0xb462bc81bd0712 0xcac0d187530ef9 0xd463348cc48683 0xd4e330862714e5) (w 0x37ba1abc6d91335 0xdb611e83618aee 0x9a454380c71731 0x198c4c843878cba)) (q (w 0x40631881590202 0x56631083611d49 0xc8a1b0c0a50e71 0xf944ee438988a2) (w 0xe5e1cb833a874b 0x2afa1d5c0b311a9 0x135a1d6ca2b133e 0xed6310856b0a4a))) (q (q (w 0x267c515816b02e9 0x3ec0ec806287b3 0x1dd417e818d032a 0x28c45b40638e7a) (w 0x267c4aa889b166e 0x332c3b6856b0ae6 0x3ee228812b060a 0x24c21f1ce9912c1)) (q (w 0xf8c41e8007012e 0x258412a862d046e 0x1c685883c87c7 0x5bc4aa43ff91a2) (w 0xf8c07d889b0c42 0x114412a820d0172 0x5c4b2803b10be 0x1b2465e40fb849a)))) (q (q (q (w 0x20f407d895f07c7 0x9ec00b89651a16 0x10a207dc87f12c6 0x366c4cd44018192) (w 0x27e43068400881f 0x31ac48881ad177a 0xef41db85af0b52 0x177c2ec895512ca)) (q (w 0x349428b853d1622 0x27543da872311fa 0x1f9c3f687ef083e 0x103c10183890ae6) (w 0x95448b88e71032 0x1006228865711a2 0x20f404e839f1319 0x22dc42f889b0802))) (q (q (w 0x234414982a7054a 0x954316887f01f6 0x5c46840fb92c6 0x3144b2440192ca) (w 0x3ec15488d1002e 0x3ee162829e818b 0x1d844ea844116d2 0x32fc2d787e70b52)) (q (w 0x31ec10185731946 0x2c446cd851712ca 0x206443f8a0f1382 0x195c176862d11ce) (w 0x217c4b1889b0c46 0xa9c15482a5116e 0x31449883ff0526 0x144af40c584f6)))))) (q (q (q (q (q (w 0x1b94370896511a2 0x95431686470d96 0x1002002c0c51296 0x144988c9f0072) (w 0x317c12a80c51296 0x3332002c2550c5a 0x144b04039812e 0x3160528a5e800b)) (q (w 0xafa14fc09115d1 0xaa45c342bf82d6 0xdbe142836e87ff 0x2e52200c2031589) (w 0x110c33a440f8ae6 0x14ec53f44218caa 0x109e3618a468847 0xc4c18c821f059d))) (q (q (w 0xc4c10c82ce8883 0x12ac66542198632 0x112c51c44478952 0x11861558df088a7) (w 0x12261de820f0bbd 0x1732245c2cd04e5 0x195c1b7448d83e2 0x12a64d0832286df)) (q (w 0x12ae0b784cf0b09 0x25f2274c57d0bd9 0x270c00244f78c66 0x13f6299800489f3) (w 0xd1a280c52d0009 0x13ec2e6434789f6 0xd2627d83488a07 0x12266c4cd0009)))) (q (q (q (w 0x13ec26944d189a2 0x141e283800489a7 0x12284c5bd0009 0x1444002450d8a1a) (w 0x143e28780048a23 0x172228ac5150009 0x14d4002452d89f6 0x14c629880048a67)) (q (w 0x150a29ac5370009 0x14bc002453789f6 0x150627d85408a5f 0x122a1c5b70009) (w 0x171c00245458b86 0x154e2df80048a8f 0x121a1c3430009 0x28fc002417d82fa))) (q (q (w 0x156655480048aaf 0x122afc4fb15f1 0x2fbc0024561960e 0x15b65f080048ad3) (w 0x122bcca9f0009 0x30cc002457b9672 0x16266ad80048b0b 0x122cac5970009)) (q (w 0x1f34002459797be 0x79627d81e48b5b 0x122d8cb8d0009 0x13ec71145b39392) (w 0x16ee5e180048b6f 0x120f3c4fb03cd 0x142c00245bd923a 0x16fe52780048a17))))) (q (q (q (q (w 0x36b22e1ce830009 0x13ec0ad45c789f6 0x1726551800482b7 0x120e7c4fb039d) (w 0x13ec02b41d183a2 0x1736763800480af 0x122e9c4fb17cd 0x13ec02e4005974a)) (q (w 0x123627d848c80bb 0x191a0edc1db1265 0xe1a0fdc25b03f6 0x18e40e143878506) (w 0x13ee1258b868387 0x1622edc0970f51 0xc4c0f0810900ea 0x78612f822680eb))) (q (q (w 0x14d42d986130b29 0x3572113c9d516f2 0x13e2198c3310a7a 0x87c54a45b384b6) (w 0x17e612b83130632 0x39d22feca95062d 0x17fe2fc831105aa 0xbfa302c42b06f5)) (q (w 0x1ada08fc2bb023e 0x133430e42ff8a12 0x5c428080508c13 0x146154863315ee) (w 0x4ee2ff813b14a1 0x17fe154817107d5 0x254230ac0570e89 0x2ec2325c94f172e)))) (q (q (q (w 0x3a8c2d9465982d6 0x5c5728a0e8b67 0x18cc4a7864b119a 0xccc069464b92a2) (w 0x19be1ee865b8c5a 0x283c3568e5f01a5 0x19bc1a389b90936 0x1392338c62d07ba)) (q (w 0x2d433883490322 0x19c629789c089cb 0x19bc31e44e589ca 0x5c466825f0b0a) (w 0x15cc159463d92a6 0x14e443d894d0406 0x254c31d864b0a2e 0x287442d8897051e))) (q (q (w 0x23e419f89c11b06 0x233412f85850c96 0x18f449d8953002e 0x18f41a4819109ca) (w 0x5c466825f0b0a 0x139605a84e512a6 0x2f341268e2b15d9 0x5c415282ad119a)) (q (w 0x8dc11a816104f6 0x7c272862d012e 0x5c4a9463d90f6 0x13f428b863c8cdf) (w 0x18b4324853511f2 0x313c770463d84aa 0x267c3a484d70ed2 0x1db43b784571456))))))))) (q (q (q (q (q (q (q (q (w 0x93431089cb1996 0x115e146820d0ad6 0x150442d8bcd0696 0x243c2e789c10076) (w 0x13141f4864b11c6 0x2c44466887b0a3a 0xca427289490c7a 0x362c50743298c5a)) (q (w 0xca44a980170c5a 0x225c15289d08d43 0x97c350887b0eba 0xca44a98017119a) (w 0x13944a486210c5a 0x2492194c63d0c96 0x233412f862d0b2a 0x1396194892d000e))) (q (q (w 0xc4435c81bf1681 0xa4c1f582d30f42 0x97c32786571176 0x254c16c8a48837f) (w 0xca44968007119a 0x225c22a81588c7b 0x9ec15382a510b6 0x336c0df863d0d43)) (q (w 0x1c466864b12a6 0x139443d8329125a 0x18f6350864a837f 0x115433a82a10fcd) (w 0x362c2b581e110b6 0x6fc328863d197a 0x97c325862309ca 0xca44968007119a)))) (q (q (q (w 0x1f42e941bf90f6 0x233412f862d185a 0x786194892d000e 0x225c2b982031981) (w 0x14840f0827b054a 0x188c67b8d8b0b56 0x24b400388cd0c96 0x2334289887b0652)) (q (w 0x1614194892d000e 0x233412f81bf1292 0x6fe194892d000e 0x20e40f0c2610b09) (w 0x2942e94329837e 0x2ae433744e584c2 0x139419445d39b16 0x12194c1bf1072))) (q (q (w 0x18b44a685d309ca 0x160df883904c2 0x13960df84e51071 0x195c3af8a0b1259) (w 0x192c0b88299001e 0x8bc0b0827b0c5a 0x23e400283291292 0x6fc41c84e50b9a)) (q (w 0x20e4130862d1406 0x35541f64005837e 0x1ee43da87070fda 0x188c192852909b6) (w 0x20e40028e96801f 0xd340fd4005837e 0xefa0dfc62904b6 0xc761bf832b063a))))) (q (q (q (q (w 0x2f4a194c251046d 0xd365c18adf05aa 0x19ac30e437f84a2 0xfb430683b489cb) (w 0x144a743b5864a 0xfb62ae8568800b 0x4822b4c2631a49 0xa9461641219456)) (q (w 0x18f604b85d38c72 0x27da325cda31265 0x13146ea466f8d92 0x160e2c18a7e8d43) (w 0x12351c6df0009 0x1b5c00246a58d96 0x5260a480048d4f 0x12354c6d30009))) (q (q (w 0x1b1400246ab8dca 0x1ace36d80048d5b 0x12233c4670009 0x1b9c00246c58dc2) (w 0x11be23780048d97 0x120a3c1470009 0x11a40024145828a 0x1b3e367800488d3)) (q (w 0x12235c46b0009 0x1194002446d88da 0xf261e4800488cb 0x1224ac4950009) (w 0x124c00244918922 0x126624c80048927 0x1224bc4970009 0x12c400244af895e)))) (q (q (q (w 0xf361e680048963 0x121e7c3cf0009 0x12d400243d387a6 0x12ce2598004896b) (w 0x120a7c14f0009 0x116c002445988b2 0x117622e800488b7 0x12247c48f0009)) (q (w 0x4f4002413f827e 0x4e609c8004827b 0x120a8c1510009 0x1304002414d829a) (w 0x12de25b80048983 0x1225dc4bb0009 0x12fc00244bd897a 0x1276251849c800b))) (q (q (w 0x55224fc4a3093d 0x128c1ea41558946 0x11e6251847887ab 0x1ba223dc4a308f5) (w 0x128c37644bf8946 0x74e02781d28947 0xc7a070c3c701c1 0x42c4f8431f8c42)) (q (w 0x2de14580b68217 0x5da04ac2e30129 0x9fc08f41778a42 0x4ee12b813a823f) (w 0x62a05cc28b0171 0xa2c074418b86e2 0x95e31083ac81d3 0x19a07ec52501f9)))))) (q (q (q (q (q (w 0x18841b64067849a 0x40e32e810284ff 0x17d21b6c14f0981 0xeb602c8a510aa6) (w 0x12dc260810d02a2 0x1b4e23386928cbb 0xc4236bc63305e5 0x4fc0a88a51152a)) (q (w 0x1c41846db93c6 0x1b0467446df918a 0x5c67e89268dc3 0x2312372c91f04aa) (w 0x247c12a86e515ea 0x11ac34a46e58c66 0x1ba624a8c788dcf 0x1cba376cd21123d))) (q (q (w 0x1dc25b46ef88ca 0x15ac35040778976 0x248c1d383a30742 0x133453f43a38dca) (w 0x119425b46a18a62 0x11641bd46f18792 0x231400989268df7 0x11645288b588dfb)) (q (w 0x53c05e84c1022a 0x1c1e1e6809d04ba 0xd0c2c481c506b5 0x1bf22c4c3cd091e) (w 0x1b9448f86ab0d4a 0x214a376c6ed0dfb 0x18ec2ca47098076 0x18ac588825f124e)))) (q (q (q (w 0x14d44e0470b923e 0x8344dd87088e1b 0x934493866f1236 0x21cc38588c50026) (w 0x247c37686e51246 0x18ac12a85948027 0x196c48f466f923e 0x306448d465b87ba)) (q (w 0x244c28e83a304aa 0x247c439866f0cb6 0xe8c48d465b8026 0x247c4e08c190a2e) (w 0x247c31585950026 0x19be12a891e8027 0x31542c283490321 0x2d432d866f0026))) (q (q (w 0xd9c0248047008a 0x4e48f836b06d2 0x15ac1d18601195d 0x2e2460c85171236) (w 0x9ec1cf89130c42 0x20c41308e970b9a 0x248c1d383a10026 0x33e2009c91f0dca)) (q (w 0x107c418809d073e 0x247c31586ed07ba 0x242a022c01311e2 0x23c437680450826) (w 0x98436f40138026 0x116009890704be 0x370c62c4047935a 0x244c1d1856b0c02))))) (q (q (q (q (w 0x14fc29e85351236 0x1bf422586230a2e 0x241c3728923008e 0x1144ba40478026) (w 0x10644834047808e 0x4e02388f10026 0x18b400986fd0c8d 0xd0c1ad4013808a)) (q (w 0xf3c0a88004808b 0x4e009891e808f 0x12641380071115 0xd9e21c843b0c39) (w 0x2b521b4c4331121 0xdae189831905ae 0x157a09dc13b0bf1 0xf121d0cc2d0456))) (q (q (w 0x198c6f243a3890a 0x11c455643a78cca 0x198c6af862f0342 0x32620d0c6650c32) (w 0x1a1427c43cf80ae 0x23545848255079e 0x296400b862f05e6 0xc2c33f823485e7)) (q (w 0xe4c34a8169061a 0x19cc6ae837b1ace 0x198c33386170c5e 0xaa41d381a10cca) (w 0x9442af8c2c82d3 0x68449a430b8a62 0x18bc1858900861b 0x21020b4c1690552)))) (q (q (q (w 0x18bc6b3830b883a 0x5a60b4830d0552 0x1b9a186c1511529 0xf2426043cf8d46) (w 0x10e600989888867 0x1e2229fc0130dfd 0x4c38e455f8026 0x180600987208bf3)) (q (w 0x1e3232dc0130e01 0x4c3bb466f8026 0x1b7e00989f88d0b 0x34d2372c0130e49) (w 0x4c6b546e78026 0x44e00981128ddb 0x25fa001c0130005 0x4c1c346fd8026))) (q (q (w 0xafe00982be870f 0x18a0d5c0130355 0x4c22b40638026 0x115e00b8a588027) (w 0x5a622b816911a9 0x5a41d386170661 0xcc6332866306f6 0x97c15483a109f1)) (q (w 0x18bc33988c91b2e 0x5a452c804b0342 0x18bc56941a185e6 0x107441542f382d2) (w 0xbcc000c0011186 0x5a452c804b0342 0x1be429f404b8662 0x160c555837a8343))))))) (q (q (q (q (q (q (w 0x139c15e42f38666 0x150c27442bd8096 0xe86314861c8663 0x23641d3c25f0b09) (w 0x115c0f082de88af 0x7861cf8ea312de 0x196222bc4190d89 0xc8c3f688870f6a)) (q (w 0x25ac20c8ae508aa 0x26411b445788ae 0x13a6316845710ce 0x2e2427e8ea5110d) (w 0x1fb43da84191272 0x15dc31086570cee 0x9f436286d512e2 0x24e451788868b07))) (q (q (w 0x19de4b584a314de 0x38243af8657117d 0x115c274886702c2 0x24e2274c62d1db2) (w 0x18b457284e90716 0x24144ae896b035e 0xc8476b82368717 0x3a5c04e868b07e6)) (q (w 0x219c51584571272 0x128c5c786770fa6 0x25ac292856f0716 0x2574482862d05da) (w 0x221c3da8ea48717 0x19ec5c487ed09fa 0x219c22b84511272 0x22fc76c85771b6a)))) (q (q (q (w 0x1b1436a858312e2 0x2414316895d0716 0x5bc45181e10717 0xe7c75185b109f2) (w 0x115e261861c83c3 0xd0c20185330b11 0x11642ea44e987ba 0x11643d744f988ca)) (q (w 0x4fc1d644fd87be 0xcea1d6c6cb02a2 0xeb402284c116aa 0x1161e685330686) (w 0xcee04e863919f1 0x12f22c1c65702b1 0x32f22c4c14908ba 0x5a410845b18dc6))) (q (q (w 0xf4c00241698552 0x5a631b81688423 0x1622eac48f096d 0x2b5233bc13f02a2) (w 0x94410c83110216 0x24d210cc2cd0532 0xaec679468b997a 0x1bfe06486fc8dab)) (q (w 0x3582380ce3506dd 0x1be43e547098336 0x1a7c214470b8b6a 0x1b9c1c386ff0892) (w 0xb0c00681030d62 0x3304307860d00c2 0x31fc61c82d109b6 0x328c65a87591222))))) (q (q (q (q (w 0x15bc0b582030a4e 0x27543b082850ca2 0x40e142897880c3 0x120f1c1e306a1) (w 0x4ea161c13f092e 0x124417f43518552 0xe1e1f384e485ff 0x29421f3c1ef01e1)) (q (w 0xa4c4f18d950216 0x85c5e9410b84a2 0x13cc1c685ec8893 0x13ce31b8a22871b) (w 0x183e2bc80250dd5 0x177a34fc25d09e5 0x1c8c4c384db063a 0x18c4233868e8dcf))) (q (q (w 0x2b40e98a328dd7 0x1b2c65541d3969e 0x1c3e2bb867a8dff 0x3b6a388c62d1151) (w 0x4ac422886704c2 0x3a9a38dc62d0262 0x46c130871d8122 0x1c4623487108e3f)) (q (w 0x211416f812510ce 0x2eda38dc71b0e3e 0x39d4061416d82da 0xf7c1ee8d128e3f) (w 0x119c49484c1096e 0x2eec13088448e43 0x80c0b586470496 0x24e456787bb0e7a)))) (q (q (q (w 0x1c96313856f02d6 0xf5c026823300ed 0x1a3c494839107ba 0x2c6439284670e42) (w 0x25ac1a584d515ca 0xe2a119c9710c4e 0x228c20f884504c2 0x2ed41a584d5055e)) (q (w 0x3a5c20f884487af 0x1cae58282de8e4b 0x27ba1ebc3d70e49 0x1a3c1c888a307be) (w 0x1a9c39082331252 0x119c318834b09aa 0x1a3a119c9711632 0x1c8411986430bce))) (q (q (w 0x18c41a584d50d4e 0x8ce4b88b1908ce 0xe464b883d715c9 0xc5a113c2270fcd) (w 0x5a21ebc6cb029e 0x331c45241698dba 0x179c149832c8bcf 0x20a419b8822865b)) (q (w 0xf342f64337906a 0x1c861d684bc8bcf 0x1b4a392c3cd0981 0x5c3a546d38c62) (w 0x53409e80588e5b 0x1cc6215849c827b 0x24dc2b584510cf5 0x1cce499892f10ae)))))) (q (q (q (q (q (w 0x308a39ac6cb12cd 0x84454a473f8db2 0xb1c3348ac28423 0x53406042c78d7e) (w 0x32406386de8183 0x364451682ee829b 0x13451947438ade 0x94c0548091017a)) (q (w 0x94c50f81e08e97 0x1be129806e83c3 0x1d4e04e874d814a 0xed23b2cea30b99) (w 0x1b144b58bb91b9a 0x1fb420c86990f6a 0xa6422a88bb18f6 0x228c1bb8a2310ce))) (q (q (w 0x18b4129838b0722 0x241419285290c4a 0x280a0f0c1e112ba 0x784507432584a6) (w 0x18b43a989390eca 0x24403741e1910e 0x395c060406f814a 0x30611f81ed00b2)) (q (w 0x10f211fc3450a29 0x43c21e437786ce 0xe2e6ef836e821f 0x18721c8cd810251) (w 0x19dc18b443d82b6 0x373c52f47698d96 0x1c9c3da80608ed7 0x4a43f387f30fda)))) (q (q (q (w 0x222a030c2850c42 0x1b8c3b9c8a3002e 0x45c72b47778d92 0x2b2c55e81d303da) (w 0x2d7c1ee8347080a 0x1aac3b940ad815a 0x1ddc44f41d38d4a 0x22840c38da48ee7)) (q (w 0x83c3724187913e 0x279430f8cb1035a 0x15ac2d5863b098a 0x1c8c3f389d51326) (w 0x6b63288b1b0fde 0xcec20983dd1129 0x22640d685cd111a 0x22242b48517073e))) (q (q (w 0x1aac74b827b0526 0x21a440380171116 0x1dcc44e8187113e 0x3a5c2288164835b) (w 0xee412389eb0cae 0x226444686210ad6 0x30ec35285850a6a 0x33fc4348773113a)) (q (w 0x61c0d688a31bfe 0x59644f86410a2e 0x22ec33d84510785 0x37243da86570fda) (w 0x3a5c11b81611b22 0x27431586210ad6 0x33fc3528773113a 0x19040c381ad1146))))) (q (q (q (q (w 0x22620b2c165113e 0x227c4138165073e 0x2674413889f1712 0x227a0b2c827113e) (w 0x227c3168827158e 0x83e0f78240835b 0x1fcc3ba8a5b0055 0x2c3c5a784530236)) (q (w 0x7ec0f485c71112 0x192429a82ed0c46 0x103444a41e984b6 0x7a6413820d03d2) (w 0x7a40fdc4191119 0x227443481651126 0x19cc3b982ed0946 0x18b444f81ad030e))) (q (q (w 0x18b444f41e9913e 0x364c0c085d8846f 0x8dc2ca85ab1b1e 0x1fbc4c987b50e46) (w 0x19d444687e70fda 0x21a42b584190a4e 0x112c3118773113a 0x209c13181651126)) (q (w 0x222c36688a30ca2 0x6b40c3889f03d2 0x98c50f81fa846f 0x7a411b88991116) (w 0x5944498827113e 0x59644f81ad03a6 0x1240d6cd211125 0x228c3528165016a)))) (q (q (q (w 0x74e44f888b002e 0x74c0f4c6ab0a25 0x1aac56841d3913e 0xaa427686d683f7) (w 0x2f5c44f42378096 0x22320c3c673030e 0x1c0d64247883e 0x227a0d6c165113e)) (q (w 0x6b44458259135a 0x10740b241ad913e 0x1654150889884b7 0x18b412d888d143e) (w 0x188c22586790fce 0x9643b9889d03a6 0x227c36688a30ca2 0x96e0c388a1035a))) (q (q (w 0x36ec6a681811b0d 0x14f443485ab1132 0x228469285950a2e 0x6b43b9889d030e) (w 0x1144123889f0c56 0x22840e981651092 0x1b344518259030e 0x227c12d8893035a)) (q (w 0x91e12d88931b06 0x332c01d84511091 0x128c45086210ad6 0x224c0e98131030e) (w 0x227461d80b50092 0x21a412681ad0ee6 0x6b6123888b02ca 0x227c20f8ca11119)))))))) (q (q (q (q (q (q (q (w 0x6b444c81d302ca 0x74e29e8d24835b 0x6b413d8ab1113d 0x1f452988ba848f) (w 0x61c4508849050e 0x9640d6827b0e8a 0x2d412388930092 0x18b4340889f02ca)) (q (w 0x91c449804904b2 0x12644f8165016a 0x16520b2c115093d 0x18b475541878c56) (w 0x155c0b289b8835b 0xca20b2c3dd0686 0x4fc5284247812e 0x426084805884b7))) (q (q (w 0xc4203ac0750621 0x96e365831304b6 0x157a19dc2a91469 0x14fa1e1c6530caa) (w 0x1a8c34a44ed8e82 0x15a636786e88abf 0x171e19985310b7d 0x127621b81110939)) (q (w 0x97404e80250e3d 0x11d455582bc8ca7 0x1a565c98bba857b 0xaf401e80d11abd) (w 0x11d427382c1013e 0x82454442bd8096 0x2f459980be8583 0xf5673283d4817f)))) (q (q (q (w 0x3ba20bcc1d902f1 0x4cc2fc41dd83ba 0x120469941338246 0x139e14e86d28903) (w 0x1ba6228812b1995 0x12214ac2950091 0x14bc286471f8436 0x15ac5a44741899a)) (q (w 0x112c31186748ee7 0x1de609e80048eef 0x134c3bec18719f1 0x194415477f8c3a) (w 0xde4217877e8f03 0xfda3bfc3e10c5a 0x1dfc1c9c47b0726 0x2e1c156822f07c2))) (q (q (w 0x33412a816f0c5a 0x1060208824819b 0x15cc20789e90cf5 0x1e0e10188b28eff) (w 0x20ea3c3c5fb1a05 0x3340244789800e 0x1e2e0b785a0819b 0x1e36417852b107d)) (q (w 0x1e46499852b11e9 0x17dc25e849314a1 0x37ea3c9c6cb075a 0x37423cac45b08d6) (w 0x155e30d85570396 0x188432885770cf9 0x1e6e2a18dfa8f33 0x233a1b6c3cd06d9))))) (q (q (q (q (w 0x2ca3cec95d002e 0x24ca3cfc96b002e 0xcb411a45b18b62 0xdb421580048f43) (w 0xdea3d1c3cd075a 0x15b44a147a588ca 0x5da3d5c9010f4f 0x1b942658bbd19b2)) (q (w 0xef41db8485090e 0x5de29085ab0772 0x4de300873b026d 0xf621dec3cd0ef1) (w 0x163402444cb851e 0xee42b589ea8b1b 0x18062948621041a 0x902157c2af0091))) (q (q (w 0x734024473b8496 0x12ae2558048839b 0x101a096c12d0091 0x18e44c147798162) (w 0x5be0b780488f5f 0xe3210ec21d0091 0x14cc1d6438d8b16 0x1a9c5eb43ad879a)) (q (w 0x39e03b80e68f73 0x1ef642280171055 0x274a3e1c7b91081 0x1b643de47c58406) (w 0x21045eb87bd8d82 0x86c0f58bc08f97 0x7ae2cd82ab0dba 0x37ca10dc3430b2d)))) (q (q (q (w 0x14ec2fb42ab87ba 0x1bfc0244597879a 0x1bfe04e8eac8b37 0x1223e6c2930d3d) (w 0x379c6c741a5834a 0x7c60f8852c8faf 0x37a4529829300e9 0x7ec3cf47df859a)) (q (w 0x32f23f0c9670c5a 0x259c3f087e38d4a 0x10643b288fe8fc3 0x234c4b38007107e) (w 0x259c58889330fc2 0x19d417085348ecb 0x220420c8b4b11fe 0x255c328844b0c46))) (q (q (w 0x294c1498aee8feb 0x12415286148fff 0x270447f87f50a6a 0x23fa30ac9670832) (w 0x97c50f87f58832 0x25ac3cf861512ce 0x24cc4b487e10eca 0xa94024461592ce)) (q (w 0xab61568048854b 0x12214cc2990091 0x164c02445918b22 0x16062c080488b27) (w 0x12215ac1af0569 0x6bc0d445998b32 0x8860d782208353 0x167a0b8c1af02e1)))))) (q (q (q (q (q (w 0x6bc2d1459f835e 0x161e2c380488b47 0x16820e4c1c90091 0x6bc01f45a1835e) (w 0x84e1098048807f 0x1220e0c1c10091 0x29d40244037806e 0x201e5b580488ecb)) (q (w 0x12210ac2150091 0x1f640244809973a 0x20560d78c3a8fb3 0x12240ccad90091) (w 0x6bc6714827943a 0x20c664980489053 0x12241cca770091 0xe0402440a38146))) (q (q (w 0x2ae0d780aa8703 0x12202fc1af00bd 0xbd4024417b82f6 0x2560d7809485eb) (w 0x4720dcc1b90091 0x6bc01e411d835e 0x20f60d78d58807b 0x122151c1af0545)) (q (w 0x6bc028446188c2 0x18f631e804880a3 0x17fa1b5c36b0091 0x6bc32545ff835e) (w 0x174e2e980488c97 0x12210cc2190091 0x3b7402441fd83fa 0x1c6e38d80489093)))) (q (q (q (w 0xaf20b1c1630091 0x6bc16542bd835e 0x1260f58048835f 0x7b45e985350fe9) (w 0x30b403e82450486 0x5c5c8863315e2 0x259c34d879f0552 0x259c4b480171b3e)) (q (w 0xb2e2d9896683d7 0xb2c2d9c1711405 0xb2e4b3863304c2 0x98416582af1445) (w 0x7ac6d489690c66 0x2e4419d42cb92ce 0xb2c41f800711a6 0x259c4b481eb12d6))) (q (q (w 0x190404b8d0083d7 0x185c316816f09ea 0xcee0c083908597 0x37145c3827b1a9a) (w 0xb2e165879d04aa 0x10bc1f884eb1381 0x153c2ed8bb30b3a 0x1864316886d0596)) (q (w 0x136a165c6ab002e 0x34c19083ef0ff6 0x10fc33a87ed0f6a 0x15ac3108527162e) (w 0xb2c43686710f3a 0x1aac31680171192 0x1cba069c64f0c32 0xb2e30c8c9907de))))) (q (q (q (q (w 0xb2c1f884ab09f1 0x267c58d895d02de 0xa3444381c70eda 0x219c67b88451272) (w 0x193c30c862d01a6 0xb2e16f88c881a7 0x1654461875f1476 0xc8446c8d4d0ca2)) (q (w 0x4a43f687b51772 0x149c35388d711b2 0x21b436286ab0f3e 0xfbe355862d00ca) (w 0x195c6e483e10ef9 0x5c0f0897105be 0x5bc13d879d07de 0x95464c874502c2))) (q (q (w 0x1aac3cf86a70c5a 0x25c16543ef8d8a 0x165446143f18d56 0x19441da82a109d7) (w 0x73c2c243b58c46 0x104446583b50f3a 0x1f9c3f686990f6a 0x21341f88c7b08aa)) (q (w 0x1e0446b825519ce 0x1a9c31688d900ca 0x22436286ab0f3e 0x78416f41cf87de) (w 0x2c540e7801707d2 0x73e1f781cf002e 0x4c26b834f0bbd 0x130c2b586210a4e)))) (q (q (q (w 0x18743ce8a2b0e46 0xf8417a876d0ee2 0x2114069828d1396 0x24e43888e9710ce) (w 0x23bc38d82990c5a 0x221c10686a712e2 0x1e7c0e788bb002e 0x1caa009c6c50d56)) (q (w 0xa64316801307d2 0x230a009c1cf1176 0x101c5bc8343083a 0x20446586750fce) (w 0x2134208845500fa 0x8d43ce80930ad6 0x1b143cf862d0146 0x73c45d87810532))) (q (q (w 0x235c31188d90ca2 0x95435386ab0026 0x232414c8ab08103 0x73c45d80130102) (w 0x198c23040138d56 0x4e0098cbc8103 0x282a051c789119d 0x1f8c00940d38456)) (q (w 0x73e31084dc8027 0x8ae310820d049d 0x1d12127c3931aa5 0x1cba17ac097055e) (w 0xbd400983e1019a 0xbd61528b86819b 0x1e021a7c16f1931 0x67e0668013033e))))))) (q (q (q (w 0x210c2e684191205 0x364c2ca4393800e 0x1ed441781350c2a 0x58422987ed0832) (w 0x3264421827b1592 0xb7c12a87cb0e8a 0x1c06680130c5a 0x372430a43b58c4a)) (q (w 0x98431685cd026a 0x4d405280be826b 0x5c0f082610cae 0x32640b0874504f6) (w 0xfbc751839287df 0x1d1414c82af1176 0x67c1da80cd0026 0x195c09a88f48727))) (q (w 0x58422888bb0c02 0x1d1464c88570532 0x1b2430a80131b6e 0x9845f689390d82) (w 0x5c3458c950c5a 0x4843b64135819a 0x9341068b01156e 0x243))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121506271263629376),(1,2804112281281264459785),(2,1153043564357484640),(3,5704785945),(4,9887797121270665052173),(5,49851485795126144171606686325478227984),(7,20771378184468201260301011912183021588),(9,16710893612),(10,13208400238713586335751),(11,1040449),(16,9740205143287027277828),(17,17114292381),(21,14429962393),(26,136353803935769),(27,86321394720812),(28,15235457220),(29,17114505373),(30,66498447197149730050310189),(31,112160656171053),(32,1148501472225722408),(33,2535603292888877994092713793224736),(34,5192893614550467954682190646526048),(35,9445732875370438467680),(36,76473450475223849004122156),(37,16980599013),(40,1139543209828728877),(42,16979828889),(43,16711327847),(44,11678236816),(46,125359560679527),(47,131403116503085),(48,2576175538829464432596203228962822),(49,4828252908898573475156243050080639426922512408),(50,136902083813440),(51,2048704128861886609078791503609881),(55,153),(58,77378373754336014710923415),(59,1153043565162668128),(60,1099002568725192914),(64,9445872510601205915692),(66,2007164),(67,131945757810733),(71,9187577537529703153831),(74,1153061704890007597),(80,9298190421031528144920),(81,1026926278358106197),(85,792315779695394465558854606873),(86,76774722604848533669331047),(89,136902083477568),(91,96718677692073662367473689),(92,309519165554831899202223972377),(93,7379557918178389729428),(95,900821090812739732),(96,60755569920625424339247200),(98,140200283406489),(102,16711852076),(105,9003038045796713308325),(112,9445818464106740031689),(114,89464680070537568997154854),(115,9445881521098123346016),(116,309515538777264968922904731673),(117,15235514581),(120,12953567398),(124,1135009365041324077),(125,945881095376780154737839562781),(126,794791661102189346211097845801),(127,1744989),(128,9445872512800631988412),(129,14020088509751603191853),(130,140200283406502),(132,95668317380752),(133,140753663172795),(135,75566055071195379098968215),(137,3726688208735562678276),(142,1026926272452075557),(143,11806208973589243486237),(144,170160459558587823801924715350325970894873),(148,14020097521898996146236),(150,1153060609002799148),(151,129661463554701342867070988),(153,14462684238689358585862),(154,616540386437410792029938876457),(155,237703832053155936910694285318),(156,88521357631584),(157,1153054008711544985),(158,95668317397088),(159,106113677910112),(162,88521223381088),(163,88521223315552),(164,106113677893728),(166,2150123604822501389363800002658310),(167,106113677860960),(168,106113677795424),(170,864779649611399265),(171,633902378359559156682473619631),(172,309521885859327508242703425577),(173,130307430572135),(175,124825206662251983023669283),(177,77380144857966262831267884),(178,76774833294336121321078881),(180,1139547061341692097),(182,732891939054749630109824786437),(183,15369281580),(184,15302172717),(186,940942028866989159237881798692),(187,487305453318821104032229343060777035440134),(188,1324092927747874850),(189,1058449279075696684),(190,11745419366),(191,107598567373788947568500777),(193,15369674953),(194,963853889651154968),(195,1121513418694000742),(197,604187585586018543077418508493),(200,9187509990133503410328),(201,109958746939495),(207,136902083084332),(208,19948973277235043740205060),(210,102816082649132),(211,9335174023512625512512),(212,102266259726381),(213,3763342978062366261264),(214,1121522215592468628),(215,1080994217999425581),(217,5213210693125566119334245354160286),(220,77380587633873824794509356),(223,9408960999807598002329),(224,130304007561260),(225,117110941909145),(226,1053962173867958469),(227,96718677764131256136867865),(228,130303202009132),(229,74962293142164266280362086),(230,1098995419617460268),(231,107599010100150317097713700),(232,9408979020804519182438),(233,1121522215592468664),(237,8855464092652247294036),(238,108203214755541699262930991),(239,314473646385435442063478226985),(240,1144051204818452545),(241,1153061708111421615),(242,633902075796053851399440171111),(243,11476983911),(244,16711688288),(245,1080932087806828629),(248,1080995317913477223),(250,742796666782232786991896141860),(251,2007140),(253,136905573802080),(254,9445872510601608519724),(256,742796666782169733297973993489),(258,1148554806526181416),(263,131404391710895),(264,77380144785885028152508512),(265,106114751782956),(266,132503030710316),(268,140750441898028),(269,628946084140271243268101578854),(270,9445818464105128927276),(272,864788446912315437),(273,107598678099292685909925924),(275,518631703770117084181647443063354587750501),(277,2535581005434108737881447718002720),(281,5152348597847037439546965524815913),(283,9445872510601071993025),(286,107599010086637867270250537),(287,8781668110262699606118),(291,134154714357924),(295,41875732791396792823899390580123402337),(299,1032479775680835256241600561188),(301,8892199942722308997216),(309,138551284424828),(312,1135044007912505372),(315,37783433332437438158970921),(319,2535603288355037357259617449910313),(330,106115557187628),(332,12685107244),(335,101165808427144),(336,124828379849053817872900197),(337,1135037413527871533),(338,12953559084),(341,1031442526463664276),(342,12684861484),(343,16980090924),(345,21104030026474001351869939550796611632),(346,9298023808194401501229),(350,9335083942722307072045),(351,1393934065102628239501694128520255545387679750),(352,111225344855152483302219793),(353,9445701354021337686112),(355,9408911456361728270503),(357,1144030866470797396),(359,106115691405456),(360,7221280614359363798183568682098724),(367,139652205051969),(368,14056981990751726837801),(373,136904567234713),(375,111225344864159682825560109),(376,96717644530285398955761693),(377,626467786025566783977530400916),(378,117110941876268),(379,77380144857964063338397841),(380,13208400242012188368963),(383,77380661420846271743967328),(385,140204444180630),(389,136349643087945),(390,106115691192416),(398,29017319088586640263872516),(399,1711436585059000412),(401,14020088508101261893661),(402,16375906457),(404,134153371943060),(405,11953868503918762827780),(406,103908144267292),(408,77380144844453266335596646),(411,6789086412451856220184),(412,136353803739161),(413,2576175538829538377199035049386021),(416,17613974854745491238333836469593194500),(417,118210990497894),(418,14362935495),(419,13423403111),(420,14362927207),(422,118210453504103),(423,136904566800428),(424,1153060609002578073),(425,1148557009912299708),(427,1139547609218162872),(432,12953567385),(435,134155586986139),(436,134155587018971),(437,9445602263833815285804),(438,77380144776882227078439008),(439,14020088509751938736173),(442,96718234826099057001693225),(443,75566866754957870022484178),(445,15705260236),(447,14429986919),(448,16979796012),(450,13208440776058035019846),(451,140204108955867),(452,14020088508101597437981),(453,314474553190503135473606025261),(454,633899053481513820926045339853),(455,75566866786486915704725714),(456,38388006967746293205008422),(457,9187343321206450987052),(458,73753035317191154599526564),(459,125358554259597),(461,136349643186261),(463,136904567333017),(464,1126036811410063570),(465,115457101795693092269727831),(466,14430027929),(467,136904567169126),(468,9187528013328910950548),(469,12885819456),(470,8892235973166782791776),(471,314474553079800153035560886345),(478,77380144785889425058111584),(479,12396644407632368042000),(480,12396716465226405969936),(481,1783494180170465346),(482,14093884496544566927454),(484,132505178579040),(486,132505178546272),(487,9335115463521987952736),(489,132505178087520),(490,5192893617573557357046250717380705),(491,72844901930778955745534048),(492,126035128849273409461657641),(493,314474552747727231760134938660),(497,17114800369),(499,131404593086639),(501,136902151209124),(502,1121522212303380582),(505,120960574849172),(509,14020088509751603241019),(511,139102516682936),(512,732894659248524229666949767173),(516,9482702919763586662558),(517,14899929286),(519,111225787599528249327460393),(528,14020088509751603503195),(529,8892393618949313044681),(531,9408979022454189818076),(532,124826092304153396034289690),(537,9445818454209524400224),(540,3166831053069703132748883200831401373210902534),(542,9224471045471284641895),(544,77380144655277889911455904),(547,2535588435190149173989778349555760),(548,1085473624948007015),(550,83569393967144),(553,114852565071879087778660411),(555,137455329755235),(556,121510733455456),(557,139103053766752),(558,121510732996704),(562,121510330736736),(563,139103053717600),(564,121510330343520),(565,139103053652064),(566,121509793472608),(567,139103053258848),(571,309521885785522502704942096409),(572,8154442781860312612961),(573,9298154428527721807969),(574,96718234970215894344990737),(576,14093884494345342296155),(580,111225344855152483302187025),(581,1126006022332702890),(582,1144045712696664167),(583,122610245099616),(584,140202699612256),(585,122610244640864),(586,140202699579488),(587,122609976205408),(588,140202699120736),(590,122609909063777),(591,1144036915529629793),(592,1144036915530088606),(593,9482770506746634436705),(595,943348697831747054072993980513),(596,11843372707403534802973),(597,1058471820809240620),(599,122610379268192),(600,122610378874976),(601,141302076940384),(602,121510061940832),(603,1153043565163184224),(604,2039913),(605,1153043565162791008),(606,9445732885816805687392),(607,9482770506747171700833),(608,1153042464845856864),(613,126035128849273408454991901),(614,15369789542),(616,15772442726),(617,128658163130471),(621,13134568226422339960868),(624,963880277930213401),(626,1148552060566462674),(627,9445872513898264354912),(628,8892299034559366611040),(629,75264635146910926757232704),(630,1328587180855132166),(633,125906699354265),(635,1153060609606910145),(637,14295728185),(638,1031444725486919776),(639,89466672332403930195853320),(640,132506789388390),(641,1144045712696524903),(642,136902620389448),(643,128108339716198),(644,140203907735654),(645,1121514519010680934),(646,1071984269831225446),(647,1071984269830963302),(648,1044959371652808806),(649,17181909185),(650,1071980969417031782),(653,3346855095777955409303014878740488),(662,1080995317913337959),(663,136904835899494),(664,128108474212454),(665,132506789159014),(666,136904835670118),(667,1117020815994978407),(671,1783450743219552262),(672,1080992018976014439),(673,132507192090726),(674,140203773485158),(675,140203772993638),(676,37726371512884956802973384372658518878577282498566),(680,1067482317055295675),(681,132507191599206),(683,74962293169185864044585062),(684,1031441426146426982),(687,9335115471768325161056),(688,1153058410180714598),(692,1148550411902967904),(694,14430052454),(700,106113140916326),(701,1148550411500175462),(704,132507057872940),(705,309516143387856812470385877033),(706,136904567095398),(707,139104127639596),(708,77379443796107674778837088),(710,132507057823788),(712,139104396091436),(713,132507057627180),(714,1121530461124231270),(715,77380144848955214816215136),(716,130307497500716),(717,8892199939421894344748),(719,8855504637150434525229),(720,9298240007368015970349),(721,9298226494919463764013),(726,8781695138458540515430),(728,1121512868400726100),(729,1099003665753251885),(730,13503584176538450182190),(731,131956697014375),(733,9187550529676975063142),(734,1121524407165583400),(735,9003074085041038983270),(737,1139544861915627622),(739,9003074083390697840742),(740,1085496718383431782),(741,1144046262788374702),(742,136902687793254),(744,13134604257418583777347),(745,117110941581356),(746,9445723878068265287776),(749,1099008615502201037),(755,77380144857966264442232928),(764,1765436344710070278),(766,9445602261634255159440),(767,1139547610224795693),(769,14765711573),(770,128657827537100),(772,1126034062630862950),(773,309517654655852345188011106340),(775,110513871855718),(778,138554572963952),(783,111225861386506744732852297),(798,14295769132),(805,8855392024060341133357),(806,1139547610493231288),(809,7859218305039920734353),(812,107598567364772951415431209),(813,1841997538375368710),(814,633898146455026638637543243872),(815,11806208974137992618001),(823,1837526928123854914),(824,16711983206),(827,106114550341728),(829,1711436585126035516),(831,12752191637),(832,134153372106909),(833,107598678076772488548032553),(834,1769972933713297474),(835,16711688349),(836,136352864313369),(837,17181605972),(842,18777536198214840466400313523868827673),(846,2109620682314967801158933888106504),(847,125907034931353),(848,1062975420436652134),(849,141304224292960),(850,141304358969440),(851,141304224751712),(852,141304358510688),(853,141303955857504),(854,141304359002208),(855,103907741466652),(856,2576145827663652890332513010057222),(857,141304224686176),(866,141303956250720),(869,141303418986592),(871,141304358903904),(873,9445872513898264363104),(874,96717644530287598717304863),(875,16980123812),(877,9445818439364976771168),(879,262470491963644309505084358662),(880,140204713123993),(882,3991994022093162792976291258303359534369996806),(883,4739062180264293245549874890880678384057319428),(884,2535588435190149101929435264057373),(885,9445872513899808071776),(886,172884213875433254147312925806834588450822),(887,117112082899040),(888,9445818455309573267552),(889,1193490187418648580),(890,27038940060053916451888348754959870716608491257862),(891,1769950939722072068),(892,1787965338231554052),(893,1053963823135424608),(894,32039854976030798694629380),(895,125908377215129),(896,114856365533519231215689773),(897,12752191643),(898,3481897),(899,5192893615759688926705598801846368),(900,1703910595355922362895970749956100),(901,2555858464789129480679957601501188),(902,16711753830),(903,14020088501504192249901),(904,136903493132384),(906,3219725),(907,9924726655810712150020),(908,3350797),(910,12349341849),(911,132504104607788),(912,5192893615759652064746497064616032),(913,3481969),(914,9445818454209255964768),(915,3547437),(916,96716463916148333211934761),(918,139105065934913),(919,14765695186),(920,1004424227301081185),(921,7707939643711396439782756104962108),(922,1157561456628990048),(923,3547421),(924,106115624018070),(925,12752044089),(926,3547433),(927,139104932602040),(928,1121527164468510822),(929,2353039321721769691215933561217060),(930,16711647380),(932,3449129),(933,1302681),(934,1253524),(935,3219755),(936,262463237744553761434945765380),(937,1745049),(938,3416365),(939,2535558722512516134796365530431500),(940,309521885785355860172880551948),(941,3187055),(942,38387674926352966432956457),(943,309521886228262385869476298788),(944,3383611),(945,3350845),(946,1126003273486426156),(947,3350847),(948,72844901930778955745706080),(949,140200283406506),(953,911161652015335430038917554224),(954,3547457),(955,14020088513050138386517),(956,14430126278),(957,3252549),(959,309519165813086324480763338793),(960,136902083084312),(961,2576175539736601690325920241786921),(962,131403519107230),(963,2576155731789094287585116223627312),(965,76171182140358788508123301),(966,8855337958875989352472),(967,8707894651364685938852),(968,8855392028459797217321),(969,4888645092304410363104644838506592),(970,1139547060871864416),(972,114852638899389978756218925),(973,9150670559476404813926),(974,139653279121508),(976,9002839851669853257756),(977,5192893615759541298705412865704032),(978,1053963823471042656),(979,136352931561558),(980,9003078578194030895252),(981,136346287652936),(982,3514721),(983,137454121836757),(985,126035128867289459990167588),(986,3449189),(987,3121509),(988,16980582496),(990,1157564209166483480),(991,16644251734),(992,72845197015620544632070284),(993,139098422247448),(994,111225344864159682825396265),(995,1126029114828562642),(997,16979787800),(998,125907034923161),(1003,38387564200851425773183014),(1004,8043699254927570722860),(1007,140750441898168),(1008,16107044960),(1010,138003474981012),(1012,118210453528729),(1013,140754200338633),(1019,85838345315541998721253396),(1023,134153372131512),(1027,1058450378654703660),(1028,77380587624864426986274860),(1031,9002839839025536671768),(1034,864753254150807593),(1036,64986884103286065670127660),(1043,125907034898476),(1044,128654337433645),(1048,134153371942956),(1049,3006801),(1052,1126004372997881900),(1054,56825417187140972093505581),(1060,76473782561661419192287276),(1082,1031445275242733716),(1095,119989614136314952797143046),(1114,1117018610058403901),(1116,14020088509751603519580),(1117,1523770),(1118,16711647269),(1160,13134617770966043172905),(1162,881448370989410184924271812644),(1209,732891031327367254858969456648),(1212,14020088509751603200059),(1213,1135036313546424476),(1217,1126034062429577429),(1224,1139547060871864533),(1225,3383655),(1226,12349391001),(1227,1360025),(1229,140754200207544),(1230,140754200207513),(1231,3416445),(1237,1818839),(1238,17181909176),(1244,122060220833990),(1246,1126034062429610197),(1247,1139547061073256666),(1248,2040040),(1251,122060220833942),(1253,96718234826097956214775833),(1254,137455329886421),(1255,120960574455877),(1258,3383679),(1259,7708197100478817945883887130083396),(1263,139101174431892),(1266,38388006967746293205008432),(1267,1126004373065261205),(1269,2535588436701712380475322606780464),(1270,16712007833),(1277,500914421643819640010762882085025894088710),(1280,137455329886357),(1281,134152767963289),(1287,17181909236),(1288,12416393256),(1289,1157541660923265108),(1291,117108324352148),(1295,136904567234744),(1297,134153036562585),(1298,14295449750),(1300,1135009364772757533),(1301,3416421),(1303,34155881083312061513310249),(1310,14020097521898190503981),(1314,136904768790712),(1317,9445872513900344877253),(1320,132504104607902),(1321,106115422945430),(1323,14020097521899197530172),(1327,140200283406486),(1330,1098999269787607188),(1341,111225861386506744800010320),(1345,136354744402037),(1346,1720444882952634419),(1354,12953575568),(1355,1153060609606779073),(1357,9003096604688644874436),(1362,9408979020804519690448),(1367,9003042553245503996109),(1370,1098984424501346468),(1371,20771662175345689708212642910390583321),(1373,940942028867007175288410308644),(1378,732891937394506636878170759173),(1380,851263896349409304),(1384,140754200461505),(1394,1157562001888608352),(1398,2109531549120834369277268628602888),(1400,1153058410180968641),(1401,1139547611298857153),(1403,134153372139684),(1407,1139543212782600410),(1408,96718234970215894344867865),(1412,16711647396),(1414,117110606332057),(1416,17114800321),(1417,16711663766),(1420,16980598910),(1421,14020088513050473963580),(1422,968380035106193552),(1423,1148554808472903864),(1426,106115221536912),(1431,139104932921537),(1434,1121514519010639965),(1435,14020088509750864994333),(1437,140754603065531),(1438,14093884498194169839678),(1444,111225344855152483302449200),(1445,1080989263283986477),(1451,121510733471942),(1452,77380144830936419401334960),(1454,9298154428528259072029),(1456,96717644530287598515855377),(1458,139104597057689),(1467,118210252177567),(1468,1022603459960732928573298237541),(1470,120406859235476),(1473,14429962424),(1474,14020088505352818630716),(1475,14295728312),(1479,111225344823623436009480237),(1480,1121528261026644032),(1492,109956867358745),(1498,1157564209166270528),(1501,732894658104826098746225098777),(1502,2576128492272046993798200480104454),(1507,14093884496544566927422),(1509,16644218908),(1511,137455329886423),(1512,16980123801),(1513,11678310503),(1524,14093884491596093177915),(1532,881448370804924729788666847273),(1535,117110941909140),(1545,136353803837465),(1546,136905574195393),(1548,1121528812662235320),(1550,1116976274834137129),(1553,140754468937912),(1555,96716463916148333211803673),(1558,134153372139668),(1562,139104932307092),(1564,107598678076773038303813667),(1571,14462814868371346866222),(1572,12752044187),(1575,732891939054749633958316810245),(1577,12953567382),(1582,14020088513050473832525),(1584,106115556016156),(1589,107599010100150317097525289),(1599,107598678072269438676475945),(1603,137455329886427),(1604,309519165702428369790238531609),(1610,9482747966750614061140),(1612,16711450772),(1616,16711983305),(1617,2535603292889062637183731960750121),(1630,2097401),(1631,2535603292889062664220725840674864),(1637,2535588435189964634488698168541216),(1638,124808865546388),(1641,7859182271293958594710),(1643,76171514163677233965932569),(1652,17181909145),(1655,3023169),(1659,1157562001888378944),(1661,89464679944441726964629529),(1662,140204713124024),(1663,16711360573),(1665,2576168111189487141387865214869552),(1668,125359158362309),(1678,886400735498763035597200875593),(1680,17181909205),(1682,136904768659640),(1686,96718677547956825762431021),(1691,314473646385435442613838135344),(1695,9445818464106941358256),(1700,633898146455031147735266369681),(1702,38388006967746293205008420),(1707,614092012852929720479681036489),(1711,1053968221517553861),(1712,25390246441303525124259844),(1714,777463219196379063835288641562),(1729,14295769245),(1731,38388006967746293205270566),(1732,9482747966749674209344),(1736,107598678099293235598630948),(1737,13134644792563942072356),(1739,9482747966750479515712),(1740,9482747967849185853504),(1743,1157562001754292288),(1744,134153371885716),(1751,139100973129882),(1754,136901748301977),(1755,1121512865984577580),(1756,13577880060690826919984),(1762,55615273738279747003916336),(1764,37783433377474536360345636),(1776,130871274849560556856459300),(1780,106115422945446),(1781,139104127590618),(1782,136353602519124),(1785,1031441426750709908),(1788,1144036915731415198),(1789,136355147104460),(1791,1148554808472903833),(1796,1098981125764915353),(1800,1157561452132696160),(1801,1139539363418030293),(1805,9445872513900344877244),(1808,1080989268317118505),(1814,1135043461647204461),(1815,1148547112965415122),(1817,107599010140682712871411717),(1818,125358553669749),(1833,134151425695892),(1834,14295769276),(1835,905319193217540233),(1837,1117002665797935145),(1838,117661166739541),(1839,9224403481030506987717),(1843,9445818464107210014865),(1845,1117025214645706970),(1846,1117025214645616684),(1852,1148548761561784510),(1853,77380144848956864553558161),(1867,16711647385),(1872,136353803935829),(1873,1253479),(1874,13134644787066249257001),(1875,101165808427156),(1880,14765695124),(1882,1761433),(1883,136353670176865),(1894,9187541524128665870537),(1897,139104396091610),(1910,732891031327407791653662302216),(1911,13135108664975163940900),(1912,136343804387353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x322445d82990e89 0x18540098135106a 0x1a2c3648c950d82 0x21dc00b80cd1272) (w 0x4d60cf80cd0726 0xd3c051c0a3125d 0x2fa09ac135019a 0x98475180a50b9a)) (q (w 0xa9411a4135826a 0x4d6316813504be 0xd3e05986e30c29 0xe4e46186d91205) (w 0x20fc1a786c905bd 0x5c0f043b58f7a 0xfbe2b589fa83c3 0x279a048c0910269))) (q (q (w 0xfb21f8c66d05c6 0x267c0b7867b00ae 0x71c115876d125e 0x93442b8451051a) (w 0x4c449b88771b6e 0x4d40668013000e 0x20ec2db83ee80af 0x3244178a1f0b2a)) (q (w 0xc043fb84190576 0x1fbc3ba87370e46 0x20b440084530fe6 0x4ac412820d0c46) (w 0x22ec56483f087db 0x24c407882307da 0x67c02b88351086 0x1b3436086c90c2a)))) (q (q (q (w 0x22406680130c5a 0x165202bc091026a 0x106433a882f094e 0x209c328883b0ad6) (w 0x210c422844b0c46 0x20d43de83b50f02 0x15c16f80130c5a 0x4a0cfc091019a)) (q (w 0x16521dac19f0836 0xadc45d88f517d2 0x90c529841f13aa 0x38d433a807d0fce) (w 0x215c413845103b6 0x365c49c8db70ca2 0x1b8c36c8615076a 0xb7c09a80130c5a))) (q (q (w 0x67c04880cd00ae 0x9140f6808e8027 0x107403e88c30486 0xb7c0cf80130596) (w 0x334316809100ae 0x9544d68255026a 0x15e2918d1c8027 0x1f64218007126d)) (q (w 0x33a437181e10165 0x4ea047c3e30b9e 0x14e452240918526 0x7c7768012819b) (w 0x1dbc3a48887049a 0xb7c60c8905108a 0x3343ce8017011e 0x8ca09ac3e305da))))) (q (q (q (q (w 0x3343ce8845083e 0xb7c60c890505da 0x3361f18017011e 0xb7c31586c50c8d) (w 0x4a0cfc3e3011e 0x21140cf80cd016e 0x4d41f18017011e 0x23e1f18017110e)) (q (w 0x4a066c1710651 0x199454b41358bfe 0x23c60a80b2833f 0x1102047c62d0b9e) (w 0x2ca0edc2cf02a2 0x95404741ed84be 0x1ee03d8a94811f 0x5ac2bb828f04ad))) (q (q (w 0x1994709812c8467 0xabc31986910cc6 0x1241bd412d8b22 0x198c332808f11aa) (w 0x1a44096868b0e5a 0x1262c882af0c66 0x4c096c1711931 0x2c6c3db8914848b)) (q (w 0x1d0212bc6210ad6 0x1fbc28f87231b72 0x81c2b9867b13d6 0x2de43e842cb8516) (w 0xed614583d8859f 0x18842b5816b0241 0x107c35543e38516 0x32f4423824d109a)))) (q (q (q (w 0x1dcc355884c87db 0x1d241ec87d50516 0x80c1f68bbb0e8e 0x5ac04788610a4e) (w 0xfb665e88470026 0x9541f6859510a1 0xcb474b43ed8c5a 0xbb4366886700c2)) (q (w 0x23c430884f1006 0x208c65e8013108e 0x1f4c5a4432d87da 0xa2c43383d90d4a) (w 0x2144196884d002e 0x32f41f688230b9a 0x149c00985730406 0xcb6423808f10c2))) (q (q (w 0x208a1f6c6210eb9 0xa2c580884b018a 0x1b34352884d0206 0x1fb41f68867197a) (w 0x364c3dd87b50eea 0x954310816b065a 0x21840098573108e 0xee416540c5811e)) (q (w 0x21441a386230896 0xe7c50f884d10ae 0x95404788610d9a 0xb2e062885d0026) (w 0xe7c42883af10ad 0x9541658867143e 0x23c43080130ae6 0x215a165c0c510ba)))))) (q (q (q (q (q (w 0x21441a383af1372 0x11fc2428859143e 0x80c12a865103be 0x21840098573108e) (w 0xcb6062885d011e 0x1c8c5a481d310a1 0x2dc003877110ae 0xcb443386cd109a)) (q (w 0x80c12a82cb1046 0x31442e80130ae6 0x23c43088470a42 0x219c00b884c83a7) (w 0x74c35286ab0597 0x31442e8585197a 0x1b0416540c584aa 0x308c06288650db2))) (q (q (w 0x31612a80c510ca 0x19ba0e9c1710dad 0x218a148c2910ec6 0x94c14f40c5818a) (w 0x12c5008c2c853f 0xf240b142cb899a 0x31ac2bb88b8865b 0x1baa1e4c99f1456)) (q (w 0x25c53243ef8d5a 0xa2c38743f18c6a 0x13e02786528883 0x96a1d1c6510745) (w 0x2bda0edc6cb03b6 0xa1c4bc445382e2 0x121634380c488c3 0x287c2ca8ea512b9)))) (q (q (q (w 0x221c0f4841f120a 0x2412253c0130c5a 0x149c75287730b9a 0x221c047896b0406) (w 0x14ac5a444d78026 0x257450f890509bb 0x1fbc3da872309ae 0x80c2b983890fda)) (q (w 0x4c443808f12d6 0x25c41548e9689af 0x33a226bc25f09ae 0x1a0406244f58d56) (w 0x97c31684f509ae 0x1216242896e89af 0xe243f687b5094d 0x23c4b586d912e2))) (q (q (w 0x18b4323801304be 0x1216242896f04be 0x3582253c41f1209 0x136c07281b502ba) (w 0x15bc5c78c4f05a2 0xa24003816b0a4e 0x1d243b68a2b0eaa 0xbc43b887230ede)) (q (w 0x129a27cc203049a 0x208427c879d1942 0x25bc047896b0026 0x129e24288d9110e) (w 0x2d2215ec2b10579 0x25c42b980b719de 0x6b4482852b057a 0x221c047896b0406))))) (q (q (q (q (w 0x25c215ec09f0026 0xaf44ae83e3186a 0xb7c25380c5013e 0x4c443848511b2) (w 0x2d44b7808f12d6 0xc741c18756857b 0x33ec562840f0dea 0x197c1ba8305038e)) (q (w 0xa2c3b687470fa6 0x9343dc8971076a 0xaf41018821000e 0x221c293801302d6) (w 0xc764b7808f12d6 0x2b421bacda10189 0xc741c1c8d919ee 0xc7615e896f0c5a))) (q (q (w 0x251a1c1c62d0705 0xc8c20b843f07e2 0x2b944e5876d133e 0x25ac3168905141e) (w 0x4c1448887011e 0x32841c18711018a 0xc744ae838305be 0xaf64b780b5057a)) (q (w 0x135c0f0c1e100c9 0xaf64b782bd108a 0x312024c1fd0091 0xeb439241498292) (w 0xb7e1498b8683fb 0x137218ec1e70481 0x3121c1c2030ae6 0x12d42fa43f188d2)))) (q (q (q (w 0x12162b88b8488d3 0x11441f9809b0189 0x33fc33d44a7887e 0x1c8c0bb85dc89af) (w 0x18ec3f387ef1326 0x4a26ec5210b56 0x5dc2eb45398ae6 0x1f9c3f789930e46)) (q (w 0x238429c84a509ae 0x14842d5863b1026 0x23da0bbc2630b0a 0x135c30f84a70666) (w 0x1ff44cf87230a72 0x16140bb83c50ff2 0x5c6cc8879127a 0x23ea0bbc2630ca2))) (q (q (w 0xe8c2098585030e 0x135c15e87e713aa 0x20c07643a384c6 0x34941ac802900d2) (w 0x26c0a18cd30186 0x1144062402984c6 0xa621f84a70052 0xa601485390745)) (q (w 0x23c2098a1f11fd 0xaf40bb802912ae 0x19cc04784a304c6 0x1a631d80ac8053) (w 0x34941cf85410a15 0x19cc04784a304c6 0x26c03485348137 0x98c15e80291a4a))))))) (q (q (q (q (q (q (w 0xa6339808f0946 0x1a626a809d0489 0xe2406240298052 0x1a7c0ef82a709ba) (w 0x80c030892f0b0a 0x1944009857310ee 0x19cc04784a304c6 0xa46c488df1022)) (q (w 0x23d204dc2bd002e 0x80c29387230ee6 0x353443b87ef0b9a 0x5842288323051e) (w 0x36d455a892f018a 0x98c31680130f9a 0x5c6c4809b1176 0x19cc04784a30052))) (q (q (w 0x26743458029857a 0x267434540298052 0x37e4002409b8d56 0xa404d40ad8982) (w 0xa615e801700ca 0xaf400b8d970d15 0x104c4a2409b8052 0xe7c4ad40c39206)) (q (w 0x1e0474b82a900d2 0x5c05a80290136 0xe9472e4029857a 0x23ea034c3470052) (w 0xa403485850832 0xaf400b806504c6 0xaf400b806509ea 0x23c50f895680cb)))) (q (q (q (w 0x13740ef406984c6 0x80c32885730eee 0x26c39f895a8137 0x98c40b88e510fa) (w 0x287c2e6801300d2 0xaf4014806504c6 0x2212032c1e109ea 0x2212034c903145e)) (q (w 0x189403485cd0eba 0x1fa445d40698026 0x192415085bd00c2 0x98446d880d11ee) (w 0x2d400b87810c5a 0x1ddc3f3840d0832 0x4c2b780690ca2 0x6c4243854881db))) (q (q (w 0xbe40ee84810bb2 0x29ec1e28bc7002a 0x18ec26285ab1b22 0x1c8c07685cd0b6e) (w 0x1fbc4c989d50f6a 0x19443bb87e70fda 0x189426a808f00d2 0x1e0427a80130ade)) (q (w 0x312034c017016a 0x1a415e40ed828a 0x1e02032c0650052 0x189c00b80b516ca) (w 0x1852032c2bd00ca 0xa41f4862d16ca 0x5c047806511a6 0x1440244029857a))))) (q (q (q (q (w 0xbfc15e40498c66 0x1963a9882480a3 0x2092034ca5f0579 0x5c00382bd0dc2) (w 0x51644182a910da 0x209428b8a110c91 0x18b400380871692 0x23c44080130ae6)) (q (w 0x2c4401441779106 0x776441844d0363 0x220c3168a111405 0x14f443e8d9302c2) (w 0x1c41289ed0b9a 0x106443881dd10da 0x112c33d87ed0f6a 0x514442857304f6))) (q (q (w 0x220c009808f1102 0x20943528ce8828b 0x220c00b8007057a 0x7740f4886c83bb) (w 0xf5a0a2c883028a 0x25c06641e194a2 0x13c2bc40cd8c72 0x91658f82bc809f)) (q (w 0x209420f86ab1335 0x21dc122869b0052 0x916441825f028a 0x76410482c509d9) (w 0x27940b3838b02f2 0x21f46e486210722 0x20141fe83490322 0x23c44081870cae)))) (q (q (q (w 0xe24113887c82cf 0x21e40f48a1f07ba 0x61c15e863b02ce 0x91443881b11622) (w 0x221406288bb0cae 0x97c15482a70526 0x4c0a2887704f6 0x59e441808f1102)) (q (w 0xaf4132803b0569 0x59c4368673002e 0x51443b88830026 0x9e403f824e82f3) (w 0x169450f805d1cf2 0x176415b88710b7a 0x1dd439183011692 0x4ac1c487f30fde))) (q (q (w 0x266c69286a50a2e 0x15cc339808704f6 0x1abc009808f1102 0x18e41ee861d0536) (w 0x19b4441814510ee 0x5c15e81791176 0x10202ec16710da 0xaf4441824b04c2)) (q (w 0x1fe0b3886d002e 0x2541bc81150365 0x20c414805f058e 0xc0c17181050ed6) (w 0x21dc01d82b50cda 0x5c15e8013028a 0x19cc441816710da 0x1fc102807f00ba)))))) (q (q (q (q (q (w 0x59c4368017057a 0x5c436403b9106 0x1a4436086d9057a 0x15bc442887d0096) (w 0x23c440855d0ae6 0x17e01d8b8680bb 0x5c436807f84be 0x13ec0204095857a)) (q (w 0x3a5c04a807f10da 0x287c5d440418076 0xec00983eb02e2 0xa4412804110ee) (w 0x2c4415e407f8d36 0xaf203fc07f012b 0x1fc436801719fa 0x21f445e8d92820b))) (q (q (w 0x21c42e689ed0a7a 0x1fbc3da872302ee 0xa2c225867b0fda 0x7744128105110a) (w 0x220403f886d000e 0x4c316805d011e 0x95402088770076 0x31202ec8830083)) (q (w 0x23c440407f813e 0x5c46a409f9106 0x7fc40a88d2820b 0x1643098156828b) (w 0x1acc25783d3084e 0x55e24c857f0cc2 0x15fc0b3c633084d 0x58c59d81a882ef)))) (q (q (q (w 0x15fc0ab85f303c6 0x5e624c86b30b72 0x133c29b8d0906b9 0x5e40e8855b0692) (w 0x78c02c807102ee 0x12640ab8aa50be6 0x16e42b486b3011e 0x1adc330857f07de)) (q (w 0x1c633086b30b72 0xdec248845b01cd 0x1c603886610d66 0x11ac0b340e78b1e) (w 0xdea038c0e700e2 0x39e57f82a9079e 0x99c6b281990299 0x131c2b384d8829b))) (q (q (w 0x15fc33184f682af 0x412073c6b301ce 0x1c603882bd011e 0x94c2d940e781ce) (w 0x90c0be810882cf 0x67437e41098482 0x116c54b41778336 0x1c407386650d66)) (q (w 0x1b2c0828e1080e3 0xc4a073c08f0b9e 0x235a0bcc25d0526 0x5f4287407d80fa) (w 0x18d42328aae8323 0x6ce14981da8353 0x25c30e842f07f1 0xf842e141d187c2))))) (q (q (q (q (w 0x77600b82bc83b7 0xd420f1c4630189 0x1b7402442058dba 0x8262178c868093) (w 0x2fa113cd830189 0xf5419840a7814e 0x64c47f40bf8a86 0x14a44ac41938a46)) (q (w 0x916710808f1202 0x742123c635048d 0x133431a824709e2 0x173c1d5808f1cd6) (w 0x9140478e5b03ba 0x91e14288ba83a3 0xf8426680790e5d 0xc245c140798c6a))) (q (q (w 0x17241a2825117fe 0x18d404b85bf1abe 0x7742e783ab00f2 0x23c72d851703a2) (w 0x396c03c424f848a 0x357a03cc08f048a 0xcd41278079017e 0x396c31a81d10b7e)) (q (w 0x1e61228517011e 0x29441a284971355 0x357c2a185ef0a1a 0x1b2c31a85bf099a) (w 0x35c0578a24817f 0xf4c286855300b2 0x11645328793068a 0xeac04b8079017e)))) (q (q (q (w 0x74426681dd0b9e 0x145c0478e5b0c6a 0x14ac4b34079848a 0xe9c46140af9202) (w 0x64c05781dd0a56 0xeaa05fc24500f2 0x9140ee80bf074e 0x1e603c8193015e)) (q (w 0x2fe469852b1185 0x149c12c8183119d 0x145c03c8d2503ba 0x77428b8d251722) (w 0xa4c2a840d7811e 0x93e2ab898283a3 0x235436e82a90201 0x26fa131c1dd01ae))) (q (q (w 0x13342e3804b137a 0x98c4b3852712b2 0x98e06b80790c62 0x256426686351399) (w 0x99606b89670a4e 0x99e31a85db1bf5 0x153c13383710f15 0x15642e382650c32)) (q (w 0x259c29389590c6a 0x98e06b826300f2 0x210439781cb0069 0x35c03c826307be) (w 0x72c0b280348397 0x59606b80791082 0x18e40e5c25d0b65 0x99412e82f484cb)))))))) (q (q (q (q (q (q (q (w 0x77446a81650dfe 0x25620b2c07901ae 0x259c29382658306 0xb5c08a8c5284cf) (w 0x1b2c1d680ad000a 0x77446a826309d2 0x98e06b807902ca 0x99a0fec6cb03f9)) (q (w 0x1e40b28263079a 0x1474132416581ae 0x1e603c80d702ca 0x1b6a06bc3d11cf5) (w 0x120b2c2510d96 0x98e1e68e6b0926 0x17d42be848d07cd 0x4fc33b8a510b2e))) (q (q (w 0x12132c3cd0d96 0x98c0564267891e 0x98e1e68e6b04ce 0x12f408a81170491) (w 0x294410b8bd312f6 0x374131859703ca 0x9941e686cb02d2 0x1c7c065883c82d3)) (q (w 0x165c06b809314a2 0xf2065c2a70d96 0x11742c484371796 0x32c2c5858d1cd6) (w 0xf3436580c5054e 0x250a01ec26502d2 0x259c01e840d06fe 0xeac03c8517126a)))) (q (q (q (w 0x185201ec1dd0a42 0xf4065c08f165e 0x77428b85210756 0x1aac2b0403d80f2) (w 0x5a612c859481af 0xda42aa8d570435 0x16b41f2840b0c3a 0x1c720f2c4cd0686)) (q (w 0x9442088841029e 0x24d40ee88d5081a 0xf40f2894300f2 0xf631b84b90a2e) (w 0x2354480841902c9 0x24d401e80af03ba 0xd9c5be41e580f2 0x1ce418485f71cd6))) (q (q (w 0x8bc14f80a500e6 0x15e41ca814b043e 0x1a2449a4073899a 0x235428b80731082) (w 0x396c03c80af03ba 0x17da039c1e5007a 0x79654a830707a6 0x190a039c63700e5)) (q (w 0x106c3c6421b8d56 0xa43c880bf0436 0xf4039808f0c52 0xf603c81dd0a2e) (w 0x35c293841b125d 0x91403c85170196 0x18b401e808f0b6e 0x234c29388ce80e7))))) (q (q (q (q (w 0x20ea05fc03d03ba 0x145c06580730a4e 0x2fc014803d00f2 0x149c41f4073811e) (w 0x11460940bf9076 0x77446a82450d96 0x259c28e8079126a 0xf403989590a4e)) (q (w 0x86e024896c8197 0x1e449a841b0195 0x1b2c02240cb80e6 0x149c09d8966808b) (w 0x77446a803d12b2 0x4ee03980cb1082 0x4ec073840d0f7d 0x149c4b38079126a))) (q (q (w 0x32c420803d12b2 0x77446a82a700e6 0xe5c1af413b80e6 0x52c012821f0f82) (w 0x1e428b857907a2 0x32c420851d048a 0xf44ac852712ce 0x960ee807311aa)) (q (w 0x6640cd81370871 0x2f40da82010112 0x4540f987370e4e 0x2b45ac87f301ee) (w 0x140b585770f32 0xf342cd836d0f46 0xd0c4a1840d075a 0x24445d8287004a)))) (q (q (q (w 0xaf428b821b08aa 0x24d440e88eb048a 0x149c4b3851d00f2 0x4ec062803d12b2) (w 0x2354065884104ba 0x3ada012c1dd00e6 0x39c065884100f2 0x25642938967004a)) (q (w 0x312012c073007a 0xcec6c8403d81ea 0x4a43f687b51b8a 0xf7c22c83f480e7) (w 0x7fc07e82f080f3 0xed43b68d2c8113 0xf643a340ad83fe 0x2354145801f1dda))) (q (q (w 0x32e20c8900817b 0x30e40af81890369 0x5ac264819b044a 0x25641a9879c81eb) (w 0x4a624a82bc81fb 0xdec0c5861b0351 0x13f4199853b1536 0x1b3c15e41378c6a)) (q (w 0x52e17182bc8277 0x3120afc0131269 0x173447a405580aa 0x4843e988350ee6) (w 0x192c293816b076a 0x38d4497856f05da 0x57c145808f1266 0x5c15e868b0d4a)))))) (q (q (q (q (q (w 0x1f4a090c877126a 0x15bc5c785250f66 0x48449b41898516 0x484360868a8243) (w 0x48649a8017057a 0x1fb445d80230e65 0x1a0c13b87b50cae 0x24bc04789330ade)) (q (w 0xaf435286c10242 0x1a2c64a828b1c6a 0x21dc0af8935002e 0x20d417588f48047) (w 0x1db43e980b70706 0x21dc04789330046 0x66e65080228243 0x1b7c38a819d0015))) (q (q (w 0x48c5b087290266 0x36d445d400b860a 0x192c46f88110016 0x110c242875505da) (w 0x3142b9828b0cf6 0x20d4090899f0712 0xe0c3ee8775016e 0x23c499819b11ea)) (q (w 0x1024589413390ee 0xd1475180a50e82 0x1a2c70481bf0e96 0x2dc41a81330496) (w 0x23d41c187dd0eea 0x267c1c480c50336 0xaf417688770242 0x24cc0118629002e)))) (q (q (q (w 0x32543454023811e 0x8e00980170046 0x5c0118a130d15 0x48615880c48047) (w 0x24d2099c29b0189 0x158c00540238046 0xbc423e86d50dbe 0x2e10382fd0572)) (q (w 0x62e31a83730315 0x1ea41798e2f0b41 0x171c0b783e1012e 0x2bc2908559099a) (w 0x18d4012851712ce 0x66e31a8386815f 0x133404b8df31cb5 0x66c73541a98c36))) (q (q (w 0x19a45e7419b8846 0x13940c586351bf6 0x396c2bd834507ba 0x145c05781a90336) (w 0x67a012c635004a 0x1d412140af8d46 0xaf203ac25101e2 0x11c4424419b8d5a)) (q (w 0x23c474419f8c62 0x23c41f41a991d6 0x313c37341bf9082 0x834580852719f6) (w 0xaf20eec65f0e0a 0x23c40d421b8922 0x23c47f4225903a 0x60c11f42639202))))) (q (q (q (q (w 0x8c464423f899a 0xa66ff802884cb 0x365a14dc5b104c9 0xa4c1f542a18046) (w 0xae60478e6a8563 0x2ba162c08f1cd9 0x4c5e540af88b6 0x4060478100858f)) (q (w 0x139a171c5010661 0x9443ef42eb8cce 0xbd631c85da85e7 0x8da060c23b0181) (w 0x149c3e242378c6e 0xb2e15482ca8477 0x11202bc63f00ad 0x8b4069404589d2))) (q (q (w 0x8b6290878281a7 0x79217cc6cb0e41 0x18d41c741e58612 0x2ae14480aa85fb) (w 0x1ba2159c63b0565 0x14643a142ff851a 0xcc631089d68607 0x53200ac0150dc9)) (q (w 0x1884039414d8506 0xcd633682bc80e7 0xaf219dc6690579 0x1b3415e43438cd6) (w 0xd7e36082bc86a7 0xaf21b6c6c70579 0x1b4415e43718d86 0xdfe35a82bc86e7)))) (q (q (q (w 0xaf21c3c5090579 0x170415e438b8b72 0xb6616c82bc871f 0xaf2169c2d30579) (w 0x126c15e43918a8e 0xba617482bc872b 0xaf2173c2e70579 0xb7415e42db85b6)) (q (w 0xb9617282bc85bb 0xaf21cbc5c50579 0x1a9415e439f8a8a 0xe9635482bc8747) (w 0xaf21d3c4990579 0x1ae415e43c58d7a 0xf4635d82bc879f 0xaf21eac6b70579))) (q (q (w 0x1a6c25042bd8d7e 0xf9634d85ca87af 0x127a1f5c69b0a05 0x1a6c25f43ef8d36) (w 0x33e06780c487eb 0x312068c0d10189 0x264062440988e6 0x24e04980c48133)) (q (w 0x312153c2a70189 0x11d40624297852e 0x50e0a180c48817 0x3120a0c1410189) (w 0x11740624037806e 0x109e23680c48847 0x31221bc46f0189 0x4e40624147828e))))))) (q (q (q (q (q (q (w 0xab615680c48273 0x312077c0ef0189 0x37406d40c581e6 0xfe06e803e81b7) (w 0x54a079c0dd02a9 0x37423d415381ba 0x10e606e847882ab 0x58a06ec0dd0569)) (q (w 0x10743c042b58b02 0xf540f883d0889b 0x116e67b8cbc83e3 0x235c1f68ca1119d) (w 0x4c0598cbd0d4e 0x106c436845b0002 0x9542c280018f02 0x4c584817108b7))) (q (q (w 0x8a422684ea88bb 0x4b422e80010c5a 0xd12000c45b0026 0xe7c1ea85150252) (w 0x33c0bd422989a2 0xfcc25987ea82f7 0x41328333012e 0xd2404b82aa889b)) (q (w 0x994199844d06b6 0xe21adc53d0002 0x113600082650666 0xfdc216839902a9) (w 0x1134766809707e6 0x18ac0d3833306b6 0xfba0aac00104ca 0x311a1adc407022a)))) (q (q (q (w 0x9921f7c1a30e9e 0x32f2203c0011a42 0x17ec167444d976a 0xf74436875d0476) (w 0x413280131196 0x1d72167c0b30b56 0x21b42b781450f0e 0x1134059808f059e)) (q (w 0x101c35388cf0026 0x1a9c20f88c30e1a 0x9940d38781080e 0x52c15e41a78002) (w 0x1fc3d042bd866a 0x232a167c36f0712 0x2294376826f0f5e 0xf6c03082b70986))) (q (q (w 0x2d240b98cf70482 0xf643a387d3031e 0x4745c3801f04f6 0x161432388c3119e) (w 0x2304405824b030e 0x1e0400082650c56 0x69c46b80b30ae6 0x476009808f028a)) (q (w 0x136c21f807f139d 0x1d1c51583c90996 0x7c310897302d6 0x4132870d1186) (w 0x235c05985730f02 0x4c0478145034e 0x19c4467411d823a 0x1fa08ec4b9023a))))) (q (q (q (q (w 0x413281ad02aa 0x11fc4dc88ca82ab 0x194415981df067e 0xa3c20f8cbd19ee) (w 0x15cc3c0800104ca 0x23c0a281a711ae 0x230c05985210026 0x32620a2c11d068e)) (q (w 0x51403f89c10752 0x4740aa800104ca 0x32f41678cf6828b 0xfb43da87ed04aa) (w 0x51446786211d4a 0x99431580b3023a 0x4c0d388d70002 0x52c1e7400190da))) (q (q (w 0x47610d81f08167 0x10120a2c5330bcd 0xbda0aac3dd0252 0x29c4a141a78a66) (w 0x43e08a810e814f 0xdea08ac24712d9 0x6fa0f8c3430676 0x173c120c9430822)) (q (w 0x26405d4247811e 0x59205dc117077a 0x18e44e6426f8076 0x592159c54d0a9e) (w 0x93446a82cf854e 0x21040478883011e 0x1c41bd82b316ba 0xf4217bc08f0732)))) (q (q (q (w 0xfac2fa433f85b2 0x2a5416a830707a6 0xea6047884085ab 0x29440f78469062d) (w 0xb540788b7717a6 0x18dc30e84cd09c6 0xcfc15282470546 0x24d412688d502ca)) (q (w 0x11641d480e71106 0xde4215842f085a 0x92c038808f05ee 0x85c05d8a5083df) (w 0x53c153825b0632 0x10bc75180508177 0x7be03781ee85ef 0x7821d4c6370c11))) (q (q (w 0x84208cc14f0232 0x462108c6cb029e 0x10c410881e10152 0xe6403880bb16ba) (w 0xe3c1e240a98d96 0xb6418b87690962 0x4ec1ea41198d96 0x7c4028837a83c3)) (q (w 0xb6c02c40518276 0x1c46a421185ba 0xb6e04785cf037e 0x5921ecc42306f5) (w 0x11640af43db854a 0xf6c6fd806f05b6 0x10162a58399011e 0x1a2c08282f705b5)))))) (q (q (q (q (q (w 0x83a17bc08f08b2 0x4640b283eb05aa 0x17942f083a905ee 0x178c216842f0b46) (w 0x10141cc854b1bf6 0x1bea107c071011e 0xb6c34542d58732 0x178c1cc837b08b2)) (q (w 0x94410782530a96 0x1c1c013420f841e 0xf346a4800506c6 0xb52013c4590d96) (w 0xf4c2fe42b38566 0xb5636585eb096a 0x133431b820916b9 0x15f41cc807107b2))) (q (q (w 0x2d7416742098566 0x824151c2a3059f 0x1c416a85f50e3e 0x1b2c159820f0732) (w 0x168c1ed420984a2 0x173c34481be85ab 0x1c416a42f7811e 0x82610485010732)) (q (w 0xacc1048379059d 0x220a104c39900e2 0xa3c13f42b3811e 0x256448082c5098a) (w 0x25b404786510572 0xfc444182cf811e 0x23c17b868b08b2 0x824365843f00e2)))) (q (q (q (w 0x10fc03882ce85ab 0x1b2c05d826f0412 0x2a205dc2d504ba 0x97405d842b08b2) (w 0xd6403d40a985aa 0x294418b863907ee 0x25c36583cd0586 0x1b2c1618a510bea)) (q (w 0x17a43b4407b879a 0xf5c0138053022e 0x166c01f807b0692 0xe6410782090962) (w 0x256201fc0a908b2 0xec4b6865102b2 0x1c4047825b078a 0x1c45148a950d96))) (q (q (w 0x16041bd403b8366 0x10fc25881510076 0x116410782090732 0xf5a01dc13707e2) (w 0xfc422c803f07ba 0x1418b81170232 0xf3436585e90076 0xb0c1a480268077)) (q (w 0x17d410b8a510cee 0xea013c3cd0d96 0x83c104802704a2 0x1c415183da804f) (w 0xfe013803b8732 0x14ec2fa830702c9 0x1b2c1e6820f007e 0x99c1de8246807f))))) (q (q (q (q (w 0x19dc1ec8b5d0856 0x14ec34585f5042e 0xe6403883cd004e 0x14e107857d0d96) (w 0x14c05486050789 0x15f43658399041e 0x9e013803f0076 0x10bc215820f03c1)) (q (w 0x41401380a88077 0xee047803b007f 0x74201fc08f007d 0x9fc159405385a6) (w 0x14c45d81150cae 0x9c1048901098a 0xb14038896d087e 0xae44ac83991bf6))) (q (q (w 0x14e01f808f0076 0x7fc0c681730451 0xa2c0ac824502d6 0x153c07381ef1106) (w 0x1cf401f83991bf6 0xa2c32b867d0fe6 0x1884162805311aa 0x25b401d82b912b2)) (q (w 0x157421f8071011e 0x4941f8868a80f7 0xbec06081bf05b6 0xf3c28783a7056e) (w 0x5640ff853307aa 0x1fcc3ba807b0566 0x173c45d86570cfa 0x39c0f7855d087e)))) (q (q (q (w 0x37ec2a6854b0a9e 0xae44ac86210732 0x14c46a828b007e 0x23c4b6803b058a) (w 0x152c01f80b300e2 0x39c01d8dfb0a9e 0xf5201dc399011e 0x4a44dc403f8252)) (q (w 0x1ee17383ce80a7 0x3ba011c0070045 0xfc475840a9819e 0x131c26f40bb80fe) (w 0x4660d282728183 0xf3a0c6c02b1289 0x36a0d2c38706e6 0xfc1a241b386ce))) (q (q (w 0xe1c1e741d18a1a 0x2564292890083df 0x2e44ab420992ce 0x2e64ac895b011e) (w 0x692107c12907a1 0x31210bc21103e2 0x1fc05140c581a2 0xb9408c40d18132)) (q (w 0x3443a64119866a 0x8a6009895881a3 0x265414f817d1cad 0x5c4118424784a6) (w 0x34617680d08463 0xbb405180ff0171 0x21f4068883b049a 0x32f207fc2290ce6))))))))) (q (q (q (q (q (q (q (q (w 0x5c07f825b8746 0x102c07e40ff92b2 0x28c07f895b0242 0x3122068c2ed01a2) (w 0x8e207ecdaf1052 0x93443e40ff82e2 0x9be1d1899a84cf 0x256c22882670171)) (q (w 0x28c4cd835f0746 0x256400b82ed1076 0x34411482550b66 0x233a051c1f712b2) (w 0x1a5205cc0a3026a 0x6bc21c40d18772 0x7de1a98646835f 0x61c29085d90b56))) (q (q (w 0x165404d83528453 0x23ec114892f0c8e 0xe243f787230706 0x233c12f88e5102e) (w 0x80c5a5862d0146 0x23c4ab801310fa 0x23ea114c0b912b6 0x1fbc39183830b2a)) (q (w 0x205c328809b0eee 0x28c467825f11ca 0x4c5a589570c5a 0x2e44ad887d011e) (w 0x18b412f892f03ee 0xa9c5c380a3119e 0x28c467825f0452 0x26e05188cf03d2)))) (q (q (q (w 0xc4418982130ced 0x1d616c80748147 0xfca04dc09b12b1 0x1fc5ff40b9812e) (w 0xc6416e8a5083ef 0x97415381430626 0xaa403a421386e6 0xaa41b680748453)) (q (w 0xdac18680a284cf 0x9fe10d833e8147 0x201a151c2d3079d 0xec32e42cf8296) (w 0x5161e68533028a 0x14cc0d38d3f042d 0x18c18241a786e6 0x195c14840638eea))) (q (q (w 0x19d418f83270caa 0x267c51586210662 0x2ce19a80b28523 0x5d216ac0bb04c9) (w 0x7fc03187bb0fe6 0x2352031c28b02d6 0x48434940018002 0x66c21b81758c66)) (q (w 0x4c42042e59632 0xb5417bc001000e 0xa4433d42d580de 0x1f0c4214291933e) (w 0x18e05f8062860f 0x26a186c09b000e 0x96c4b3406380c6 0x1fcc3f7877503ba))))) (q (q (q (q (w 0x15dc310816b0206 0x4cc07f41038516 0x1fc04d81031176 0xc3413280630c72) (w 0x18e037800105aa 0x2402081c38f00f5 0x23c04d8245017a 0x1f94081805883bb)) (q (w 0x7743928139028e 0x6fc13283f100fe 0x18c2e780e705b6 0x25b2031c2d500de) (w 0x174172806304b6 0x1bc0098c1c80c7 0x3b475340e78002 0x40e031824b0132))) (q (q (w 0x18c081825b1839 0xe5c03d40638002 0x18e031805c8207 0xdea09cc43f1d61) (w 0xcec17481630b26 0x51e0f083c50686 0x58e15a821d06f5 0xfe19d838b007d)) (q (w 0x43c25d807702a5 0xfc1bd834308b2 0x4a40aa83dd0de2 0x7142c9839c807f) (w 0x1ac0b1838b06f6 0xf3408681530436 0x1bcc010406b8e4a 0xefc41985b48043)))) (q (q (q (w 0x31fc32c817f03ae 0x1ed410081b505a2 0x11043f987ed0e4e 0x8cc3bf87d305de) (w 0x7fc0b5862508aa 0xbdc2b785270512 0x1bc0df8007060e 0x18c04d8265000e)) (q (w 0x4363a980778002 0x43e318862b12d9 0x2ca0a9c07112cd 0x11842ec88bb0b4a) (w 0x1db43b8899f0e46 0x34841068841038e 0x5562b585270c42 0x11840b081cd1175))) (q (q (w 0x28ac4cf83b51576 0xe8c42081c70eda 0x18e4293856b02aa 0x38420aac28d0c42) (w 0xcb41bd41c78746 0xd0c19d83a7058a 0xfca0e6c3cf078a 0x1e41bd81c508ca)) (q (w 0x18e402b8901012e 0x1e9403540579286 0xd0c1bd406b8436 0x240403586f107a2) (w 0x6fc0e6838b082e 0x71c4b3803f1286 0x86c0a3406b8026 0xba402c83d302c6)))))) (q (q (q (q (q (w 0x1bec25b414785ce 0x51c1c5837f0de2 0xba4173805907a6 0x4c0e3896700d6) (w 0x1ae031810d00ee 0x3fa0a3cd2112cd 0xe1c05980dd012e 0x51c03586730c72)) (q (w 0x26c0868155038e 0x2ce03b80630002 0xf3c2d2838b00ad 0x641ae832f03e2) (w 0xf3417d8195056e 0x24044c987750e7a 0xd2405e87b10f76 0x2cc28e84c51d4a))) (q (q (w 0x7fc0a3808f007e 0x4940e3806b02d6 0x26c0868155037e 0x18c000828d00ee) (w 0x92c1378c1c807f 0x1dc086803f00af 0x1b9c3b8403f8002 0xc1400e801f0036)) (q (w 0x149c0ff816b0d3a 0x1ae1d18e110ade 0x2c640cd82af0da5 0x1c22059c01312da) (w 0x6d416884db0802 0x1dbc3aa8a2b0e92 0xadc17d80670eda 0x7fc0b58125079e)))) (q (q (q (w 0x2f62b785270512 0x152c2cf8a4b0171 0x18e41f4809b017a 0x119c690881d00ae) (w 0x2c6437582eb1176 0x34844b681530b9e 0xa2403580b3060e 0x15c04d83e90166)) (q (w 0xfc183812500ee 0xfe0318001021a 0xfe01f88830082 0x4c020c06f1081) (w 0x18e153807480af 0x144a035c03f074a 0x1d203bc03f074a 0x1d601f83a5054a))) (q (q (w 0x5f409480471639 0x195c20881591286 0xb6417980f11176 0xa3c007890104a2) (w 0x23403a816b0aee 0x25b449a84550082 0xe9404d80771106 0x9ca007c06b007e)) (q (w 0x2732035c293066a 0x23631c8077866a 0xfa059c4651bf5 0x3e0078075019a) (w 0xf3a03ac4650865 0x1e1205cc33b073e 0x2f61898311027e 0xf3a07fc251007d))))) (q (q (q (q (w 0xb6458c83a5017a 0xaa407f800f007e 0x6f2007c00f007e 0x65439381d90006) (w 0x1fcc09183b701ca 0x8ac17f877f0e8e 0x112c1da80ad0882 0x15bc29386250516)) (q (w 0xe106805702d6 0xfe19a813304e5 0x34b415b802b1d41 0x6fc3f9808f0eea) (w 0x112c00184410c2a 0x4b2001c05703fe 0x1eec3ba82f10132 0x28bc48185cd02fe))) (q (q (w 0x1f44b6808f0c2a 0x26c02b81ff0006 0xe0008265001e 0x8ec30a40ad80ba) (w 0x127205ec5a5070e 0x52c15e82790056 0x1c2c11d402b866a 0x185440680ff9c66)) (q (w 0x1fbc391808f0b9a 0x189407a8eef0d06 0x6743f687b50fce 0x1fcc39381b50332) (w 0x15dc0ff844b0882 0x5ac00784190516 0x1c8c07f410d8136 0x189407a86830fde)))) (q (q (q (w 0x6743f687b50fce 0x1fcc39381b50332 0x15dc0ff844b0882 0x32a07fc16b0516) (w 0xac45d810d048e 0x1c9c0da81970e96 0x5ac14581ff0fe6 0x1fb43da8683017a)) (q (w 0x1fbc39185770c4a 0x26c007844b0882 0x55c0eb83ee8197 0x2fc11d80ff1872) (w 0x32c0df880105b6 0x1c8c0da86831dde 0x1fb43f787270f6a 0x15dc14584410fe6))) (q (q (w 0x994312800f0896 0x4073816b03fe 0xaa05fc09b015a 0x16ca065c26b063a) (w 0x39c05f807d010a 0x2b602e80ad0496 0x3d415d881d0341 0x50445d802f021a)) (q (w 0x3bbc0de87e70056 0x6d40ea81970c4a 0xc040b585770e4e 0x46c0ff87f30eea) (w 0x1ed475280bd0516 0x11043f787230fda 0x16c04d800f0896 0xfc07f88ba8057))))))) (q (q (q (q (q (q (w 0xac07981bf1002 0x3a9415b81970212 0x1ed418081b51dde 0x1fcc3f687750e4e) (w 0x112c2bb828b0882 0x46c1328625001e 0x5ac0ff824b015a 0x26c000800300ae)) (q (w 0xadc206818c8057 0x1dd406580f90602 0x5fc18187bb0b4a 0x185451789030b9a) (w 0xac03e896d011e 0x92c02b81ff02d6 0x189400780010006 0x2b408d809b04ca))) (q (q (w 0x1fb41c4400380ba 0x94c2d980568057 0xcda056c0030c72 0x1a0c32b87b50056) (w 0x624417818704ee 0x6fc0b5857704aa 0x18841f480571082 0x52c06788388057)) (q (w 0x2b401540bf866a 0x4001800f0136 0x25b413085b28057 0x210c001863900ae) (w 0xe00180650056 0x1be426281ab02d9 0x1cf43da8c3909b2 0x1fcc3f682bb0a7e)))) (q (q (q (w 0xfec02181f90416 0x9340988621156e 0x34a015c6570502 0x19631c82350696) (w 0x105423f89ab1285 0x196c3cb83c1095a 0x1eb461387290cbe 0x19e43f987f10eea)) (q (w 0xa0440e824d0262 0x197c2fc40ad8cae 0x1eec3ba8c270e52 0xcbc0f88457039e) (w 0x110c1fc86850642 0x19448080ad087e 0x188401585650aea 0x4c40e88eb049a))) (q (q (w 0x32240b0863907c2 0x196140809b001e 0xdf40f8824f0069 0x259c31c80ad0197) (w 0x302067c6211912 0x110c1fc866f0642 0x196c067843f089e 0x82c3f682bb0f6a)) (q (w 0x2adc1fd804303f2 0x18e412681310c42 0x195c140881d11d6 0x15d409c80ac8087) (w 0x91428e85290086 0x2fc45d8c8900ca 0xab41f0823902c2 0x26c310800f0026))))) (q (q (q (q (w 0x1c132807f0c72 0x1dec006832a8087 0x28ac1e181bd047a 0x6a43b6844f0eaa) (w 0x2dc07486071996 0x5ac2bb828b07c6 0x1884021847703fe 0x93409880070136)) (q (w 0x360018001001e 0x1641e585070be1 0xb143ec8249042a 0x36404180d5070e) (w 0xb3c30e827509a6 0xa6408c83e10296 0xaa021c639066a 0x4c411582250352))) (q (q (w 0x223c126828d08a2 0x1fb43da81a91872 0x89432f811f0a7e 0x9343ba87290456) (w 0xa343108b370fe6 0x1fda015c13108a2 0x1b7c06480e30012 0xa3422885650aea)) (q (w 0x188459b87f30e6e 0x2b2004c5f90e2a 0xac28e80cb08a2 0x1ca420f89010012) (w 0x1fcc3ba865f023e 0x259c02188bb166e 0x8940d486210026 0x4c404d828d0456)))) (q (q (q (w 0x3c31c824d08a2 0xbfa004c00704ca 0x3400481ff0aee 0x26c3108001049a) (w 0x25b2004c003001e 0x1c5c019400d8026 0x28ac0de84db05a2 0x1db400e801b0eaa)) (q (w 0x9ec00dcb0115da 0x149c2b780d10e8a 0x4c4003808f12d2 0x5ac0ff807f049a) (w 0x1f404d800d12da 0xc46b800f016a 0x24006401d8012 0x25a4047896c801b))) (q (q (w 0x7400684f90057 0x26c00488d7103e 0xe02e8003001e 0x59a004c82b0702) (w 0x20ac004800d8c66 0xdc44b340098006 0x3141bd401d86be 0x1a5c11c85870392)) (q (w 0x67c318840b00fe 0x8842f74043855e 0xe1c299807b1cce 0xc02a87ca80cb) (w 0x3b4c0f5826480ab 0x5d434881e30816 0x18cc58c8673003a 0x574010407b8242)))))) (q (q (q (q (q (w 0x136c072802f0636 0x1d2410081b5037a 0x1dbc00887551456 0xc140448aed0eda) (w 0xa24095816b03fe 0x1a4a010c56f0a4e 0x1f670d8691035e 0x8412585b30f95)) (q (w 0x3c00186330136 0x26004805700aa 0x240df800d00ad 0xe2c1ea40098006) (w 0x3658c89910e62 0x8600981db1321 0x1560048415001d 0x19cc042802101d5))) (q (q (w 0x86000800704ca 0x285c4e3811101b5 0x264416780970162 0x20e00982af08be) (w 0x84041815b0d2d 0x1546f689430c3a 0x2c6415780130086 0x9940018673010a)) (q (w 0x860008009000e 0x52c2a880fd007d 0x1c00d403f8242 0x9340b580d10262) (w 0x6e2b78527041a 0x6c13e803f1175 0x2c64090840b0d2e 0x1c1328673010a)))) (q (q (q (w 0x4427c401b8002 0x8400d82890d3a 0x4c4001809b0a4e 0x24000824d001e) (w 0xabc00981b88023 0x8600e8cbc8037 0x1094017803102ed 0x157476981bd036a)) (q (w 0x98c3b680650eaa 0x7bc15b806705f6 0x7fc11281a9049a 0xa7445d828902d6) (w 0x7400d89670202 0x4c4003826500f6 0xf3a01fcb190002 0x2644006838b05d2))) (q (q (w 0xf7c21e400d9632 0x3c006868f1da6 0xd543bc400d9632 0x1641318e6707ee) (w 0x25c15b811700ce 0xe2c08183cf07aa 0x22ec00d89910d1a 0x744b38101053a)) (q (w 0x19cc0428b1907ba 0x6c0ad868e8037 0xfc00683dd0c3a 0x4400e802112ce) (w 0x1c098808504ca 0x19cc007809b0002 0x17400480031632 0x6ec06f826c8007))))) (q (q (q (q (w 0x6c410989668013 0x11442c1400d8006 0xd444b640118506 0xdcc04888bb0022) (w 0x3c04d888312ce 0x3600680030362 0x8c200dc2670005 0x1fb41c482a70132)) (q (w 0x6c4b68d930f6a 0x974007888302d6 0x26c00680030362 0x259c0f68646801b) (w 0x86001801d85da 0x22ea01fc37300c5 0x17401f80110216 0x26c047837312da))) (q (q (w 0x4600d8003001e 0x864b3862d0041 0xe22021c0630005 0x214568405585c2) (w 0x84021805512da 0xc00d801100ba 0x1002010c09b001e 0x1c640db80330e76)) (q (w 0x1ac337819703ce 0x22ec2d383b705a6 0x108411d82c10bbe 0x1cf43f687d506de) (w 0x80c3dd87b50e4e 0x259c3108ea500aa 0x23ac420896d1c5a 0x5ac28e802106a6)))) (q (q (q (w 0x3c04d801100ba 0x3600d800d0006 0x72008c3350545 0x214015836d0092) (w 0x17b200dc00d0006 0x6941e3861905ea 0x294410f82dd042e 0x17428b8245034e)) (q (w 0x341c3800306e6 0x8601f8002803b 0x41c01884290225 0x14fc063826901c6) (w 0x22c00486f90332 0x3d45fc82bf0c1a 0x1cdc39387b50402 0x1f9c3f987ed0ec2))) (q (q (w 0x1144093867d0c16 0x106c49a801d0042 0x4445d81150cae 0x3c0478373070e) (w 0x1740b5800d0006 0x1bc0df82250352 0x6c2bb86210ce6 0x2544b340098136)) (q (w 0x30b2004c0030012 0x76153801b80fe 0x8604281cb0005 0x97415380990469) (w 0xd4c1b6896c8063 0x10e0018063007f 0x3c58c82a900f9 0x12600485cf0006)))))))) (q (q (q (q (q (q (w 0x210c12f8cd70c89 0x214345804912da 0x10c001803f0042 0x10e11480028043) (w 0x10c4b6825f1335 0x86001803f0042 0xcc2da875b0e25 0x1ed40da8e330332)) (q (w 0x1fcc3f684c70e4e 0x195c38082570eb2 0xedc00888bb050a 0x103c160823b017a) (w 0x1a2c22583c90fa6 0x15bc0b5800d0006 0x19cc02e82030a4e 0x3c010809b0c42))) (q (q (w 0x2f2c11840118012 0xd4c01fc2510067 0x7dc00182a70022 0xb22008c003054e) (w 0x32413484290906 0x1d3c34287670346 0x18342da87c90f9e 0x88c61c81d70c0e)) (q (w 0x8ec0da85d1122a 0xedc3b087270f6a 0x1f9c3f987ed0fa6 0xe24265860b13d6) (w 0x1884008828f08a2 0xc176800f0042 0x149c2b7816b001a 0x17400482030136)))) (q (q (q (w 0x19fa006c0570013 0x304a007c2d904a2 0x3c2e989350162 0x4c16c82510486) (w 0xe00680030012 0xeac01886391d6d 0x260478003002e 0xc00b82050755)) (q (w 0x106420687aa801b 0x98c20980a6801f 0x3c49a809d009e 0xa3c228888302b2) (w 0x24006802b0ca2 0xeac12e809b011e 0x7aa004c003002e 0xa430a829b0ce6))) (q (q (w 0x5c1d5800912ce 0xaa422940098006 0x5c1d5802b010a 0x23c01f400d8006) (w 0xc00b83ab054e 0x1bdc0fa85f8801f 0x3d407d82bf0116 0x1f9c4ea87610c42)) (q (w 0x5ac10087ed0f6a 0x28f43f987270aee 0x4604d8003051e 0x94400882df1175) (w 0x3c159841b126a 0x5c1d5808f001a 0x6fc11281a90006 0x1fc4ef40118012))))) (q (q (q (q (w 0xac0f58d9f0d16 0x861d5896704be 0x84339801b0c29 0xc00b83ab054e) (w 0x6e00889670c5a 0xeac4b381350055 0x860088003002e 0x5640c3841f04c5)) (q (w 0x194414784510c2a 0x97c00d80210ce6 0x6fc00889671102 0x26c00b83ab0012) (w 0x24c1ba40098006 0x23c08280028023 0x8604780408037 0x9040228159013d))) (q (q (w 0x26c007828f08aa 0x23c001800d0ca2 0x2400d8021016a 0x5241f88724801f) (w 0x25c03c402b8d96 0x12dc09f860307ae 0x26c0ac843f0e4a 0xf3436580030ca2)) (q (w 0xac147863900ba 0x6c047800f126a 0x1e6a006c00d0012 0x7f40a2807508b2) (w 0x3c49a800d075a 0x2400d86cb011e 0x98c20e8020801b 0x33449a400d801a)))) (q (q (q (w 0x3600d808f001a 0x2600680090fc1 0x5c00081d312d9 0x1934138400d8006) (w 0xa9c312875d0a6a 0x3402e825f0136 0xc00b80010012 0x6e150868a801f)) (q (w 0x72007c00d001e 0x5c000800f021e 0x50c0bc400f8006 0x2ef459e82b70736) (w 0x55c1db88bb0b5e 0x18448884890476 0x220c0b58527081e 0x1fbc4ea87b50e46))) (q (q (w 0x24d43bb87e70fda 0x188400b80010ade 0x207447586510136 0x3c339800307ea) (w 0x7da00ec0090b9e 0x220c03088bb052e 0x4475881d003a 0xc007809b002e)) (q (w 0x18b40b4401d8012 0x404d805d07da 0x24001800f002e 0x944000401d803a) (w 0xa9c0198003002e 0x8600180170002 0x1741f6862d01ad 0x26c007801d0042)))))) (w 0xc00b80010012 0x1f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1572928),(1,1867902),(2,1153043564357484640),(3,5704785945),(4,15301738541),(5,239479832676119236778910152841354653233377930262159366),(6,136354743681069),(7,125357814816796),(8,16376143900),(9,2039852),(10,487303957775044286251988678992109318160400),(11,1040449),(13,136903425753172),(17,14227611673),(18,1117018615964311593),(19,8892398118149216018528),(20,136903493427353),(26,136353803935769),(27,79724055724060),(28,15235457220),(29,132507057758304),(30,8117414157133011845148),(35,9445732875370438467680),(37,16980599013),(40,8892384597999451160672),(41,968391031161602144),(43,360472),(44,11678236816),(46,40),(47,14295695400),(48,2576175538829464432596203228962822),(52,102816686456958),(55,153),(56,16980516960),(57,3732277841624987158159330065743913),(59,1099002568188059774),(60,1098998719897043040),(63,14295408668),(64,9445872510601205915692),(66,2007164),(67,131945757810733),(70,124259109658750),(71,2040049),(76,10268876828),(77,1867876),(80,9298190421031528144920),(81,9445602263833814761516),(84,8117414171977224192028),(85,96718234826095757459955737),(87,139102919336032),(89,9150639024383408644192),(91,96718677692073662367473689),(92,1153050709974827110),(93,14294974492),(97,1135024767264325729),(109,981886983952621597),(110,9298023808194400591901),(112,9445818464106740031689),(118,88520954478620),(119,8117414157133414563868),(120,12953567398),(130,16644571263),(132,855785095075856486),(142,633900866833331733170140012640),(148,122609975935072),(151,129661463554701342867070988),(153,12685107228),(155,1085493418573504608),(157,141303418437728),(158,95668317397088),(164,106113677393948),(166,3501383071578177821898116451357111458084290566),(167,106113677860960),(168,106113677795424),(171,107598678072269438676475940),(175,14227767340),(178,132504104697952),(180,1121530461124304998),(183,15369281580),(184,15302172717),(189,1058449279074795548),(190,11745419366),(193,15369674953),(194,963853889651154968),(195,1121513418694000742),(197,8892375604550803562701),(200,1071984269831037030),(201,1080973868778971177),(205,141304223744096),(214,1121522215592468628),(217,9003029023751232774173),(223,10201464856),(224,130304007561260),(225,117110941909145),(232,5192915900494116892912058423361632),(233,139103523315757),(239,314473646385435442063478226985),(242,72846488539925427925786720),(244,16711688288),(248,16845996158),(253,136905573802080),(260,1117024664285675625),(263,9445858983856384753760),(264,106115691053182),(268,140750441898028),(269,122610244370528),(275,14295769116),(278,314474553190503135473471692841),(283,1153060608466002113),(285,13577312605488040747049),(287,8781681621062454132838),(288,1117010365533519957),(291,905311496636145766),(301,16711139424),(305,13422690376),(306,14228652116),(319,9445858986055609335904),(328,567611759402317255618746261086194138185756),(330,106115557187628),(335,10738671752),(338,12953559084),(341,1031442526463664276),(344,136902151200932),(348,132507057823962),(353,9445701354021337686112),(355,9999581212),(357,1139544861512835174),(360,7221280614359363798183568682098724),(364,12953575550),(369,9445818462457472614502),(378,130306423800013),(380,596757224824436216000735395936),(382,9224421501476800209106),(389,136349643087945),(401,14020088508101261893661),(402,16375906457),(404,134153371943060),(410,16845856894),(412,136353803739161),(413,16846250110),(416,17613974854745491238333836469593194500),(417,16846119038),(418,14362935495),(419,13423403111),(422,118210453504103),(423,9482761497896232550464),(425,141303955857534),(427,1139547609218162872),(429,67405658192321095748542561),(432,12953567385),(436,134155587018971),(439,14020088509751938736173),(443,75566866754957870022484178),(445,15705260236),(449,111225787599524400567001129),(450,13208440776058035019846),(451,132507191197798),(452,14020088508101597437981),(454,633899053481513820926045339853),(456,131403384602726),(457,9482747960153409650752),(458,122610245099646),(461,136349643186261),(464,1126036811410063570),(466,141300197212256),(468,137454323122278),(471,314474553079800153035560886345),(482,1153052361390276734),(486,132505178546272),(489,132505178087520),(493,132504103944236),(498,1080995317913337983),(499,131404593086639),(502,38388006967746293204885545),(504,121510329843740),(511,139102516682936),(516,121510330736668),(519,111225787599528249327460393),(529,121510732496924),(531,121509792972828),(547,2535588435190149173989778349555760),(548,1085473624948007015),(553,1099003666357518381),(556,121510733455456),(562,121510330736736),(581,1126006022332702890),(596,11843372707403534802973),(597,1058471820809240620),(614,15369789542),(621,13134568226422339960868),(624,963880277930213401),(633,125906699354265),(635,1153060609606910145),(638,1031444725486919776),(639,89466672332403930195853320),(640,132506789388390),(642,136902620389448),(646,1071984269831225446),(648,1044959371652808806),(649,17181909185),(653,3346855095777955409303014878740488),(662,1080995317913337959),(663,136904835899494),(664,128108474212454),(666,136904835670118),(681,132507191599206),(684,1031441426146426982),(687,9335115471768325161056),(694,14430052454),(700,106113140916326),(715,77380144848955214816215136),(716,130307497500716),(720,9298240007368015970349),(733,9187550529676975063142),(740,1085496718383431782),(746,9445723878068265287776),(775,110513871855718),(778,138554572963952),(798,14295769132),(812,107598567364772951415431209),(827,106114550341728),(829,1711436585126035516),(837,17181605972),(848,1062975420436652134),(849,141304224292960),(853,141303955857504),(856,2576145827663652890332513010057222),(885,9445872513899808071776),(887,117112082899040),(897,12752191643),(913,3481969),(915,3547437),(922,1157561456628990048),(926,3547433),(933,1302681),(934,1253524),(936,262463237744553761434945765380),(940,309521885785355860172880551948),(942,38387674926352966432956457),(943,309521886228262385869476298788),(944,3383611),(946,1126003273486426156),(954,3547457),(959,309519165813086324480763338793),(967,8707894651364685938852),(970,1139547060871864416),(979,136352931561558),(986,3449189),(995,1126029114828562642),(997,16979787800),(1003,38387564200851425773183014),(1008,16107044960),(1023,134153372131512),(1027,1058450378654703660),(1028,77380587624864426986274860),(1036,64986884103286065670127660),(1043,125907034898476),(1048,134153371942956),(1082,1031445275242733716),(1114,1117018610058403901),(1117,1523770),(1225,3383655),(1227,1360025),(1229,140754200207544),(1231,3416445),(1244,122060220833990),(1246,1126034062429610197),(1247,1139547061073256666),(1248,2040040),(1254,137455329886421),(1258,3383679),(1295,136904567234744),(1297,134153036562585),(1298,14295449750),(1303,34155881083312061513310249),(1320,132504104607902),(1323,14020097521899197530172),(1345,136354744402037),(1346,1720444882952634419),(1354,12953575568),(1384,140754200461505),(1400,1153058410180968641),(1401,1139547611298857153),(1414,117110606332057),(1421,14020088513050473963580),(1426,106115221536912),(1434,1121514519010639965),(1444,111225344855152483302449200),(1451,121510733471942),(1473,14429962424),(1509,16644218908),(1512,16980123801),(1535,117110941909140),(1545,136353803837465),(1550,1116976274834137129),(1564,107598678076773038303813667),(1582,14020088513050473832525),(1584,106115556016156),(1589,107599010100150317097525289),(1599,107598678072269438676475945),(1617,2535603292889062637183731960750121),(1631,2535603292889062664220725840674864),(1638,124808865546388),(1643,76171514163677233965932569),(1665,2576168111189487141387865214869552),(1682,136904768659640),(1691,314473646385435442613838135344),(1711,1053968221517553861),(1731,38388006967746293205270566),(1737,13134644792563942072356),(1776,130871274849560556856459300),(1780,106115422945446),(1781,139104127590618),(1789,136355147104460),(1814,1135043461647204461),(1817,107599010140682712871411717),(1833,134151425695892),(1834,14295769276),(1839,9224403481030506987717),(1873,1253479),(1874,13134644787066249257001),(1882,1761433),(1912,136343804387353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6d40ab85af0ea1 0x1847198c390476 0x220c0b582030a4e 0x2074475856f126a) (w 0x1ed43f987270c42 0x2c6c3f787230fda 0x2404d800f051e 0x7600680030ca2)) (q (w 0xb442d7802f0681 0x1d640da8c7f09b6 0x149c0308c390476 0xfa4441816b0406) (w 0x1c9c3da8723003a 0x2c6c3f987ed0fde 0x343108651051e 0x15bc00188eb103a))) (q (q (w 0x3c1a5809b0012 0x26c312801a803b 0x1d7404281688043 0x2402e809b0042) (w 0x7400180170002 0x1ed4752805c8043 0x3c1478b1b0fda 0xc32880090136)) (q (w 0x63c00c83648057 0x169419085bb02e6 0x8ec26d83b10986 0x80c2938ca318d6) (w 0xac29a805d02d6 0x1fbc39e87b50e46 0xa3c58d87f30fda 0xc01086210ca2)))) (q (q (q (w 0x3c04d80090ade 0x4bc41b4019803a 0x5419e802d1372 0x264c23f8107070a) (w 0x1f6c68181df1a6e 0x1d7411d85fb0fa2 0x15bc2d584c50c76 0x2404d85270406)) (q (w 0x97c0c340158006 0x7400180170002 0x540fd40218032 0x3c1a5805d0042) (w 0x5c00080290c56 0x3e00e80190006 0x2f2c02c806d0079 0x37a4166817d061e))) (q (q (w 0xeec35880f704a2 0x103c11d843f088a 0x1f540a48c5d0cea 0x22ec13d828f0fda) (w 0x1964030875f0f6a 0x106444183ed02d6 0x24d4541800d0ca2 0x5c000809b0ade)) (q (w 0x82440e88eb0006 0x3c48080090b9e 0x22ec1498e54802b 0x54006888300c2) (w 0x2404d88eb103a 0x3600180170002 0x6c51781d31205 0x2402e809b001e))))) (q (q (q (q (w 0x3400180170002 0x3c1ff8902802b 0x5c000801504be 0xd5a00cc00d0006) (w 0x3400b800104be 0x107c421401d8006 0x540148019003a 0x3400180170002)) (q (w 0xc00b800103d2 0x5c41584015801a 0x203446d80611176 0x2404d8015001e) (w 0xc00b800100ba 0x114c000400f801a 0x9ec006862d002e 0x188400783b91946))) (q (q (w 0x2404d805d0a4e 0x7a400a80030ca2 0xc00b8001001a 0x361ad84028013) (w 0x2431e400f96ae 0x6600b8000802b 0x6200ec6ab0e69 0x42200ac003002a)) (q (w 0x1d92010c81902a2 0x1e5440440298cce 0xa944b686a30102 0x400480850026) (w 0x38b2015c003002e 0xa94015867302ca 0x4c00180170002 0x1cc2b6402d8012)))) (q (q (q (w 0x24041ed82510fc2 0xb4208841d1286 0x4004801300ae 0x174001809b002e) (w 0xb645d802b050e 0x201c0e087950abd 0xb342458677062a 0x25b435186670052)) (q (w 0x9640514029852a 0xb414a80290d56 0xc00b80010012 0x250c6c380208053) (w 0x746f4841102e6 0xa5404d821904a2 0xb3442084550012 0xb400180170002))) (q (q (w 0x8600480130052 0x109c211817b1bf5 0x52463082c70152 0xdc54a87028053) (w 0x31845e5803d01de 0x2421f814904a2 0xb600180170002 0x60418782b70fad)) (q (w 0x16ac6c985d903e6 0xbe04d85270006 0x1e9a016c0210059 0x107448080318822) (w 0x1fb43e987b5005e 0x38b429386750522 0x18941ed825112ce 0x5240048c610136)))))) (q (q (q (q (q (w 0x194433980170002 0x22ec47588410006 0x220c0158021005a 0x401080090052) (w 0x240098003002e 0x2400a815f00de 0x24009806f0736 0x2400a815e8007)) (q (w 0xf7c1bb40038006 0x18d41a1821b08b2 0x7c44e640098006 0x133431a85010316) (w 0x23445d40158006 0x110c3ba87270016 0xe0c3bf87dd089e 0xd0c13f400b8772))) (q (q (w 0x94402f4017874a 0x289416b81b28043 0x2ffc1498b830162 0x89c1288635012e) (w 0x13344a180298006 0xf4c17c402b8006 0x154c22c8369164a 0xd142e4850d1bf6)) (q (w 0xac1fe84150306 0x62c12886351082 0xae0018501099a 0xa016c6350005) (w 0x14f4001402f8c52 0xde19980028067 0xa01ec62f0005 0x13bc001403f8c6e)))) (q (q (q (w 0x10e2cc80028083 0xa022c53b0005 0x1f1c00140498f1e 0x15650f8002809f) (w 0xa02cc9bf0005 0xbf4001405f9abe 0x18e050800280c3 0xa032c8b50005)) (q (w 0x397c001406781c2 0x1b6297800280d7 0xa039c5010005 0x1564001407590ea) (w 0x1f6298800280f7 0xa040c4cd0005 0xe8400140838306 0x2261718002810b))) (q (q (w 0xa045c4fd0005 0x12c001408d871a 0x24635080028097 0xa049c1ad0005) (w 0x37ac0014095846e 0x27e41380028137 0xa050c4ab0005 0x5bc00140a38b2e)) (q (w 0x2a615c8002814f 0xa056c2ab0005 0x8fc00140b18596 0x960128002816b) (w 0xa05ec1370005 0xea400140bf89e6 0xa604080288007 0x14340be855507c9))))) (q (q (q (q (w 0x2d2060c0810a22 0x1fcc2aa873d09fe 0x1164232832306f6 0x30402083f9087e) (w 0x20c4808345003e 0x5841f08003082a 0xa44a180970652 0x210401289670406)) (q (w 0x89c010802d0056 0x2892010c251013e 0xae21d8029814a 0xc01580db0051) (w 0x15e4149804d07c2 0x8611380210386 0xc17a833b0b41 0xa600a809107c2))) (q (q (w 0x2e402f80b307f1 0x107c1d2801707c2 0xb44208901012e 0x90c01480a505b2) (w 0x94404f802105b2 0x153c2d0402192da 0x29c1f0800305ea 0x122014c09100f6)) (q (w 0xae02f837b0086 0xac19d83e1009d 0xcec02f40418012 0x10e016800307f2) (w 0x2403f83f107c2 0x1dc06e40098102 0x24040802d0472 0x29c20f80408093)))) (q (q (q (w 0x49428d40418102 0x10400580090092 0x19460e820d003e 0x210401289671202) (w 0x25c40e88d51106 0x6400a80290102 0xb41a189bc8013 0x10240f8400b8102)) (q (w 0xc021833501ba 0x2c3472980a707c2 0x2c004809d04a6 0x844b6802d0032) (w 0x1b412a8d248013 0xa004c0090017 0x23ac004804b07c2 0x4ec0e840038016))) (q (q (w 0x7c2004c081070e 0x2041c3813b011a 0x142004c0090c22 0x241e680670112) (w 0x261c380730276 0x2e04083910321 0x372008c03f0021 0xfc0528a2300d2)) (q (w 0x8bc3a6401584a6 0x7e01e82531446 0xe6a010c36905f1 0x24d420689431d6a) (w 0xfc3ff40258006 0xc4420402984a2 0xb63078003126a 0x21043a5813d048d))))))) (q (q (q (q (q (q (w 0x41446a800b000e 0xc49a807d005a 0xc2c480400b804a 0xb600189350016) (w 0x79401d80210151 0xfc040807307a6 0xd8412880bf0af2 0x2a1423f80048043)) (q (w 0x16a43b089d5029a 0x32fc3f383b10766 0x80c2958a571946 0xc2401089670ae6) (w 0x2fc1b0805b056e 0x19440168579029e 0x188c44188eb103a 0x24040128003126a))) (q (q (w 0x27c008828f0016 0xa445d896d04a2 0x10741b08840800b 0xc49a800505b2) (w 0x3782002c00b1202 0x265c14f87f302e6 0x394c45d816106de 0xfc04c80ed0266)) (q (w 0x15c101896d0c46 0x41400489670a56 0x220c0058901004a 0x1c4208253017e) (w 0xc49a800511aa 0x1c4208057002a 0x24d4002810511aa 0x7c19240058006)))) (q (q (q (w 0x2c446a80071082 0xc49a803f000a 0xc03689c08007 0x23d420f88348007) (w 0xbc12f8648800b 0x2604b80ac800f 0x24420841b1269 0x250c20a88408017)) (q (w 0x2e0018ea30016 0x1e0058033000d 0x2a2005c0a71061 0x29442fb80270baa) (w 0x90402283cd0586 0x24d40038615003a 0xfc00540158106 0xa3c11688828017))) (q (q (w 0x188c00a800b0006 0x2e0418011126a 0x2a400184490145 0xe9416c801701e2) (w 0x20c003800b0c2a 0xcec1f3852c802b 0x11c108820f078a 0x2c00383a50252)) (q (w 0x304c00180150b9e 0x2c1d2868b1082 0xc75180070106 0x1e00381e912da) (w 0xd4005c34d0005 0x13da00ac84104a2 0x5435180af0136 0x1a00bc0070096))))) (q (q (q (q (w 0x2bca00bc01717a2 0x1c01e80170066 0x3c21a8060800f 0x26e41ee8d25001a) (w 0xc1bc811c801b 0x2e128800a801f 0x15cc1d7841b105d 0x1c176834f000a)) (q (w 0x543398251013e 0x138441740058006 0x94400a8005001a 0x5e0018007068e) (w 0x3400b841f0309 0x9440038347000a 0x542898003002a 0x3420e801a800b))) (q (q (w 0x1b641c988430186 0x944003834705da 0x360018005002a 0x444cd8cd70d15) (w 0x3457880951086 0x94401f8015000a 0x2b42002c0031d46 0x1401f801506a6)) (q (w 0x2402002c0031d46 0x2c4a14007800e 0x7ec0038841082e 0x160378005007e) (w 0x333401540078032 0xdc04580a1012e 0x14000400b814e 0xdec0f8804e8003)))) (q (q (q (w 0x3600383dd0dde 0x105448080091285 0x8c0098009883e 0xce2008c00100ae) (w 0x2c1a3890100a6 0x4c02b80230022 0x2e0018001000e 0x24a008cef10001)) (q (w 0x1c8c2074013812e 0x2dc2b98771088e 0x4126800b0516 0x2140358038802b) (w 0xe5400a89030096 0x98c47b89b907ba 0x1741a381930a0a 0x240478013010e))) (q (q (w 0x4003841f082a 0x2cd2004c0030016 0x267c1c4867b00fe 0x2d2420987d3106e) (w 0x1f2c42180630ae6 0x4c103882f0a3e 0x40048841037e 0x152001c0030016)) (q (w 0x210420c882f04aa 0x400182650046 0x96c4204003800a 0x12a2002c0070006) (w 0x1d44b380ab087e 0x105c48080bd0176 0x3400580111286 0xc000803f00f2)))))) (q (q (w 0x25c001800704b6 0x3c02c4005800a 0x12c0cd80710dd6 0xc002800712da) (w 0x16001800704b6 0x8c420800704b5 0x1bc0018001000a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  intro h44 h60 h64 h73 h84 h90 h91 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3895,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1194,(R u44 Z2177 44),(R u57 Z2919 57)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R Z3995 u84 84),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1504,Z2385,Z3186⟩,⟨⟨(R u7 Z719 7),(R Z4111 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1630 u64 64),Z2618,Z3328⟩,⟨Z971,(R u37 Z1908 37),Z2783,Z3645⟩⟩,⟨⟨⟨Z163,Z3937,Z163,Z163⟩,(R Z1229 u84 84),(R (R u44 Z2244 44) u60 60),(R u57 Z2951 57)⟩,⟨⟨Z493,Z4015,Z493,Z493⟩,Z1535,Z2434,(R Z3232 u64 64)⟩,⟨⟨Z764,(R Z4127 u60 60),Z764,Z764⟩,Z1712,Z2654,Z3386⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),Z2803,Z3727⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3957 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2330,Z3096⟩,⟨⟨(R Z597 u108 108),Z4065,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1563,(R Z2487 u108 108),Z3291⟩,⟨⟨Z795,Z4143,Z795,Z795⟩,Z1787,(R Z2696 u84 84),Z3501⟩,⟨Z1106,Z2034,Z2841,Z3789⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3976,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 Z1436 90),Z2362,(R u121 Z3132 121)⟩,⟨⟨Z675,Z4087,Z675,Z675⟩,(R u91 Z1591 91),Z2567,Z3307⟩,⟨⟨Z864,(R Z4159 u60 60),Z864,Z864⟩,(R Z1868 u108 108),Z2755,Z3589⟩,⟨(R u71 Z1161 71),(R u121 (R u73 Z2100 73) 121),Z2886,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3907,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1198,(R (R Z2221 u108 108) u123 123),(R u57 Z2924 57)⟩,⟨⟨Z440,Z4001,Z440,Z440⟩,Z1514,Z2394,Z3199⟩,⟨⟨(R u71 Z736 71),Z4115,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1636,Z2627,Z3339⟩,⟨Z977,(R u37 Z1912 37),Z2790,Z3665⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3944,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u90 Z1326 90),Z2299,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z525 91),Z4053,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u90 Z1539 90),(R u44 Z2446 44),(R Z3236 u64 64)⟩,⟨⟨Z772,Z4131,Z772,Z772⟩,Z1732,Z2663,Z3427⟩,⟨(R (R Z1070 u69 69) u81 81),(R u101 (R u71 Z1988 71) 101),Z2808,Z3756⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3961,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2339,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z609,Z4070,Z609,Z609⟩,(R Z1578 u27 27),(R u57 Z2497 57),Z3295⟩,⟨⟨Z800,Z4147,Z800,Z800⟩,(R (R Z1817 u67 67) u97 97),Z2722,Z3510⟩,⟨Z1121,Z2051,Z2855,Z3820⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z3980 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1470,Z2368,(R u121 Z3142 121)⟩,⟨⟨Z688,Z4095,Z688,Z688⟩,(R u91 Z1598 91),Z2577,Z3311⟩,⟨⟨Z876,Z4163,Z876,Z876⟩,(R u37 Z1879 37),Z2762,Z3613⟩,⟨(R u71 Z1169 71),Z2117,Z2898,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,(R u44 Z2227 44),(R u121 Z2931 121)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4007,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R Z1521 u26 26),Z2411,Z3206⟩,⟨⟨(R u71 Z746 71),Z4119,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1654,(R Z2644 u123 123),Z3359⟩,⟨Z994,(R u101 Z1934 101),Z2794,Z3689⟩⟩,⟨⟨⟨Z267,Z3949,Z267,Z267⟩,(R u90 (R Z1335 u89 89) 90),(R u101 Z2311 101),(R u121 Z2978 121)⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z4057,(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,(R u90 Z1545 90),Z2465,Z3247⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1750,Z2676,Z3451⟩,⟨Z1077,Z2011,Z2817,Z3775⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3968,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 (R u90 Z1421 90) 91),Z2345,(R u57 Z3106 57)⟩,⟨⟨(R u73 Z632 73),Z4074,(R u73 Z632 73),(R u73 Z632 73)⟩,Z1582,(R u121 Z2525 121),Z3299⟩,⟨⟨Z804,Z4151,Z804,Z804⟩,Z1831,(R u101 Z2736 101),Z3521⟩,⟨Z1128,Z2056,Z2860,Z3826⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z3987 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1494 u89 89),Z2372,(R u121 Z3150 121)⟩,⟨⟨Z702,Z4103,Z702,Z702⟩,Z1609,Z2586,Z3316⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z4167,(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,(R u101 Z1891 101),Z2767,Z3617⟩,⟨(R u71 Z1175 71),(R Z2164 u108 108),Z2908,Z3878⟩⟩⟩,⟨⟨⟨⟨Z141,Z3929,Z141,Z141⟩,Z1222,(R u44 Z2234 44),(R u121 Z2940 121)⟩,⟨⟨(R u90 Z478 90),Z4011,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1531 90),Z2418,Z3210⟩,⟨⟨Z754,Z4123,Z754,Z754⟩,Z1658,Z2648,Z3380⟩,⟨Z1025,(R u101 Z1939 101),Z2798,Z3708⟩⟩,⟨⟨⟨Z288,Z3953,Z288,Z288⟩,(R u90 (R Z1339 u89 89) 90),(R u101 Z2320 101),(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨Z567,Z4061,Z567,Z567⟩,Z1555,(R Z2483 u108 108),(R Z3259 u123 123)⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,(R (R Z1761 u66 66) u97 97),Z2684,Z3469⟩,⟨Z1100,Z2028,Z2834,Z3782⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3972,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 Z1427 91),Z2356,(R u57 Z3116 57)⟩,⟨⟨(R u73 Z644 73),Z4078,(R u73 Z644 73),(R u73 Z644 73)⟩,(R u91 Z1586 91),Z2563,Z3303⟩,⟨⟨Z810,(R Z4155 u60 60),Z810,Z810⟩,Z1860,(R u101 Z2745 101),Z3531⟩,⟨(R u7 Z1146 7),(R u57 Z2067 57),(R Z2881 u64 64),Z3830⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z3991 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1499 u89 89),Z2377,(R Z3181 u64 64)⟩,⟨⟨(R u7 Z707 7),Z4107,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1617,Z2592,Z3321⟩,⟨(R Z938 u27 27),(R u101 Z1901 101),Z2772,Z3632⟩,⟨Z1187,Z2168,(R u57 Z2914 57),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3897,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1195,(R (R Z2217 u108 108) u123 123),(R u57 Z2920 57)⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R (R Z3996 u60 60) u84 84),(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1508,Z2386,Z3187⟩,⟨⟨(R u7 Z720 7),Z4112,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1631 u64 64),Z2619,Z3331⟩,⟨Z972,(R u37 Z1909 37),Z2784,Z3651⟩⟩,⟨⟨⟨Z164,Z3939,Z164,Z164⟩,(R Z1233 u84 84),(R (R u44 Z2248 44) u60 60),(R u57 Z2952 57)⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z4016,(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,Z1536,Z2435,(R Z3233 u64 64)⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,Z1724,Z2657,Z3388⟩,⟨(R Z1049 u5 5),(R u37 (R u7 Z1971 7) 37),Z2804,Z3733⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3958,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2332,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R Z598 u108 108),Z4067,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1568,Z2488,Z3292⟩,⟨⟨Z796,(R Z4144 u60 60),Z796,Z796⟩,Z1799,(R Z2697 u84 84),Z3505⟩,⟨Z1109,Z2036,Z2843,Z3792⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z3977 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1439,Z2365,(R u121 Z3136 121)⟩,⟨⟨Z676,Z4089,Z676,Z676⟩,(R u91 Z1592 91),Z2568,Z3308⟩,⟨⟨Z865,Z4160,Z865,Z865⟩,(R Z1869 u108 108),Z2757,Z3604⟩,⟨(R u71 Z1163 71),(R u121 Z2102 121),Z2887,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3909,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1199,(R Z2222 u123 123),(R u57 Z2925 57)⟩,⟨⟨Z451,Z4002,Z451,Z451⟩,Z1515,Z2401,Z3200⟩,⟨⟨(R u71 Z739 71),Z4116,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1642,Z2630,Z3341⟩,⟨Z982,Z1931,Z2791,Z3666⟩⟩,⟨⟨⟨Z247,Z3945,Z247,Z247⟩,(R u90 Z1328 90),(R u101 Z2304 101),(R u121 Z2975 121)⟩,⟨⟨Z526,Z4054,Z526,Z526⟩,Z1541,(R u44 Z2453 44),Z3237⟩,⟨⟨Z774,Z4132,Z774,Z774⟩,Z1734,Z2666,Z3433⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 (R u71 Z1997 71) 101),Z2811,Z3757⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3964,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1394,Z2341,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u73 Z626 73),Z4071,(R u73 Z626 73),(R u73 Z626 73)⟩,(R Z1579 u27 27),(R u57 Z2499 57),Z3296⟩,⟨⟨Z801,Z4148,Z801,Z801⟩,Z1818,(R u101 Z2729 101),Z3512⟩,⟨Z1124,Z2053,Z2856,Z3821⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z3983 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1471,Z2369,(R u121 Z3143 121)⟩,⟨⟨Z699,(R Z4097 u60 60),Z699,Z699⟩,Z1603,Z2579,Z3313⟩,⟨⟨Z877,Z4164,Z877,Z877⟩,(R u37 Z1880 37),Z2764,Z3614⟩,⟨(R u71 Z1171 71),(R u44 Z2128 44),Z2901,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1210,(R u44 Z2228 44),(R u121 Z2932 121)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4008,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R u90 Z1527 90),Z2412,Z3207⟩,⟨⟨(R u71 Z748 71),Z4120,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1655,(R Z2645 u123 123),Z3372⟩,⟨Z995,(R u101 Z1936 101),Z2795,Z3690⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3950,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u90 (R Z1336 u89 89) 90),(R u101 Z2313 101),(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u91 Z538 91),Z4058,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1546,Z2475,Z3251⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,Z1752,Z2678,Z3452⟩,⟨Z1092,Z2023,Z2824,Z3776⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3969,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 (R u90 Z1423 90) 91),Z2346,(R u57 Z3110 57)⟩,⟨⟨Z635,Z4075,Z635,Z635⟩,Z1583,(R (R Z2537 u81 81) u97 97),Z3300⟩,⟨⟨Z805,Z4152,Z805,Z805⟩,(R u44 Z1836 44),(R u101 Z2738 101),Z3525⟩,⟨(R u7 Z1137 7),Z2057,Z2869,Z3827⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z3988 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1495 u89 89),Z2373,Z3158⟩,⟨⟨Z703,Z4104,Z703,Z703⟩,Z1611,Z2588,Z3317⟩,⟨Z917,(R u101 Z1892 101),Z2768,Z3618⟩,⟨Z1182,(R Z2165 u108 108),Z2909,Z3879⟩⟩⟩,⟨⟨⟨⟨Z155,Z3931,Z155,Z155⟩,Z1223,(R u44 Z2236 44),(R u121 Z2942 121)⟩,⟨⟨Z479,Z4012,Z479,Z479⟩,(R u90 Z1532 90),Z2420,Z3211⟩,⟨⟨Z758,Z4124,Z758,Z758⟩,(R u37 (R u1 Z1666 1) 37),Z2650,Z3382⟩,⟨Z1028,(R u101 Z1940 101),Z2799,Z3710⟩⟩,⟨⟨⟨Z293,Z3954,Z293,Z293⟩,(R u91 Z1372 91),(R u101 Z2322 101),(R u57 Z3010 57)⟩,⟨⟨Z593,(R Z4062 u60 60),Z593,Z593⟩,Z1556,(R Z2484 u108 108),(R Z3260 u123 123)⟩,⟨⟨Z790,Z4140,Z790,Z790⟩,(R (R Z1763 u66 66) u97 97),Z2685,Z3472⟩,⟨Z1101,Z2030,Z2836,Z3783⟩⟩,⟨⟨⟨Z334,Z3973,Z334,Z334⟩,(R u91 Z1430 91),Z2358,(R u57 Z3117 57)⟩,⟨⟨(R Z649 u69 69),Z4079,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1588,Z2564,Z3304⟩,⟨⟨(R u1 Z814 1),Z4156,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1865 u108 108),Z2748,Z3534⟩,⟨(R u7 Z1148 7),(R u57 Z2070 57),(R Z2883 u64 64),Z3831⟩⟩,⟨⟨⟨Z386,(R Z3992 u84 84),Z386,Z386⟩,Z1500,Z2379,(R Z3182 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4108,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1627,Z2594,Z3322⟩,⟨(R Z943 u27 27),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2773,Z3635⟩,⟨Z1189,(R Z2169 u108 108),(R u57 Z2915 57),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z3899 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1196,(R (R Z2219 u108 108) u123 123),(R u57 Z2922 57)⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R Z3997 u84 84),(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1509,Z2388,Z3188⟩,⟨⟨(R u7 Z722 7),Z4113,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1632 u64 64),Z2623,Z3335⟩,⟨Z975,(R u37 Z1910 37),Z2786,Z3661⟩⟩,⟨⟨⟨Z185,(R Z3940 u84 84),Z185,Z185⟩,(R u57 Z1253 57),Z2276,(R u57 Z2954 57)⟩,⟨⟨(R u91 (R u73 Z522 73) 91),Z4050,(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,(R u90 Z1537 90),(R u44 Z2436 44),(R Z3234 u64 64)⟩,⟨⟨Z770,Z4129,Z770,Z770⟩,Z1726,Z2659,Z3390⟩,⟨Z1051,(R u37 (R u7 Z1973 7) 37),Z2806,Z3752⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3959,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2335,(R Z3100 u123 123)⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,Z1569,(R u57 Z2490 57),Z3293⟩,⟨⟨Z797,Z4145,Z797,Z797⟩,(R (R Z1813 u67 67) u97 97),Z2700,Z3506⟩,⟨Z1111,Z2048,Z2847,Z3801⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3978,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1447,Z2366,(R u121 Z3137 121)⟩,⟨⟨Z678,Z4091,Z678,Z678⟩,Z1594,Z2570,Z3309⟩,⟨⟨Z868,Z4161,Z868,Z868⟩,(R Z1870 u108 108),Z2758,Z3610⟩,⟨(R u71 Z1165 71),(R u121 (R u73 Z2106 73) 121),Z2889,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1200,(R u44 Z2224 44),(R u57 Z2926 57)⟩,⟨⟨Z453,Z4005,Z453,Z453⟩,Z1516,Z2404,Z3204⟩,⟨⟨(R u71 Z740 71),Z4117,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1651,(R Z2641 u123 123),Z3351⟩,⟨Z992,(R u101 Z1932 101),Z2792,Z3670⟩⟩,⟨⟨⟨Z261,Z3946,Z261,Z261⟩,(R u90 Z1329 90),(R u101 Z2307 101),(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u91 Z529 91),Z4055,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u90 Z1543 90),(R Z2459 u64 64),Z3240⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1735,Z2674,Z3434⟩,⟨(R (R Z1075 u69 69) u81 81),(R u101 (R u71 Z1999 71) 101),Z2813,Z3762⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3965,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1411,Z2342,(R Z3104 u108 108)⟩,⟨⟨Z628,Z4072,Z628,Z628⟩,(R u91 Z1580 91),(R u121 Z2516 121),Z3297⟩,⟨⟨Z802,Z4149,Z802,Z802⟩,(R u44 Z1823 44),(R u101 Z2732 101),Z3515⟩,⟨Z1126,Z2054,Z2858,Z3823⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z3984 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1472,Z2370,(R u121 Z3144 121)⟩,⟨⟨Z700,Z4099,Z700,Z700⟩,Z1606,Z2580,Z3314⟩,⟨⟨Z880,(R Z4165 u60 60),Z880,Z880⟩,(R u37 (R Z1888 u5 5) 37),Z2765,Z3615⟩,⟨(R u71 Z1172 71),Z2142,Z2906,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1212,(R u44 Z2230 44),(R u121 Z2933 121)⟩,⟨⟨(R u73 Z473 73),Z4009,(R u73 Z473 73),(R u73 Z473 73)⟩,Z1528,Z2414,Z3208⟩,⟨⟨(R u71 Z749 71),Z4121,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1656,(R Z2646 u123 123),Z3373⟩,⟨Z996,(R u101 Z1937 101),Z2796,Z3691⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u90 (R Z1337 u89 89) 90),(R u101 Z2316 101),(R u121 Z2980 121)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,Z1550,Z2476,Z3257⟩,⟨⟨Z780,(R Z4137 u60 60),Z780,Z780⟩,Z1755,Z2679,Z3454⟩,⟨Z1098,Z2024,Z2832,Z3778⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3970,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 (R u90 Z1424 90) 91),Z2348,(R u57 Z3111 57)⟩,⟨⟨(R u73 Z637 73),(R Z4076 u60 60),(R u73 Z637 73),(R u73 Z637 73)⟩,(R u91 Z1584 91),Z2541,Z3301⟩,⟨⟨Z807,Z4153,Z807,Z807⟩,Z1847,(R u101 Z2740 101),Z3528⟩,⟨(R u7 Z1143 7),Z2059,Z2875,Z3828⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z3989 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1496 u89 89),Z2374,(R Z3179 u64 64)⟩,⟨⟨Z704,Z4105,Z704,Z704⟩,Z1612,Z2589,Z3318⟩,⟨Z921,(R u101 Z1895 101),Z2770,Z3619⟩,⟨Z1183,(R Z2166 u108 108),Z2910,Z3880⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z3933 u60 60),Z158,Z158⟩,Z1224,(R u44 Z2238 44),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u90 Z482 90),Z4013,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 Z1533 90),Z2430,Z3229⟩,⟨⟨Z759,Z4125,Z759,Z759⟩,(R u37 (R u1 Z1672 1) 37),Z2651,Z3384⟩,⟨Z1032,Z1957,Z2800,Z3713⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3955,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u91 Z1373 91),Z2325,(R u57 Z3011 57)⟩,⟨⟨(R Z595 u108 108),Z4063,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1557,Z2485,(R Z3262 u123 123)⟩,⟨⟨Z791,Z4141,Z791,Z791⟩,Z1765,Z2687,Z3477⟩,⟨Z1102,Z2031,Z2837,Z3784⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3974,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u90 Z1432 90),Z2359,(R u57 Z3118 57)⟩,⟨⟨Z652,Z4082,Z652,Z652⟩,Z1589,Z2565,Z3305⟩,⟨⟨(R u1 Z823 1),Z4157,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1866 u108 108),Z2753,Z3583⟩,⟨(R u7 Z1149 7),(R u121 Z2093 121),(R Z2884 u64 64),Z3832⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),(R Z3993 u84 84),(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1502,Z2380,Z3183⟩,⟨⟨(R u7 Z714 7),Z4109,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1628 u64 64),Z2615,Z3324⟩,⟨(R u91 Z961 91),Z1905,Z2780,Z3641⟩,⟨Z1191,Z2170,(R u57 Z2916 57),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,(R (R Z2220 u108 108) u123 123),(R u57 Z2923 57)⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R Z3998 u84 84),(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1510,Z2392,Z3193⟩,⟨⟨(R u7 Z725 7),Z4114,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1634,Z2624,Z3337⟩,⟨Z976,(R u37 Z1911 37),Z2788,Z3663⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3941,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R u90 Z1325 90),(R u37 Z2291 37),(R u121 Z2973 121)⟩,⟨⟨(R u73 Z523 73),Z4051,(R u73 Z523 73),(R u73 Z523 73)⟩,(R u90 Z1538 90),(R u44 Z2440 44),(R Z3235 u64 64)⟩,⟨⟨Z771,Z4130,Z771,Z771⟩,Z1729,Z2660,Z3397⟩,⟨Z1058,(R u37 (R u7 Z1974 7) 37),Z2807,Z3754⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3960 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u91 Z1392 91) u123 123),Z2336,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z602,Z4069,Z602,Z602⟩,(R Z1574 u27 27),(R u57 Z2493 57),Z3294⟩,⟨⟨Z799,Z4146,Z799,Z799⟩,(R (R Z1814 u67 67) u97 97),(R u37 Z2716 37),Z3509⟩,⟨Z1117,Z2049,Z2850,Z3818⟩⟩,⟨⟨⟨Z360,Z3979,Z360,Z360⟩,Z1469,Z2367,(R u121 Z3138 121)⟩,⟨⟨Z687,Z4093,Z687,Z687⟩,(R u91 Z1597 91),Z2574,Z3310⟩,⟨⟨Z871,(R Z4162 u60 60),Z871,Z871⟩,(R u37 Z1873 37),Z2760,Z3612⟩,⟨(R u71 Z1167 71),(R u121 (R u73 Z2109 73) 121),Z2897,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3918,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,(R u44 Z2225 44),(R u57 Z2927 57)⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,Z1520,Z2409,Z3205⟩,⟨⟨(R u71 Z742 71),Z4118,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1653,(R Z2642 u123 123),Z3353⟩,⟨Z993,(R u101 Z1933 101),Z2793,Z3677⟩⟩,⟨⟨⟨Z264,Z3948,Z264,Z264⟩,(R u90 Z1331 90),(R u101 Z2310 101),(R u121 Z2977 121)⟩,⟨⟨(R u91 (R u73 Z531 73) 91),Z4056,(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,(R u90 Z1544 90),Z2463,Z3246⟩,⟨⟨Z776,Z4134,Z776,Z776⟩,Z1749,Z2675,Z3439⟩,⟨Z1076,(R u101 (R u71 Z2000 71) 101),Z2815,Z3763⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3966,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),Z2343,Z3105⟩,⟨⟨(R u73 Z631 73),Z4073,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1581,(R u121 Z2519 121),Z3298⟩,⟨⟨Z803,(R Z4150 u60 60),Z803,Z803⟩,(R u44 Z1829 44),(R u101 Z2734 101),Z3519⟩,⟨Z1127,Z2055,Z2859,Z3825⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z3985 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1477,Z2371,(R u121 Z3149 121)⟩,⟨⟨Z701,Z4101,Z701,Z701⟩,Z1607,Z2583,Z3315⟩,⟨⟨(R u90 Z908 90),(R Z4166 u60 60),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u101 Z1889 101),Z2766,Z3616⟩,⟨(R u71 Z1174 71),Z2161,Z2907,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1217,(R u44 Z2232 44),(R u121 Z2939 121)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4010,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1529,Z2415,Z3209⟩,⟨⟨(R u71 Z751 71),Z4122,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1657,Z2647,Z3375⟩,⟨Z1023,(R u101 Z1938 101),Z2797,Z3696⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,(R u90 (R Z1338 u89 89) 90),(R u101 Z2317 101),(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u44 Z564 44),Z4060,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1553,(R Z2482 u108 108),(R Z3258 u123 123)⟩,⟨⟨Z783,Z4138,Z783,Z783⟩,(R (R Z1760 u66 66) u97 97),Z2681,Z3458⟩,⟨Z1099,Z2025,Z2833,Z3780⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3971,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1426 91),Z2349,(R u57 Z3112 57)⟩,⟨⟨(R u73 Z638 73),Z4077,(R u73 Z638 73),(R u73 Z638 73)⟩,(R u91 Z1585 91),Z2562,Z3302⟩,⟨⟨Z808,Z4154,Z808,Z808⟩,Z1854,(R u101 Z2742 101),Z3530⟩,⟨(R u7 Z1145 7),Z2060,(R Z2880 u64 64),Z3829⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z3990 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1498 u89 89),Z2375,(R Z3180 u64 64)⟩,⟨⟨Z705,Z4106,Z705,Z705⟩,Z1614,Z2591,Z3319⟩,⟨Z924,(R u101 Z1896 101),Z2771,Z3620⟩,⟨Z1184,(R Z2167 u108 108),Z2911,Z3881⟩⟩⟩,⟨⟨⟨⟨Z161,Z3935,Z161,Z161⟩,Z1228,(R u44 Z2241 44),Z2946⟩,⟨⟨(R u90 Z485 90),(R Z4014 u60 60),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1534,Z2432,Z3231⟩,⟨⟨Z761,(R Z4126 u60 60),Z761,Z761⟩,(R u37 (R u1 Z1678 1) 37),Z2653,Z3385⟩,⟨Z1038,Z1958,Z2802,Z3726⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3956,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u91 Z1384 91),Z2329,(R u57 Z3013 57)⟩,⟨⟨(R Z596 u108 108),Z4064,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1562,(R Z2486 u108 108),(R Z3263 u123 123)⟩,⟨⟨Z794,Z4142,Z794,Z794⟩,Z1773,Z2690,Z3500⟩,⟨Z1103,Z2033,Z2839,Z3787⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3975,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u90 Z1433 90),Z2361,(R u57 Z3124 57)⟩,⟨⟨Z657,Z4085,Z657,Z657⟩,(R u91 Z1590 91),Z2566,Z3306⟩,⟨⟨Z833,Z4158,Z833,Z833⟩,Z1867,Z2754,Z3587⟩,⟨(R u71 Z1158 71),(R u121 Z2096 121),(R Z2885 u64 64),Z3854⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),(R Z3994 u84 84),(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1503,Z2382,(R Z3184 u64 64)⟩,⟨⟨(R u7 Z716 7),Z4110,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1629 u64 64),Z2616,Z3327⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u37 Z1906 37),Z2781,Z3642⟩,⟨Z1193,(R u44 Z2175 44),(R u57 Z2918 57),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
