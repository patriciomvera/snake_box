import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2445857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107823216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1080961229026295952) (lf 1826911) (lf 9445881518900173848766)) (node (lf 14026940553) (lf 17248542897) (lf 7449927779) (lf 3522871)) (node (lf 972861642219094152) (lf 1695943) (lf 132507192058031) (lf 3375485)) (node (lf 1026913085091496068) (lf 66526426882133) (lf 2023543) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 134152365310100) (lf 140202699612319) (lf 17249067233)) (node (lf 5704458261) (lf 5704818693) (lf 925799) (lf 3490125)) (node (lf 2214846487) (lf 1080978823360118928) (lf 132507057660081) (lf 11275395112)) (node (lf 8486285992611741450374) (lf 66526963769369) (lf 17114783959) (lf 126456051843126))) (node (node (node (lf 22541666164741) (lf 139653278580836) (lf 22541666164741) (lf 22541666164741)) (lf 1107989974220062870) (lf 141302345474265) (lf 3522821)) (node (lf 84023517438318590189256710) (lf 663621) (lf 7181459499) (lf 3293535)) (node (lf 2214846489) (lf 102762974726248130400632852) (lf 811091) (lf 15436144742)) (node (lf 96768366002312) (lf 1117015867454554264) (lf 8389615723) (lf 1015866))) (node (node (lf 647199) (lf 69823216705591) (lf 15772459235) (lf 3408153)) (node (lf 48930482233353) (lf 6241755205) (lf 132507057873125) (lf 3309935)) (node (lf 11208532131) (lf 103367511432038939215151174) (lf 1859763) (lf 117657945423896)) (node (lf 12819226795) (lf 68725718605909) (lf 115457138711704186634747998) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 1695868) (lf 1597573) (lf 1597573)) (lf 3959840803) (lf 69825364451415) (lf 70927023841393)) (node (lf 1204243) (lf 140750240481440) (lf 131407143297191) (lf 3326265)) (node (lf 3959676955) (lf 6510223437) (lf 140203773452463) (lf 3473789)) (node (lf 56628540153895) (lf 53332287348761) (lf 8121147447) (lf 136350717116456))) (node (node (node (lf 11074183301) (lf 14362312790) (lf 11074183301) (lf 11074183301)) (lf 93696104730989123407855654) (lf 9371950412022486253726) (lf 17248952545)) (node (lf 117108257235091) (lf 55531042021381) (lf 843817) (lf 3424597)) (node (lf 6375596059) (lf 5704933395) (lf 9445818464107209818288) (lf 1105987)) (node (lf 3288670247) (lf 119311441764505) (lf 16577650871) (lf 139650191573046))) (node (node (node (lf 84122371432581) (lf 139653412798566) (lf 84122371432581) (lf 84122371432581)) (lf 66524279021593) (lf 123709622460577) (lf 3244303)) (node (lf 118207768879251) (lf 647245) (lf 16846266603) (lf 3408225)) (node (lf 53328528744465) (lf 119311307530437) (lf 2056437) (lf 16644104312)) (node (lf 3959775267) (lf 104576584825608357357961242) (lf 8523833403) (lf 14228676692))) (node (node (lf 1302673) (lf 69823216672799) (lf 15772442787) (lf 3522845)) (node (lf 84628054252200188107210760) (lf 15906513101) (lf 130307833233612) (lf 3482023)) (node (lf 15235080355) (lf 122610110881991) (lf 8389599349) (lf 131951596797976)) (node (lf 1450033) (lf 68725987057741) (lf 115457138711701987074490430) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (lf 12282388643) (lf 105785658223678075989245982) (lf 70926889590897)) (node (lf 10134659219) (lf 1614019) (lf 1108012517094375590) (lf 3522875)) (node (lf 14631026843) (lf 62127843418129) (lf 1974385) (lf 3383707)) (node (lf 127004935774371) (lf 6510288981) (lf 7986798679) (lf 12214362166))) (node (node (node (lf 188423) (lf 131956428636256) (lf 188423) (lf 188423)) (lf 93696104730988573316399126) (lf 106390194929469984315408416) (lf 3260675)) (node (lf 14295441557) (lf 954875284410613892) (lf 991333) (lf 3408215)) (node (lf 14966595743) (lf 14698586323) (lf 1007733) (lf 14228185172)) (node (lf 3825606697) (lf 136904298930389) (lf 1153058410315284696) (lf 1695802))) (node (node (node (lf 684626317392527492) (lf 16644014200) (lf 684626317392527492) (lf 684626317392527492)) (lf 11585104751532957909034) (lf 9445746397715736690848) (lf 3490065)) (node (lf 100615985488019) (lf 1695949) (lf 16846250155) (lf 3309923)) (node (lf 10805780625) (lf 121510599237781) (lf 2056439) (lf 92369177608216)) (node (lf 1351139265060618276) (lf 14832853147) (lf 139654822969562) (lf 15033983072))) (node (node (lf 1433759) (lf 17114325167) (lf 130307497435301) (lf 3375405)) (node (lf 88520954929289) (lf 15906611405) (lf 69826572574823) (lf 3375481)) (node (lf 6778298373) (lf 8191327264458147414166) (lf 8389566549) (lf 100066832859176)) (node (lf 11216124826914795094032) (lf 8389369933) (lf 140204578693311) (lf 14362992726)))) (node (node (node (node (lf 4630683653) (lf 136353669906516) (lf 4630683653) (lf 4630683653)) (lf 1351829) (lf 140202833862871) (lf 141304358969569)) (node (lf 1677893651) (lf 1613893) (lf 8121016421) (lf 3195211)) (node (lf 1279072873855795220) (lf 132506252353741) (lf 132507192107185) (lf 3539327)) (node (lf 127005338427555) (lf 5973385241) (lf 16712130791) (lf 116560447045686))) (node (node (node (lf 1237127) (lf 126459138850916) (lf 1237127) (lf 1237127)) (lf 855784546461073558) (lf 123710025179345) (lf 3416479)) (node (lf 30238247673875) (lf 963883583311200390) (lf 8121098281) (lf 3490139)) (node (lf 14966579351) (lf 14698569875) (lf 974931) (lf 15033491552)) (node (lf 97318121824393) (lf 1117015867454570708) (lf 140754200477912) (lf 15301640250))) (node (node (lf 106501) (lf 94905178124557991190806554) (lf 7181492323) (lf 3227927)) (node (lf 7895918115861830975622) (lf 1794243) (lf 68727060930661) (lf 3211631)) (node (lf 1008894837821472912) (lf 9003002018649834406036) (lf 2056419) (lf 13087473688)) (node (lf 7449600047) (lf 16846119067) (lf 14020102025499227553884) (lf 15436636262))) (node (node (lf 5436088337) (lf 1144019320927797406) (lf 1099004218327990436) (lf 3359031)) (node (lf 119307280490633) (lf 647239) (lf 110620845065368920025317422) (lf 3506553)) (node (lf 11342749829) (lf 9076798001593970114710) (lf 2040053) (lf 11274936360)) (node (lf 11879653521) (lf 123160135155924) (lf 9445881521099734106334) (lf 15302516836))))) (node (node (node (node (node (lf 1106053) (lf 16643981391) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 69825498701915) (lf 9408965512754617893054)) (node (lf 11879587985) (lf 1450145) (lf 7449927719) (lf 3178809)) (node (lf 972865490711134344) (lf 1827023) (lf 140203907735727) (lf 3391869)) (node (lf 1368103) (lf 48934106603545) (lf 8523817079) (lf 125355600674856))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 1499191) (lf 140202699579551) (lf 141303956250849)) (node (lf 46730922074117) (lf 55531042086981) (lf 7584145449) (lf 3277139)) (node (lf 4228128799) (lf 1728595) (lf 1153054011731837136) (lf 12214919222)) (node (lf 8486322024707295297670) (lf 8120901657) (lf 17114783927) (lf 131953610063926))) (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 31339772715033) (lf 123709890961569) (lf 3547567)) (node (lf 84023517546408279781031942) (lf 5436383241) (lf 109412288176133265261609002) (lf 3318163)) (node (lf 2214797329) (lf 102762974708232082422267924) (lf 679987) (lf 16107044871)) (node (lf 96768365985928) (lf 1794139) (lf 8389615707) (lf 17046683706))) (node (node (lf 647215) (lf 69823216705583) (lf 15369789603) (lf 3490073)) (node (lf 84628054144109948558278664) (lf 100344827939109294114897932) (lf 132507057823949) (lf 3342703)) (node (lf 12013838499) (lf 103367511432038939215151126) (lf 1728691) (lf 123155503644696)) (node (lf 12819226791) (lf 8389369947) (lf 115457138711704186634747966) (lf 1015875)))) (node (node (node (node (lf 1204359) (lf 17046683727) (lf 1204359) (lf 1204359)) (lf 1499315) (lf 69825364418591) (lf 70927023841377)) (node (lf 5570207763) (lf 565315) (lf 1108016365720846534) (lf 3359035)) (node (lf 3959644179) (lf 5436448785) (lf 8855513644349823500462) (lf 3506557)) (node (lf 88859811084653856798556166) (lf 8120901719) (lf 8523800679) (lf 11275305000))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (lf 93696104730989123407855638) (lf 1843297) (lf 3195139)) (node (lf 14295408787) (lf 125908377247941) (lf 8121098341) (lf 3490133)) (node (lf 6375596055) (lf 6107619411) (lf 1153054011731607728) (lf 1597575)) (node (lf 3825541159) (lf 136904298930391) (lf 2039929) (lf 548922))) (node (node (node (lf 92918464454789) (lf 136355548954736) (lf 92918464454789) (lf 92918464454789)) (lf 1405154423445192728) (lf 9445746397716005191888) (lf 3260687)) (node (lf 100615985504407) (lf 745551) (lf 15906726059) (lf 3440993)) (node (lf 10625756950164884619280) (lf 119311307530389) (lf 2007267) (lf 1106044)) (node (lf 7181131819) (lf 14967087323) (lf 8255135803) (lf 14362001475))) (node (node (lf 1433745) (lf 12819292335) (lf 1876069) (lf 3178785)) (node (lf 84628054252200188107194376) (lf 14832738501) (lf 131957302001868) (lf 3359091)) (node (lf 8338730055520019054755) (lf 119311441649815) (lf 8121131109) (lf 136349643374616)) (node (lf 3288719401) (lf 8389402717) (lf 115457101795695841518534718) (lf 14227767375)))) (node (node (node (node (lf 1597603) (lf 125358553464916) (lf 1597603) (lf 1597603)) (lf 12282388627) (lf 123710025195735) (lf 70926889590881)) (node (lf 12013723795) (lf 1630403) (lf 1108016365720617126) (lf 3350935)) (node (lf 2214813717) (lf 7584096337) (lf 111225898279995991998988336) (lf 3408255)) (node (lf 100617059377319) (lf 66526963769429) (lf 7986798647) (lf 13087719478))) (node (node (node (lf 319495) (lf 136354475212896) (lf 319495) (lf 319495)) (lf 105015642841239) (lf 123710025212121) (lf 3293443)) (node (lf 14295408773) (lf 1026932878448541828) (lf 8120999977) (lf 3424599)) (node (lf 12819095707) (lf 14295916691) (lf 958547) (lf 14362001415)) (node (lf 3825541129) (lf 123709622493337) (lf 140754200477940) (lf 14227767354))) (node (node (node (lf 756683911430455428) (lf 139654620758136) (lf 756683911430455428) (lf 756683911430455428)) (lf 11585104751532957909018) (lf 9445746396616225063072) (lf 3358995)) (node (lf 118209782145171) (lf 1794253) (lf 9224444023324234498218) (lf 3342691)) (node (lf 123705863905425) (lf 119311307415701) (lf 2023651) (lf 100065759117336)) (node (lf 1351139265060569100) (lf 14967070931) (lf 114852675792889672658419804) (lf 15301640259))) (node (node (lf 1695919) (lf 17114325151) (lf 1099008066820260036) (lf 3522861)) (node (lf 119307817394327) (lf 14832738445) (lf 69826572574767) (lf 3408249)) (node (lf 11342749859) (lf 9076798002144061571222) (lf 7852564565) (lf 11274764328)) (node (lf 11879702697) (lf 123709890978005) (lf 140204310388927) (lf 15033172047)))) (node (node (node (node (lf 4630814725) (lf 14228095060) (lf 4630814725) (lf 4630814725)) (lf 2007205) (lf 123710025162911) (lf 17249067257)) (node (lf 46730922074131) (lf 5704884293) (lf 843877) (lf 3244363)) (node (lf 1279072873453092876) (lf 123709085556881) (lf 141303419363505) (lf 10200743943)) (node (lf 127005875298467) (lf 66526426865689) (lf 16712130775) (lf 117659958689846))) (node (node (node (lf 1368199) (lf 131956697071716) (lf 1368199) (lf 1368199)) (lf 1107989974220161190) (lf 123710025179297) (lf 3449251)) (node (lf 30238650343447) (lf 1035941177349128326) (lf 925737) (lf 3211615)) (node (lf 14966841503) (lf 1744981) (lf 974899) (lf 15301640199)) (node (lf 792726454291169416) (lf 1008925627905638552) (lf 140754200461528) (lf 15435874362))) (node (node (lf 630797) (lf 1564735) (lf 6913024035) (lf 3277079)) (node (lf 7896026205551489900678) (lf 1925315) (lf 8389533805) (lf 3244399)) (node (lf 1335331) (lf 9002984002601856041108) (lf 2056403) (lf 10201194520)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 14020088513050675347548) (lf 16107044931))) (node (node (lf 82209907429036952849055752) (lf 1564849) (lf 9003074083391570215076) (lf 3408183)) (node (lf 119307817394313) (lf 778319) (lf 132507192090855) (lf 3539321)) (node (lf 15369314469) (lf 1777753) (lf 16443547861) (lf 13892911144)) (node (lf 16174686377) (lf 123160135155916) (lf 9445881521099734106302) (lf 15435874383))))) (node (node (node (node (node (lf 1204357) (lf 16644694136) (lf 1204357) (lf 1204357)) (lf 3959873587) (lf 69825498701911) (lf 2105473)) (node (lf 14027202705) (lf 2105521) (lf 6912794663) (lf 3277113)) (node (lf 972865490711117960) (lf 1958095) (lf 140203773485287) (lf 3416479)) (node (lf 30239321546787) (lf 6510288983) (lf 8121147495) (lf 126455112319016))) (node (node (node (lf 10000375941) (lf 131955757547606) (lf 10000375941) (lf 10000375941)) (lf 34638441930775) (lf 8265145767599913156766) (lf 17249018097)) (node (lf 5704425477) (lf 46734412128261) (lf 991335) (lf 3375445)) (node (lf 6375612447) (lf 5839167571) (lf 1153054011731837104) (lf 475143)) (node (lf 1384489) (lf 123709622509781) (lf 16577781975) (lf 136351656640566))) (node (node (node (lf 1677860873) (lf 136354877866086) (lf 1677860873) (lf 1677860873)) (lf 66524279136297) (lf 141302345474257) (lf 3162383)) (node (lf 87421443301523) (lf 663561) (lf 16040960235) (lf 3342687)) (node (lf 6509830169) (lf 102762974726246480931749908) (lf 111830139851395718072385586) (lf 16107233392)) (node (lf 1400875) (lf 6376104027) (lf 8389615675) (lf 1597519))) (node (node (lf 9961593105864873607174) (lf 69823216705567) (lf 15772475619) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 14027432133) (lf 131957302051044) (lf 3408241)) (node (lf 11476983971) (lf 103367511405016791359471638) (lf 9224480056518695862450) (lf 125354526933016)) (node (lf 16040452263) (lf 68725987057749) (lf 115457138711704186634616894) (lf 1597564)))) (node (node (node (node (lf 1335431) (lf 17047347326) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 105784551419033653416149022) (lf 70927023808609)) (node (lf 1812127763) (lf 680003) (lf 1108016365720846502) (lf 3391803)) (node (lf 6107389979) (lf 62128917192781) (lf 9372026984762365821102) (lf 3539325)) (node (lf 96218610196643) (lf 5973401625) (lf 8523800663) (lf 139649252048936))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 93696104703966975552176150) (lf 106390194929471084095537232) (lf 3227907)) (node (lf 10268876933) (lf 125907840311429) (lf 925797) (lf 3539285)) (node (lf 10805829783) (lf 102157552558725185994768402) (lf 1153054011597390000) (lf 1105999)) (node (lf 2751782921) (lf 123709622509721) (lf 113643749955258445950812216) (lf 1597498))) (node (node (node (lf 92919001325701) (lf 16107143280) (lf 92919001325701) (lf 92919001325701)) (lf 1405189058262908952) (lf 9445746397716005191840) (lf 3293455)) (node (lf 118208171548823) (lf 876623) (lf 16846282987) (lf 3490145)) (node (lf 10805829785) (lf 121510330785941) (lf 2007251) (lf 17046683655)) (node (lf 11678343330) (lf 14832853203) (lf 17114816747) (lf 14362894422))) (node (node (lf 1302663) (lf 12819292319) (lf 6778806341) (lf 3359011)) (node (lf 88520954929301) (lf 15906480325) (lf 1957999) (lf 3539315)) (node (lf 1351717) (lf 122609976533143) (lf 8121131093) (lf 10201563160)) (node (lf 3288670225) (lf 6241820749) (lf 141304358985967) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 126458065109076) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466533) (lf 140202833862875) (lf 70926889525345)) (node (lf 7748434236364146507923) (lf 1728707) (lf 9076870067985174806694) (lf 3547567)) (node (lf 2214813709) (lf 6510223377) (lf 141303419363565) (lf 3441023)) (node (lf 127005338443943) (lf 53332287332377) (lf 7986667575) (lf 12214460470))) (node (node (node (lf 581639) (lf 15033401440) (lf 581639) (lf 581639)) (lf 105015642742935) (lf 123710025212113) (lf 3326211)) (node (lf 954846693886673028) (lf 1630279) (lf 827433) (lf 3490135)) (node (lf 14966579355) (lf 14698602707) (lf 958515) (lf 14362402902)) (node (lf 97318121824421) (lf 136903762026649) (lf 1153058410315284696) (lf 14362001466))) (node (node (node (lf 756688309476966532) (lf 17046683772) (lf 756688309476966532) (lf 756688309476966532)) (lf 11585104751532957843482) (lf 6913040483) (lf 3162391)) (node (lf 118209782210711) (lf 1925325) (lf 1941613) (lf 3424613)) (node (lf 15100813465) (lf 121510330671253) (lf 2023635) (lf 10201022488)) (node (lf 7449468971) (lf 16846151899) (lf 14020102025499227619436) (lf 15302418532))) (node (node (lf 927837191354318982) (lf 140200551833775) (lf 1099008066820260004) (lf 3178801)) (node (lf 119307280507017) (lf 15906480269) (lf 69826438324327) (lf 3424633)) (node (lf 125905424130211) (lf 9076770979996205891734) (lf 16712114405) (lf 11274838056)) (node (lf 132503030849705) (lf 123709890928845) (lf 140204310257855) (lf 15034081376)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139652204838996) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2007189) (lf 140202833862815) (lf 141304358904033)) (node (lf 5704425491) (lf 5167947781) (lf 6913040425) (lf 3342667)) (node (lf 1279072873855746060) (lf 132506252353681) (lf 132507191877809) (lf 10201653272)) (node (lf 127005875364007) (lf 8120967257) (lf 16712130743) (lf 123157516910646))) (node (node (node (lf 1630343) (lf 136354743648356) (lf 1630343) (lf 1630343)) (lf 1107989974220161174) (lf 123710025113761) (lf 3490053)) (node (lf 47832447000599) (lf 5436399685) (lf 991273) (lf 3244383)) (node (lf 8191210140627843104918) (lf 102762974726248130400632900) (lf 1007699) (lf 15301927012)) (node (lf 96768366002340) (lf 1117012018962530456) (lf 2056315) (lf 16107044922))) (node (node (lf 13691363460) (lf 34638576148527) (lf 106993846205060452603936802) (lf 3326231)) (node (lf 7896026205551422750854) (lf 1925339) (lf 8389501029) (lf 3260783)) (node (lf 6644129827) (lf 9003002017000365523092) (lf 2056371) (lf 13892780056)) (node (lf 16040468655) (lf 1810525) (lf 14020102025498824900700) (lf 16107724912))) (node (node (lf 10805715081) (lf 1564833) (lf 1099008066820014244) (lf 3424567)) (node (lf 720660063086346376) (lf 909391) (lf 140203907735787) (lf 3187075)) (node (lf 125905424130181) (lf 53332287348821) (lf 2007269) (lf 116559507521576)) (node (lf 132503030800529) (lf 121510666338508) (lf 9445881521099733975230) (lf 15436734566))))) (node (node (node (node (node (lf 1335429) (lf 1015887) (lf 1335429) (lf 1335429)) (lf 3691405331) (lf 69825498701855) (lf 70927023841401)) (node (lf 7674638256168252833928) (lf 2105505) (lf 61029808136231) (lf 3309881)) (node (lf 1269787) (lf 1712209) (lf 140203773485231) (lf 3441021)) (node (lf 30239724216359) (lf 66526963769431) (lf 8121147479) (lf 131952670539816))) (node (node (node (lf 13221601413) (lf 136353804124246) (lf 13221601413) (lf 13221601413)) (lf 93694038668630720082395158) (lf 9371954918371161129118) (lf 17249018081)) (node (lf 10268876947) (lf 55530505150469) (lf 8121016361) (lf 3391829)) (node (lf 2080595991) (lf 6107603027) (lf 1085498367919390896) (lf 1105978)) (node (lf 2751782949) (lf 136903762043093) (lf 16577781943) (lf 12214829110))) (node (node (node (lf 2751668233) (lf 15436054630) (lf 2751668233) (lf 2751668233)) (lf 66524279136281) (lf 123709890896033) (lf 3211535)) (node (lf 100615582834835) (lf 12101460473105837752328) (lf 15906726115) (lf 3375457)) (node (lf 6509830161) (lf 102762974726248130400518164) (lf 2023669) (lf 16643981319)) (node (lf 3959808043) (lf 6376087579) (lf 8523833435) (lf 1695939))) (node (node (lf 1187975) (lf 69823216672815) (lf 15504007331) (lf 3391773)) (node (lf 84628054252196339615170568) (lf 14832771277) (lf 131957302051020) (lf 3457393)) (node (lf 12013854883) (lf 103367511432038939215052822) (lf 2007157) (lf 126454038577176)) (node (lf 16040583343) (lf 6510321749) (lf 115457138711704186097745982) (lf 17046683715)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (lf 1466515) (lf 105785658228184424664121374) (lf 70927023743073)) (node (lf 82814444134824463330082835) (lf 811075) (lf 1071983720075411622) (lf 3440955)) (node (lf 120407194820755) (lf 53331750395921) (lf 9372022478413690945710) (lf 3359103)) (node (lf 100616656707747) (lf 66526426882073) (lf 8523800631) (lf 12214288438))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 93696104730989123407757334) (lf 106390194929471084095537184) (lf 3252619)) (node (lf 117108257235077) (lf 125908377182341) (lf 7584129065) (lf 3359063)) (node (lf 12819112095) (lf 14430150867) (lf 974965) (lf 1695879)) (node (lf 3825541157) (lf 136903762043033) (lf 141303956299993) (lf 647226))) (node (node (node (lf 92919001391241) (lf 139654083887216) (lf 92919001391241) (lf 92919001391241)) (lf 34638576050203) (lf 9445746397716005126304) (lf 3326223)) (node (lf 118209782161559) (lf 12175328519692063703106) (lf 16040943787) (lf 3514795)) (node (lf 15100813471) (lf 117112149942421) (lf 2007219) (lf 17046757502)) (node (lf 15704899755) (lf 16846135515) (lf 17114816731) (lf 15033172035))) (node (node (lf 1433735) (lf 17114325175) (lf 107598678076771388835266596) (lf 3309863)) (node (lf 84122774184073) (lf 13758931085) (lf 69826572574827) (lf 3252619)) (node (lf 6778331173) (lf 9076798002144061571270) (lf 8389566565) (lf 139648178307096)) (node (lf 7583703057) (lf 8389369941) (lf 140204578824415) (lf 14362001487)))) (node (node (node (node (lf 1089541) (lf 131955623329876) (lf 1089541) (lf 1089541)) (lf 12013838485) (lf 123710025195679) (lf 141304358969585)) (node (lf 1220629) (lf 1859779) (lf 7584145509) (lf 3375433)) (node (lf 6241394709) (lf 62128917192721) (lf 132507192107217) (lf 3506559)) (node (lf 127005875314855) (lf 8120901717) (lf 17114800375) (lf 13893025846))) (node (node (node (lf 1122439) (lf 139653010145376) (lf 1122439) (lf 1122439)) (lf 135802505322647) (lf 123710025212065) (lf 3350935)) (node (lf 1237015) (lf 6912925767) (lf 991345) (lf 3359067)) (node (lf 12819095703) (lf 14430134419) (lf 1007735) (lf 15033171975)) (node (lf 92919941079177) (lf 136904298930329) (lf 136905708437720) (lf 15033172026))) (node (node (lf 139277) (lf 11585104749883086422042) (lf 6778806307) (lf 3211543)) (node (lf 6715326495144419672198) (lf 1925327) (lf 8389501035) (lf 3457387)) (node (lf 15100813457) (lf 9003002018649834406084) (lf 2023603) (lf 10201096216)) (node (lf 4228243495) (lf 14698569883) (lf 14020102025499227619420) (lf 15435874371))) (node (node (lf 1187857) (lf 140200551833759) (lf 1062975421309026468) (lf 3309873)) (node (lf 88520954912905) (lf 663631) (lf 69826438291503) (lf 3449251)) (node (lf 15369281699) (lf 9076798002144061472918) (lf 16712114389) (lf 13087604776)) (node (lf 16174686383) (lf 1008927827197329612) (lf 140203773386943) (lf 15301640271)))) (node (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 16443023509) (lf 140202699612375) (lf 17249067249)) (node (lf 1677893637) (lf 6778691653) (lf 8121098343) (lf 3457357)) (node (lf 1302559) (lf 1008921229322190992) (lf 141303419347121) (lf 11274616839)) (node (lf 6715398561535624495238) (lf 6510288921) (lf 17114783975) (lf 125356540198966))) (node (node (node (lf 1122313) (lf 15301836900) (lf 1122313) (lf 1122313)) (lf 1107986125593821334) (lf 123709890961617) (lf 3514795)) (node (lf 84022336846697872777953286) (lf 581701) (lf 7449960491) (lf 3277151)) (node (lf 1318945) (lf 102762089264516544363790356) (lf 1007667) (lf 15435874311)) (node (lf 92919873962120) (lf 1117015867454570648) (lf 8523849851) (lf 16643981370))) (node (node (lf 647185) (lf 34638576148511) (lf 15504023779) (lf 3375385)) (node (lf 1253401) (lf 1053962173398220994) (lf 8389501005) (lf 3285391)) (node (lf 87650737709102135901454371) (lf 1761367) (lf 1859795) (lf 116558433779736)) (node (lf 11745452199) (lf 53332555817045) (lf 2089087) (lf 16643981379))) (node (node (lf 11879456905) (lf 2105535) (lf 1892455) (lf 3506487)) (node (lf 972865490711134356) (lf 1712335) (lf 140203907735783) (lf 3219847)) (node (lf 15369281669) (lf 5973401685) (lf 2007253) (lf 117659019165736)) (node (lf 16174686353) (lf 123160135106764) (lf 9445881521099197104318) (lf 16107044943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e25584991085 0x215c41c849f1075 0x203c1c3881090af 0xd8c2a1822a90b3) (w 0xcfc299834690b7 0x217614f833c867f 0x70242fc7b90f66 0x173c16f4861832e)) (q (w 0x1c1437948638b9a 0x14aa433c70310cb 0x1752434c31d03fa 0x5840d1486b8b8a) (w 0xff2436c1c10386 0x1a6a437c4e905ba 0x4167862d0dde 0x21c638286a68d37))) (q (q (w 0x21ce1bc80b70455 0x18b6000862f0c59 0x19431586ff0c8d 0x42c084862f8002) (w 0x21d608e811900b2 0x21de002800f0301 0x7f40e180810a59 0x21ee388867890f3)) (q (w 0x16d243ec31d089d 0x1c0a43fc3b50aee 0x15e42d948818e0a 0x18fe31f86aa9107) (w 0x7ec03a804f10d9 0x13542ed486d84e6 0x53c0ab8074910b 0x22261f5842e910f)))) (q (q (q (w 0x18de03286370c9d 0xa22327c3dd0ba5 0x1512445c1fb029a 0x9bc436488d8dd6) (w 0x223e1f785d690db 0x2246054833306b1 0x1bac449c7110e01 0x1982375c5450bae)) (q (w 0xcbc1b748958e0a 0x226630985ac912f 0x1c5444dc6f70d65 0x19f637b867c913b) (w 0x1014217489f8e2a 0x228e22f848c9143 0x8f2452c6f70de9 0x1c4438748a78416))) (q (q (w 0x1a0632186808e1f 0xdd2372c8810dc9 0x1c1436448a9865e 0x22b621788ab8e06) (w 0x1b32457c3b50b6d 0x16642d946cd8d9e 0x22ce2cb85b29163 0x22d62af834908f1)) (q (w 0x36245bc5570441 0x22e611d823f026e 0x191c45dc6ff0d31 0x197a45ec065059e) (w 0x179233cc6790e22 0xe9c2da48bf84c2 0x1c3c36348c18b36 0x1952462c5e11187))))) (q (q (q (q (w 0x16642d846558dfa 0x23262ce85b4918f 0x206a465c1fb0a55 0x7ec0e048cd8afe) (w 0x23460aa8780919f 0x52469c1fb0a49 0x1b523d6c7ad0e4e 0xccc04a46d58dee)) (q (w 0x1cc43f6807491ab 0x23661c085ac91af 0x23523e4c7c90029 0xe4c1a348db8156) (w 0xc941a1434787ce 0x18ee31d86ca91bb 0x1d2365c33106b1 0x190c33448df83e6))) (q (q (w 0x7cc0c981c08cd3 0x238e135823891c3 0x1c2a472c12f00e9 0x84411c48e78d9e) (w 0x155c12048e9831e 0x64c471826b11d7 0x23b6364843091c7 0x23be13785a30bf5)) (q (w 0x23c60c78211047d 0x1752479c5c50bad 0x23de2df88f589ba 0x1d247cc5750b6d) (w 0x9dc11e48fb8a06 0x1c1433348fd8b46 0x23fe22f84728ccf 0x16e62dc85470b75)))) (q (q (q (w 0x16da480c1f50381 0x64c03a49038b3a 0x18541f28430920b 0x7040b081c2920f) (w 0x1d2485c1fb1213 0x1c02486c27104e6 0x24462f2890f8e1e 0x179231cc63911d9)) (q (w 0xe4c2d648ed880a 0x168c11e49138ada 0x245e0bd8220922b 0x11d248cc699059d) (w 0x16a411e491b88c6 0x247e0fd81c2923b 0x24862c782610455 0x1c1c354c6f70d51))) (q (q (w 0x7940ee81c09247 0x140c0fa852a924b 0x14ec29f85e4924f 0x24ae2e482509253) (w 0x179e2f485370bcd 0x18aa2f4c5bf0ba9 0x77403a492d8dfe 0x7dc03a492f8106)) (q (w 0x15642fd493183fe 0x24d60cb84909267 0x1c0249bc1f500e9 0x224c345493990f6) (w 0x24ee06580749127 0x24f627d84650915 0x23ee0a7815711f5 0x15ec0be82af08f1)))))) (q (q (q (q (q (w 0x25060be81be927f 0xa224a1c8670ba9 0x1aba4a2c15103f2 0x18942d946af8e22) (w 0x23da4a4c575128f 0x243c2eb48f78ade 0x24442ea494b8bca 0x171430482610b1e)) (q (w 0x164c0c482289223 0xbb401182b0929b 0x5f40df847508f2 0x1b3c331494f927e) (w 0x254e0c7823a92a3 0x14b2078c0f10375 0x1614424495583f6 0x51402380ea92af))) (q (q (w 0x256e1d785b492b3 0xcfa4aec0cf0479 0xa7c46e495f853e 0x257e1c8895e91bb) (w 0x33c1ba496187ce 0x225644a86a692c7 0x8fa4b2c5890f51 0xc4c218496781a6)) (q (w 0x2566050895892d3 0x1924b5c1970475 0x190c33246478c8e 0x198e47386628c87) (w 0x10c2332c39f12d1 0x1654115496d828a 0x63c45c496f817a 0x15442a4894692e3)))) (q (q (q (w 0x25d61d585b492e7 0x248c1a049778c4e 0x25ee2b885db12f3 0xd024bec53d0681) (w 0x1a6a4bfc57107ca 0x8ea22cc45908b6 0x158c1ad49818aa2 0x175a4c1c57f0442)) (q (w 0x8824c2c97f1246 0x8e411e81b70a8e 0x1c0c43285ac930f 0x8f40f188e490cb) (w 0x1a7416748e5847e 0x26261f585d68d3b 0x133c294498b8b8a 0x7c07b8050899f))) (q (q (w 0x18e438140f780fa 0x1aca31cc5d90626 0xd8c217863b8c76 0x122a359c0bd028a) (w 0x39a381c59f09fe 0x182c2f2498d817a 0x152c49a498f8b7e 0x118428749358a8e)) (q (w 0x1c9c03a499188be 0x26560fd82889327 0x17e24cbc45f0e05 0xa4c15d886309fe) (w 0x10fc1b9836f0072 0x218e2d082ff0632 0x160c4ccc8650bad 0xfe24cdc5bf0c0e))))) (q (q (q (q (w 0x122a1fcc3ff05a6 0x136c41d43ff88be 0xc941b2499d89ba 0x11f42a58476933f) (w 0x175c29e833c88ef 0x1bdc38287070d4e 0x177223ec6f50de6 0x14aa353c6ab11ce)) (q (w 0x17fa355c30505fe 0x21a2ffc6010aa2 0x21942ee4601809e 0x9d413b80748deb) (w 0x1bde0fc88de84ef 0x237e25e84a50f09 0x10d420e89310a51 0x9ac03a48e78c42))) (q (q (w 0x160c4ab49a184da 0x96c27685e292af 0x269606380fc9347 0x8f411d80cb1209) (w 0x269e0118478920b 0x17fa4d4c3250681 0x55c443890d0a06 0x16fc2f249ab886e)) (q (w 0x1f0c20287b4935b 0xe0440f49af8f6e 0xe6c3b149b18726 0x160c4b249b38726) (w 0x13fc499870292cb 0x192e36f864a9267 0xdda4dac5bf0bad 0x175a1b8c3710aaa)))) (q (q (q (w 0xbfc228437790ce 0x14142fd48678606 0x191437e866a936f 0x10b415e83608cd7) (w 0x19ae3358064857b 0x26e630f84ff0a49 0x14a24ddc1670ac9 0x14a24dec1ff063a)) (q (w 0x17ea4dfc2e705e2 0x1ec44c949c189fa 0x270e4bc85d69327 0x213a4e2c5030a51) (w 0x8f24e3c6110c0e 0x1d824e4c5a901aa 0x1724e5c3810736 0x180408282f3004a))) (q (q (w 0x1c3c37849cd809e 0x1a6437f86d8939f 0x25234cc2cf09f2 0x274e06289d18672) (w 0x117431a86930da5 0x1c4444646d38002 0x275628e85fe911b 0x174a4ebc0d30479)) (q (w 0x27662df858310ca 0x1a42345c7110d15 0x12e441d46918d2a 0x12c0dd49db8966) (w 0x18ae315800093bb 0xb3e16788bb0d75 0x195e000892d0cad 0xd8a325c64b00c9))))))) (q (q (q (q (q (q (w 0xa2245dc325017a 0x175a496c26f0c42 0x187c14449df92fa 0xdc07b49e184de) (w 0x15601b805481ef 0xaea4f1c5751161 0xc1428742bb8526 0xae614982b88a1f)) (q (w 0x10a2212c3030849 0xc1428644298606 0xace14882b28a1b 0x2162213c303084d) (w 0xec0d148599362 0x67e01d819e8347 0x682285c3050a15 0xe406d41a18076))) (q (q (w 0x35e01c80d681b7 0x36206ec03901b9 0xbfc18f40d98072 0xc8617f8320863f) (w 0x14a028c03700a1 0xa441584053806e 0x23062bb88c08563 0x24ba4d8c575118d)) (q (w 0x1674453492f860a 0x2646182899093cb 0x3024f3c577115d 0xc406140c18062) (w 0x103e17d840e8187 0x1042206c2fb0819 0xbf427c441185f6 0x1176147845c89f3)))) (q (q (q (w 0x62a196c28d0659 0xc405f418b8066 0x27a62ba85ba817f 0x2262490c2051241) (w 0x15b41a348998ad2 0x266e2b4899a868f 0x256245dc3831175 0xa3c22c49598722)) (q (w 0x27662b489d888b3 0x11f234cc2fd0d31 0x10d4431447d8ae2 0x26ae31489aa90c7) (w 0x239a4a7c009129d 0xe1415e48e78606 0x18d631a8000857b 0x2318c6310001))) (q (q (w 0x18f400e40018c66 0x76320801c8c67 0x19231ec64900c9 0x193403246418c8a) (w 0x1ee328807a80cb 0x57a047c653011d 0x1a84171415f8cda 0xb8e34f82e28c8b)) (q (w 0xf22196c6a30659 0x1adc1e446498d72 0x1176368845c8793 0x1512261c6d70985) (w 0x1c4404745458dda 0x57e388815e811f 0x1b9a1e4c7110791 0x1ba4171464d8dd2))))) (q (q (q (q (w 0x130e37484c285c7 0x18ca328c6cf0d69 0x1b3c03d46338d9e 0x1916367864480f7) (w 0x1a32324c6cf0c91 0x1a5433946538e0a 0x7634a801c8cdb 0x18aa320c6fd0c81)) (q (w 0x1bfc48c462b8dfe 0x196637786588ce7 0x18c2346c6df0db9 0x1b0c36046318dbe) (w 0x636180008d2b 0x1972032c6c300c9 0x1a4c344465d8d26 0x18d634986348d13))) (q (q (w 0x5214bc2970029 0xa5400a42918522 0xb6e16d8014852b 0x52149c2930029) (w 0x1f1400a42d985b2 0x1a7e3e380148d27 0x52350c7770029 0x1f5400a46a38fd2)) (q (w 0x1ade3ec80148d6b 0x5235cc7cd0029 0x1f8400a46c18f26 0x1b3e3ac80148d87) (w 0x52368c7e50029 0x1f7400a46d78fa2 0x4600882de802b 0xb7a004c00905bd)))) (q (q (q (w 0x1cac16f40138026 0x1a7e397869e85bf 0xae215dc3010575 0xf414942b98602) (w 0x1a4e39686928527 0x1a8216fc72f05bd 0x1d3c35146a18e42 0x1ad639e86b48d47)) (q (w 0x1ae235bc7410d6d 0x1cc43e446b98e6a 0x1b0639186c08dbb 0x1b3a361c7490d85) (w 0x1d2c36846cf8e3a 0x1b5e39c86d68da3 0x22ea00ac7450029 0x181c4ec46df8b2a))) (q (q (w 0x111622288628dcf 0xd72374c27110d9 0x4436e46ed8522 0x123c2a984928ddf) (w 0x124e0258086891f 0x1bf62bd84610ac9 0xdc41b985a50575 0x1c161d1876e8dff)) (q (w 0x1ae2388c3870fe1 0x1fd238ec6cf071e 0x1dd431747118e22 0x12cc3c0472b8ef2) (w 0x163c1144731905a 0x15c18a807a8e73 0x806034820080f7 0x11d43acc2ed0561)))))) (q (q (q (q (q (w 0x1e4e22f877788f2 0x1f162cc859b1045 0x1f1e33f865106c9 0x2482150c2a1067d) (w 0x18ba33cc0e70cf2 0x4436147c9838e 0x100421747cd8026 0x1bbe00986ee8fa3)) (q (w 0x1b42186c30d1179 0x15c0e947d5841a 0x2e404741ed83da 0x116c0af408f8652) (w 0x101c45e40b98392 0x243e6445b8806 0x162c27885e28f9b 0x1f762c688ec8fb3))) (q (q (w 0x116e18a830908b5 0xd82285c1dd0a15 0x14323f0c5e1113a 0x1f96245849103ca) (w 0x2d23f4c5c90fb1 0x11d2431c00f000e 0x17243ee486d88be 0x23b60f181a09177)) (q (w 0xe5405083e70681 0x354213836e9233 0x78c0b081a093b3 0x4436049eb847e) (w 0x27b63cb80130012 0x257a4f7c09101b1 0xf9c4ac866110e2 0x13b424549598142)))) (q (q (q (w 0x27641ba495f856a 0x165c2ce87a893b3 0x2466192891893e3 0x8fa4f9c59d0b65) (w 0x246441149f586d6 0x243774919905e 0x41c20083da8ddf 0x27e613285e493ef)) (q (w 0x27ee19383df0681 0x27f6105827f0475 0x2400980110d41 0x2806276848c93ff) (w 0x27fa4bac59b12e9 0xaa431549ff8ef6 0x101c4fc4a038686 0xa3c44649f98b92))) (q (q (w 0xbec2f04a05851a 0x4942f24a0785fa 0x195c06141238246 0xf7c20183c8824b) (w 0xf141a043c9864e 0x1aec20643df864e 0xd0417083428caf 0xa5c2b242e18ce6)) (q (w 0x8143c84a09852a 0x51c2184a05940a 0x9a413386469417 0x10c0a180ea941b) (w 0x1bbe3f686ee941f 0x1b423f6c4010bc9 0x202400980090022 0x82c137823a9423))))) (q (q (q (q (w 0x97c1154a138b46 0x285e231847a942b 0x22f250cc3350ac9 0x286e3fb87d30e76) (w 0x10b250ec20f0d81 0x175250fc2f705f6 0x9bc48a4a2189b6 0x288e13085e2922b)) (q (w 0x169c233819b0919 0x13f42e685f8944b 0x81405d8a14944f 0x223e2e2888e8177) (w 0x103427c868d0d7d 0x285636c84f88d1b 0x486090812b085d 0xcf2095c3e51331))) (q (q (w 0x4aa514c7070d52 0x16b2095c5690726 0x1aa419f49439286 0x4341e44a2b8e0e) (w 0xce410785648793 0x22ce30d88b2945b 0x81445d889f12dd 0x5144834a2f84c2)) (q (w 0x462518c3990626 0x241a0a0c1090282 0x241e1ca83170292 0x1b0a4d4c3831351) (w 0x28c2519c20f041a 0x15c44478a319156 0x28de1058220946b 0x25de41789771045)))) (q (q (q (w 0x19fa462c8c50859 0x1f1c1164a398ca2 0xf8451485d68f8f 0x39a51dc571064e) (w 0x27ca073c343112a 0x7940cf43438af2 0x1664248848b147b 0xfbc515888e947f)) (q (w 0x22f2520c5710142 0xe4419f89fb0536 0x28be1218a2e93f7 0x1c3c1b0895f0bc1) (w 0x17824afc58d0d5e 0x17ea521c58d080a 0x221c22845078a0e 0xa42522c5030832))) (q (q (w 0x8fa523c2110426 0x67449d4a498416 0x24ee4d0823b047a 0x3aa525c53f0bc5) (w 0xaca020c041013e 0x35a526c3590056 0x27ac4f24a4f825a 0x16d24f5c20b146e)) (q (w 0x82c11d4a518af2 0x24de0fe893694a7 0x1b7e4b78a390dbd 0x28e60f181e50bf5) (w 0x29562cd83a7112d 0x223a52bc17b08f1 0x15c405083ef12f2 0x1e3c2e287a692f3)))))))) (q (q (q (q (q (q (q (w 0x1764372851294b3 0x296e15782908dcb 0x1e3c3aa86b30f6d 0xed41d887b5135e) (w 0x23041a1859706f6 0x1ef431289490b72 0x14cc29787c109b6 0x297e4d7842e94bb)) (q (w 0x1ef2530c5690f81 0x18943dd8a638942 0x279c532c5b90b32 0x1edc0a28755076a) (w 0x16ea533ca610f7e 0x1d522ddc6270762 0x1e3c1da860b0d66 0x16e41c287c3135e))) (q (q (w 0x14cc29788b30686 0x1ed43db83eb0ace 0x29843df85bb1182 0x297a359c7c10ace) (w 0x297e3db837b074e 0x29a62cc84a30f75 0x1c2c3668a5f11f2 0x189452e87bd0bb2)) (q (w 0xfac35986050c36 0x14c42dd87b714ce 0x1dcc53087bf0ace 0x1bfa2ddc7c102f6) (w 0x1242359c0b70802 0x136c31c4a5d88be 0x25241f587bd0c2a 0x8842ab81450f82)))) (q (q (q (w 0x14c41bd83b50eaa 0x16ec53087bf0ace 0x83c1068a5a8c73 0x18e452dc2211306) (w 0x159c2dd87270f6e 0x62415b87c68c73 0x1f1e29a85330a5e 0x16ec31c83b114b5)) (q (w 0x29843df85670e4e 0x18e62ce878e8b77 0x299e3dc856f0f81 0x155c2d945bb8b76) (w 0x1f02535c17b0442 0x16ec536c7b30ae2 0xfac31387b68b77 0xd9435888810bb2))) (q (q (w 0x1ed405e82b7071a 0x16642cd878f0f76 0x13541a985b71206 0x1eb4231847508f2) (w 0x2c405580b30eaa 0x5ec3e085710f66 0x159c29985310a5e 0x392537c6050b76)) (q (w 0xd4c52b4a71828a 0x16cc2dc85530b76 0x299c536856714de 0x25c6106897094cf) (w 0x299c530ca610f7d 0x29be313897494cf 0xe343df87b70f6a 0x29ce2b383a3073e))))) (q (q (q (q (w 0x159c12186390b6d 0x240a31cca670ee6 0x18942d84a758ace 0x1ed405e87c694ef) (w 0x1dcc2cc859b0f76 0x29d43c78a7714ce 0x18e653985670c72 0xd4c231817708f1)) (q (w 0x15c42b787b30f72 0x1f043e3c5bb0ace 0x29a43b946398c72 0x1f1c2db4a6794ce) (w 0x18e43de8a670f82 0x16ea31cca610ace 0x18e43aa8a6d0162 0x1f1e1d885b48c73))) (q (q (w 0x16ec05580b30f59 0x217a2ddca6d0c72 0xc9419d85bb06fe 0x217e31f867e8c73) (w 0xac2530c8710d61 0x14f43ee4a67805a 0x7742874a6986c6 0x11cc172852d0a46)) (q (w 0x29b62a0846e83bb 0xe244b7854306c5 0xc5c1864a73817a 0xd6c0118100861b) (w 0x11942b24a75815e 0x29e6197835694ef 0xd6253dc36b0921 0x1ee253ec32f0162)))) (q (q (q (w 0x11ca53fc4ad08be 0x2a064368a6794ce 0x19f4328871514d1 0x24406b4a698cfe) (w 0x2a0e1ba836f0272 0xe443d985770b6d 0x189c3db837b0b3a 0x174c455842c950b)) (q (w 0x1b3415e833c950f 0x1c2c35786a91513 0x16342eb87010e0e 0x16ec3e189af0b7e) (w 0x1ed419287b707ca 0x18e422f895e9517 0x1b2427888710f76 0xc4c21688c50d8e))) (q (q (w 0x26bc3de85bf0b1a 0xc9430d86250f86 0xed43da87b307ca 0x1f043db8903075e) (w 0x189c54286050b3a 0x16fc51885d68c73 0xf942dd861b0f86 0x1f0430286270f6e)) (q (w 0x16da4afc6390eaa 0x1ed42ce8a8d874e 0x2a3c4af87b2951f 0x257c31287bc92bf) (w 0x2a3e26d87c092bf 0x1c2c36681451111 0x18142dd8a8f0baa 0x1ef431c8755150a)))))) (q (q (q (q (q (w 0x189c4d787b70c4a 0x1f0c2df895f06be 0x6fa31cc7c10c36 0x6fa4afc023005a) (w 0x175a542c01f0052 0xf944c248ad915a 0x13c42f04985864a 0x186c3e189af0b7e)) (q (w 0x18e62bc86389523 0x16ca549c6090bd1 0x24d44584a958aea 0x2a5e2ba89f2926b) (w 0x17fc2ae813911f9 0x2a6e2ce887e9533 0xc9405083ef12f5 0x18e631c8342953b))) (q (q (w 0x2a7e2cb861b10fd 0x23e2550c6230b71 0x166c5284aa38b32 0x170c2eb4aa5875e) (w 0x189c2cd89ae954f 0x1f0c4d685b90b6e 0x29942db4aa98f82 0x118c0d14a658af2)) (q (w 0x182c5454aab88be 0xedc1da87b70f66 0x1f0c3e0837b075e 0x2ab630285b89517) (w 0x220a532ca8b14c9 0x22ca545c5970c2e 0x1d545328aaf8af2 0x165c30b85b294cb)))) (q (q (q (w 0x2ace31385b89563 0x2ad62cb861b14a1 0x2ade04d80a30c55 0x164c05e82b7133d) (w 0x2aee1e584269573 0x230e2f288c3085d 0x252255ec1e3033d 0x189c5484abf8b36)) (q (w 0x1e3c2c987c10c0a 0x2840734a918c72 0x12ec3de40e7853e 0x1eec2bc88b10c4a) (w 0xe7c5324ac18952 0x2b1609c80d69587 0x18be0c381850c5d 0x2a362bb859b1519))) (q (q (w 0x2992559c3b11565 0xfbc4d44ac78142 0x29943e085bb1353 0x5145324ac9958e) (w 0x2b3626e87b89597 0xc32567c02100a1 0x29fc2454ad189de 0x1eec27685990572)) (q (w 0x18242df8a911486 0x2a343da87b70f82 0x220a393c7270c4e 0x2a463128a7f8b36) (w 0x2b4e12d813f0511 0xec43da8ac90f65 0x1f1e2bb87c695ab 0x17062e084d70ba9))))) (q (q (q (q (w 0x15dc19783a706b1 0x1eec0fd8a6295af 0x2b043b985791162 0x1f040bd8acc94c7) (w 0x1ef256ccac10ee6 0x1dcc5478ad9123e 0x166c56a4adb9582 0x2ab430588830f6e)) (q (w 0x220456d85d50c0a 0x1f042df85bb10e2 0x10c42798ad095bb 0x18941f28acb0f7a) (w 0x166c1d385b30f66 0x10ac2038403135e 0x1f0439287ab0f5e 0x13ce1bd85df0af2))) (q (q (w 0x1edc313897515a9 0x26b42f18aa909e6 0x1c2c38786a90d9a 0x177c2bc87010e0e) (w 0x1e3c2c787c10b7e 0x7c02844f38c72 0x14b42ab80810442 0x2b643de86251106)) (q (w 0x13cc2f484d5151e 0x15e406f87c10b76 0xa1453149af94ca 0x2b245308ab89553) (w 0x25d41d887b50f66 0x22c41bd87b70f76 0x1f043028aad0c16 0x18e43c78a650af2)))) (q (q (q (w 0x26bc56d85e892eb 0x25d43e085bb09e6 0x3dc11044f39552 0x189444182890aae) (w 0x2a3c56c89af8f7a 0x16ec4408add0bd2 0x96c4ba85790f82 0x26bc56d4a6189e6)) (q (w 0x26be2bc8a8f15b2 0xec452f83eb0f6d 0x4fc3da8ac90f66 0x16e444182890b36) (w 0xfac4b447b58f82 0x2b0c31287bd028a 0x1aa43da86270f6e 0x16fc4d785d50e0e))) (q (q (w 0x298436487c10b76 0x177c4ba84f304b6 0x13bc28947b594ca 0x2b1c483831313f6) (w 0x1b3439387b307ca 0x1c2c38786a90c9a 0x175438087070e12 0x1ef431384db0f6e)) (q (w 0x1ed40f481fb14c6 0x25d4279826904ce 0x16ec39287ab0f5e 0x1e3c5328ac10ee6) (w 0x99e3e085bf0c72 0x15e413388b30f85 0xa2447d85fe84cf 0x13be0c98a5284d3))))))) (q (q (q (q (q (q (w 0x9a4443843d1389 0x229a21ec28904d3 0x4ec2fd44f38196 0x144e27f859f0bf2) (w 0x18e620c861d0bf1 0x1232062c0c501f9 0x6f2326c4fb08ca 0x4b4080472583f6)) (q (w 0x32c0814727820a 0x142413885fa8f1f 0x1ed62d3893a8f5f 0x1eba453c3e3154d) (w 0xe842d647af8b3e 0x1d4065824091f7 0x9060fc81f31342 0x1d9a483c3130859))) (q (q (w 0x286249dc94d12de 0x8e24a6c5cf0b42 0x27f4458423991d6 0xa4c24848eb832e) (w 0x25a622f817d02ea 0x26224b3c21312cd 0xfac45649758b7e 0x6f403f81be9313)) (q (w 0x23ae2bc88ea80ff 0x20dc41a86091061 0x27161088292935f 0x40a4a5c4011295) (w 0x40a4fec0ff003e 0x66c11f4a1980a6 0x173c2fe4a5f8422 0xa2c1a24a61882a)))) (q (q (q (w 0x34411e428b851a 0x8141308230868b 0x299644088f694c7 0x14ac0f284c50a1d) (w 0x198c0714a8f8a5a 0xa2409885fc8cc7 0x17e2553c075121a 0x1d2181c3050606)) (q (w 0x83c3514345868a 0x84c4d083449553 0x298c44f87dc868b 0x2ab62c680bd04c2) (w 0x2204447c571111d 0x2b0e31288169583 0x213a563c6251061 0x2612564c61b0c4a))) (q (q (w 0x24240d149858ae2 0x140c2fd4acb8382 0x15bc4564ad184e2 0x25ea56ac14507d6) (w 0xc9405083ef09ba 0xdc01d81c095b3 0xd5c055829095b7 0x18944124add86b2)) (q (w 0x2b86312884295bf 0x270a571c6251099 0x2b961f789c38ae2 0x1a9c1a04ae78142) (w 0x1a9e2b880a107de 0x1a8a574c2611175 0x14b2575c17302f2 0x5f40e14aed85da))))) (q (q (q (q (w 0x2bc60cb823e95df 0x1762579c5c512f5 0x254a2ecc5dd0a62 0x840e045dd8422) (w 0x9d411d4953837a 0x22ac2ec42758326 0x22ae0a283eb0862 0x2bd601c803b047d)) (q (w 0xd6c1ac82eb0565 0x5cc0bc829495ef 0x2be42b1822095f3 0x17141334afb8666) (w 0xc4c30a88aa95fb 0x28d2580c39f15ff 0x17dc1444a358c2a 0x1c02889089607))) (q (q (w 0xc7414481e30346 0x2c160fd8a8f0892 0xc7428784c50a59 0x84028806b10d2) (w 0x7ec58281bd0382 0x16fc30585e090d3 0x249456781bc960b 0x143c547806b159f)) (q (w 0x2b2a547c4c50a2e 0xb5418f8acb8102 0x7945674b078a1e 0x14b4583806b159f) (w 0x1ac5654a8f951e 0x149429582e9063e 0x22c44f98869151e 0x18940fd85b90af2)))) (q (q (q (w 0xac1584a8f955e 0xf44fa82b89597 0x24d62ce8935032e 0x27d611f81370475) (w 0x5e451b801f0385 0x34c1bc4b078af2 0x146c0de4b09866e 0x25c228dc197091e)) (q (w 0x29943894971801e 0x119c0c8848c94cb 0x1fa648787e89617 0x11e40ed845f0345) (w 0x7c542802b0386 0x13142734b0d800e 0x11d41a98758961f 0x29ac2a98b0d08f2))) (q (q (w 0x15e44f48a9502f6 0x7e402581c28eb3 0x1fc02881be8097 0x26844e480749623) (w 0x1ac02888e09627 0xae601e82b8962b 0x1f9416a84c51501 0x22e2540c45f0916)) (q (w 0x840de48b995ea 0x23840c981f3162a 0x27760fc89dc91c3 0x2c560cb85a714b9) (w 0x11d258bc2130d85 0x209a58cc5530a8e 0xc8258dc819065e 0x443514b1d85ca)))))) (q (q (q (q (q (w 0x4a58fc80d0026 0x40a590c3f307ea 0x2c8e034804f01ba 0x165c2cc84a91091) (w 0x2c9e0588af6964b 0x165c2cc849b1091 0x2cae254878c9653 0x81443a825d0455)) (q (w 0x199c08e80570f86 0x39432f866110f6 0xfac405874d0fce 0x136c57f40e5828a) (w 0x90c3c68a8f109e 0x56c05e838901ca 0x2ac05886a30ede 0x2b242dc40e5812e))) (q (q (w 0x21040bd8b2a8ccf 0x1d362cc88491652 0x2acc41b80e50442 0x165c4f8859b1056) (w 0x21542a385570b02 0xe2453840e58b2e 0x18542ec4581817a 0x27c62a388b68fcf)) (q (w 0x2caa538c13701b5 0x165c2cc884902f2 0x2cc1104aff81ca 0x2bfc07285470aae) (w 0x2bfe39380dc81cb 0x2b4594c1790441 0x70c0ed81a29657 0x25060268941165b)))) (q (q (q (w 0x1d32597c49b1081 0x154c3bb474d8b2e 0x2b45978b318a8e 0x151c2ab874d0442) (w 0x1dbc07285991092 0x244081474d8b2e 0x394050881c965f 0x1512599c5970e9a)) (q (w 0x2bca2a2c96f0d02 0x21543e184db07de 0x37c1928a8f109e 0x166c415874d0706) (w 0x2c943c680e5103a 0x2c7a072cb330b2e 0x9623a6c80d0012 0x1efa12cc5c50392))) (q (q (w 0xf415d47bf84ce 0x1f3640287cc8577 0x28da579c57510d9 0x15e44814b1f8af2) (w 0x2b1e3138ac6964b 0x259a584c5a91611 0x15e453549678b52 0x258e2d4896294d7)) (q (w 0x9d231cc5a10c71 0x187c56842758b46 0x298e2c78a6295a3 0x23a587c519161d) (w 0x82405c408f840e 0x81e2e583c88173 0x24ca1e4c5c31475 0xdfc55c45cb8b3e))))) (q (q (q (q (w 0x1d6654b87589267 0x9624b8c00d12e1 0x2bd447242598412 0x1cae38f872a91cb) (w 0x276203dc14700f5 0x184c09549d98b52 0x28ee2bd8a5a8257 0x26124bbc7c512ed)) (q (w 0x2c1a2498586fa 0x296e2bf8adc868b 0x1f82556c5c91559 0x165453947e18b1a) (w 0x18be019862e94e7 0xc3242dc59510b5 0xbec22d430d85ee 0x29163148a4488b7))) (q (q (w 0x9a20eec57503b9 0x18a421e42698c52 0x2a062ba8a80887b 0x21a2181c303154d) (w 0xa2c4fd48698c52 0x139416a84ea8517 0x1c2c36682bc89cb 0x101438386a9067a)) (q (w 0xdf435783250b1a 0x182c2df85d70e02 0x23aa15ec3e50ae2 0x26c04744eb8b4e) (w 0x26e2ba8792811f 0x29123c9c59d13d5 0x138c0ee48eb860a 0x27ae2cc8a8083bb)))) (q (q (q (w 0x2a824fdc04f01f9 0x60c5004a45876e 0x138c2708a109403 0x23bc3d7819e9503) (w 0x123c245855908ce 0xec446447af8b3e 0x1742553c5770c4e 0x2ae650482db05b2)) (q (w 0x30e325865b0185 0xac256ec4e108e9 0x17344e04b3385d6 0x2cd61db85b89383) (w 0x1dc259bc5590bf9 0x10c0744b398492 0x17820a4c1490087 0x28720ecc5e503b2))) (q (q (w 0x13f42ff4a1d841a 0x1bcc2d64b3b8c3e 0x2cfe1f2833e967b 0x2d0627084fd0a51) (w 0x14925a1c2bb06f1 0x1ce2174c52b05d2 0x15e4458473984c2 0x2d1e1d782b8968b)) (q (w 0x2d2625d84b51075 0x1f725a5c60b135d 0x18544d74b4d8b7e 0x89a4d7cb4b109e) (w 0x204a113c22f0a76 0xae2117c5710ade 0x194c33d453b951a 0x1aae0fd86aa9697))))))))) (q (q (q (q (q (q (q (q (w 0x1c925a7c59b12b5 0x16641ff4b5182f6 0x1aaa1ffc301060a 0x68a5a9c8010c4a) (w 0x1584105820d0916 0x1ce1808073060a 0x1fc2355c6ab1001 0x1e5c2d282611176)) (q (w 0x1ff428d845f0916 0x17a4380870f094a 0x1fd42b4817b0f62 0x18a440484e9101a) (w 0xb5c16883050c3e 0x146e30284d50602 0x1ff245dc5691011 0x160c2c2880d132e))) (q (q (w 0x146c3554b558602 0x1dec4008b53100a 0x1aae31289f28a37 0xb5c168846b09d1) (w 0x2d5e2ba86aa96a7 0x1fe41ff84a90ff9 0x219a5a9c51b16a6 0xe3c388875d02aa)) (q (w 0x1c1c45285ad06f6 0x1fc43cb85e9048a 0x117c24585a50b4e 0xc0418284a70ffa) (w 0x21923aec60716aa 0x1c443cb85e9048a 0x117c24585a50b4e 0x1c463038301060a)))) (q (q (q (w 0x1c443f8c4a70ff9 0x1c465aa875d0c52 0x1c4440689970fe1 0x135440088090602) (w 0x2d4c40288bb0a36 0xb5c16884e88603 0x2dc1bc43018602 0x1c461f5899a8a37)) (q (w 0x257239cc2050e71 0x16a411d475d8b52 0x148c14285268fe3 0xc1417f83011002) (w 0x5960b2819e85ff 0xcf4180c9230ba5 0xc162b8829f09b2 0xa52400c4bb05fd))) (q (q (w 0x171451048678666 0x25761d783709177 0x1a7a5a9c3251385 0x8341078073129e) (w 0x1dec0bd82210ac2 0x20043bd40739002 0xa145838ab88d3f 0x27942ee820b0122)) (q (w 0x1cbc12d82610f2e 0x1a7c2bc87b10bbe 0x1dee1f585d88e5f 0xb5c16884e71631) (w 0x1a7c0bd82ff0a22 0x220426d877a85a3 0x1fd43ec82d78e26 0x1cc54a86270e5e))))) (q (q (q (q (w 0x20342df860905a2 0xbfc1ff88b30ffa 0x12b417f40738af2 0x2012039c0730ff2) (w 0x202417f8073096e 0xb46123896e80e7 0x29a217fc3171415 0x16644574317880a)) (q (w 0x16e42a7893487ff 0x29ec11f469f9162 0x1dee1ea85648e5f 0x1e5e04080850381) (w 0x117c4b4894f1621 0xd5c01583588f63 0x1d603980748fb3 0x221a374c0730dd1))) (q (q (w 0x1cc49847f580e6 0x1ff603988e48ff3 0x26aa400c0731209 0x1cc486480580e6) (w 0x9de03982769013 0x4a406c0731341 0x1cc008401380e6 0x2603980088023)) (q (w 0x1ed2443c073126d 0x1cc13447b580e6 0x10f6039843c84d3 0xd12457c0731625) (w 0x1cc120434580e6 0x23960398b208483 0x5aa039c0730ded 0x2b141b746f789a2)))) (q (q (q (w 0x24362c8879a920b 0x24c63d085951045 0x1e12486c5931219 0x208a49ac4b50936) (w 0x173c4ff4937871a 0x2436486893092d3 0x67a498c4ff0919 0x186c41b49a182c2)) (q (w 0x126c41749ab8c4e 0xec11c4a0b905a 0x140c03a4a698072 0xe401e837494f7) (w 0x2c1e1088b16958b 0x159245cc19b1171 0x2435b4b1388c6 0x23ba58bc0110026))) (q (q (w 0xa4258cc61f09fe 0xaac16f80110026 0x4c36b42df855e 0x1ae2590c0110012) (w 0x1ae600480110026 0x15924e2c2131389 0xb7c23c4b55866e 0x2d6e0c9807496b3)) (q (w 0x2d7625b84b11075 0x27125afc5cd0df9 0x15840cb849112a6 0x209c2c88844938b) (w 0x16142c3882296c3 0x25944294b6196c2 0x2d8e4ab885292cb 0x1ec25b2c2b90929)))))) (q (q (q (q (q (w 0x65c11d82130a9e 0x2c1c4eb86c28f63 0x2da620f85fc96cf 0x1e825b5ca291369) (w 0xcf25b6c58b0b1e 0x14e4297829f0722 0x12602481048a5f 0x2dbe03a82771391)) (q (w 0x14925b8c19b0921 0x2dce2918085810a 0x1ad25bac88710c1 0x2dde00480110026) (w 0x414066804f00e9 0x443674b7981fe 0x5f40ba86c296f7 0x173c20f85f896fb))) (q (q (w 0x138c27087cc96ff 0x2e0e0118af69703 0x53403a4b8586b6 0x66c11d4b8782a2) (w 0x180a5c4cb070d86 0x1d2301c5cf083e 0x17344db4b8b8846 0x2da62e78b68936f)) (q (w 0x23f2120c1970481 0x4c5bd48fd8196 0xac23c4b7b8012 0x2e2e5c585fc971b) (w 0x282605580b31411 0x203a45cc00f1171 0x2dc25c7c81d0b1a 0x5e457b4b7188ce)))) (q (q (q (w 0x1b0a5c8c57f0442 0x2a225c9c17302f2 0x1c4c38b88710ca2 0x1a642f04a89864a) (w 0xaf43be41d983b2 0x183c48345e18efe 0x840348052920f 0x29c05686c2972b)) (q (w 0x2e662df812a972f 0x1cca52fc5a714bd 0xd60188035133e 0x179c2df84051051) (w 0x262c3b94b9b8bc6 0x119c5948296973b 0xed44074b9f8a96 0x15cc41e4ba1904e))) (q (q (w 0x23b64768a489747 0x29260bf81770dad 0xc8c29e87ed06f1 0x29a45ad82388fdb) (w 0x1bb614a86ec94d3 0x20fa5adc0ad0441 0x20e25d2c5690ad6 0x2ea62528ba78962)) (q (w 0x2eae0b981790dad 0x1ff25d6c3070861 0x33c08080ff00fa 0x297c5cb47fd8b52) (w 0x2ebe10580cf0ffa 0x4020e2c1c502d5 0x221c0e04bb1806e 0x23762b988dc9767))))) (q (q (q (q (w 0x5cc57c829106b5 0x4041108b2b0072 0x204a5dac0b10afe 0x2bda5dbc56d0ad6) (w 0x8840b9817b10ce 0x13401b80b10afe 0x2bdc016835a90cf 0x2e8e5d188189773)) (q (w 0x1a860bf81770d41 0x2eee2768183091d 0x124400381610135 0x28f25dec45f147e) (w 0x28f6248848b02c2 0x2efe46f84a91089 0xaca5dec5991779 0x5fc35b4027804e))) (q (q (w 0x5fc3614bc182ee 0x62439c4bc382ee 0x2f1e15c8bbc978b 0x172439c889f0bc9) (w 0x1b8c1878636913f 0xc3618684f90d32 0x241a187c6b30bc9 0x882359c405070a)) (q (w 0x4e455d49079772 0x2b5c15d8a5506ea 0x72c22d4abb8b36 0x1aa4536833c95af) (w 0x2f263838a6d8daa 0x2e42526ca4d14f1 0xccc5c8c22102f6 0x219e0588867176a)))) (q (q (q (w 0x88257dc57f15f5 0x25025dac20f014e 0x15841104941800e 0x29c05686a29797) (w 0xe844d9875e979b 0x171c20185e49367 0x25f6298897c8b8f 0x2f2614f8bc90ba5)) (q (w 0x2f3e19b80d306e5 0x30a5e8c89d1251 0x5dc48d40c38062 0x1ce450085e29237) (w 0x25aa500c87b0e1e 0xe041a0496b8b4e 0x5ec3504bd3864a 0x2f565c987888d43))) (q (q (w 0x525ebc0910169 0x1e225ecc17702fe 0x1b425edc4a50952 0x13c0824bdd82e6) (w 0x257e596895e97bf 0x2d9a542ca851621 0x6f2596c5a90bba 0xb540ee4be1831e)) (q (w 0x2f8e2cc85b683bb 0x253a46ec37f11b9 0x5ec5888a851796 0xe6c2d64bcb8aea) (w 0xfb402d811a97cb 0xe406a80748237 0x2f9e2d3884487db 0x59250ec20b1439))))))) (q (q (q (q (q (q (w 0xbbc013416583be 0x77e3138b34804f 0x2dc2177c57707fd 0x167c4db43ff8b4e) (w 0x2cd62d08b7e936f 0x2efa301c5a10c05 0x15f448d4b71834a 0x26ce21589b29237)) (q (w 0x26f25bfc5a9179d 0x5444fd49bd8c52 0x2d363058b4c93f7 0x2f4a45ac57b1169) (w 0x155c4e24bbf8ada 0x84610888b8938b 0x25d2120c5a70481 0x160c5cc48b98c16))) (q (q (w 0x1e4e2bc879292eb 0x2822586c17d1619 0x169c5c44a098afe 0x2d9e2d48b669713) (w 0x227a5ccc561173d 0x15cc536489f84c2 0x1cbe2d4872e8ae7 0x1fb23d8c5a70f61)) (q (w 0x15fc5c847ed8a72 0x2a261c28a8894db 0x1512186c2fd0619 0x169c10845458b2a) (w 0x25060be89408423 0x227a433c57f10cd 0xc9c324489f8b1e 0x2e465c687768c93)))) (q (q (q (w 0x21ec3878a4b12dd 0x169c5784a4b8b1e 0x1eac2e48a0495e3 0x2e7e0bc8bdc940b) (w 0x2f3e056817f0441 0x2f9a311c6230f8d 0x2ac3674bd38b3a 0x13457b4bdd8166)) (q (w 0x23e40bd89f097cf 0x2be057801497d3 0x2b725f5c02d0521 0x2eec113446188c2) (w 0x89e05e887b1496 0x292e1cf838d103d 0x2b7605980ab0029 0x24825ddc7d914b5))) (q (q (w 0x1c3c43d85c9061e 0x28062c78a00861f 0x2fb625084bb0f09 0x2c4a5f7c4a9105d) (w 0x29e43ec8291148e 0x276406983cb07aa 0x2b142ba88a914aa 0x1b5a3ecc59d065e)) (q (w 0x11ca4ecc0b30156 0xa5c23c4bf189c6 0x2c7c1a980b30156 0x2fce2ba890302f6) (w 0x882013c02706b9 0x2fde0598bf58afe 0x2fe61f083271385 0x1a7626f84d70d39))))) (q (q (q (q (w 0x2fee05980ab0d85 0x2ff62ce897117e5 0xc5c4b78bd114e5 0x101c494825294e7) (w 0x2eea203c5c90212 0x29ca2afc55f08ce 0x29ce05e8389080a 0x130e0e584f50985)) (q (w 0x1d72450c3891141 0x195c0ec4bd18416 0x1b3a32bca070ce6 0x11d25ffc00b0006) (w 0x7244954a6794ce 0x16fc4034c018412 0xf843244a07940e 0x1ccc45e43e18b86))) (q (q (w 0x15f43bb46498f96 0x1f2e2c485ac8e67 0x261248ec0d31239 0x107453d4c038142) (w 0x29ee30e85fd0bf6 0x10642a8855b1685 0x161c26e89429687 0x1922602c77f0f06)) (q (w 0x15b43e546498fde 0xe6c1ca88328f97 0x1aec55b82e0980f 0x4a4260815d081e) (w 0x204295415d878e 0x7f60fe817b0386 0x572170cab71405 0x19441288253006a)))) (q (q (q (w 0xbec147865310e2 0x1b7c2a2867b0cfe 0xd7c05e82050456 0x15c42e28383064a) (w 0x10842fe40358b2a 0x168c13b8a7a82bb 0x17fc28183ec878f 0x9de20c82771686)) (q (w 0x108605085711351 0x15d441f44c190e2 0x15f441c454590a2 0x15e42be883c8dbf) (w 0x280e10282d09353 0x2fc253dc5f710f9 0x13644094ab785be 0x275e10989d69687))) (q (q (w 0xd8a5f8c4e30a59 0x302629e85c3081e 0x1a7419583c506c5 0x1afc60485d70baa) (w 0xd9a195c64b0c6e 0xcae19582f905f6 0x8ea1e2c93f0da1 0x9d20b1c16102c6)) (q (w 0x55c3fa83c70aba 0x70a13ac1fb13c2 0xecc0824c0982f6 0x173453b4c0b8162) (w 0x303609680d894ef 0x175c2ec85c51599 0x303e1058b28959b 0x1dcc3c585c51809)))))) (q (q (q (q (q (w 0x5dc14a4c05974a 0xe45d84c1182fe 0x40657f81009763 0x24724afc02312bd) (w 0xf744a5491d8416 0x160c18e845308a2 0x9d24a5c6070ad2 0x2bfe10585a315ea)) (q (w 0x1401280dd13f5 0xb4c16e84e8804b 0x71c0f581d09827 0x19b40f6887503d7) (w 0x17142ed870d0cd2 0xfac60ac56f09ba 0x167c4984c17828a 0x9440ea85e29263))) (q (q (w 0x7840e641d584c6 0xebc2cd88f883c3 0x1606050858084c7 0x245a60cc57713e5) (w 0x13745e449178416 0x4a42f24bc98ae2 0x71260dc26504a6 0x1a0411482510306)) (q (w 0xd9a0e2c2050d22 0x22044ef4c1d880a 0x17624efc57110e2 0x2c3c0e14c1f89b6) (w 0x8c0804c21855a 0x2b1c15e8ac89847 0x309e2318776984b 0xdda051c0a30541)))) (q (q (q (w 0xae2150c8990c26 0x1714446436986d2 0x28431f833e86ef 0x18fe1f785d30e16) (w 0xc3a446c5c91445 0x1734283430f84c2 0x3b40488a4e8a0f 0x83c0558a6c9447)) (q (w 0x202453d89bc949f 0x135453349bd8c42 0x204c2f481dd14f7 0xadc3f0849b0a66) (w 0x22c44a388150aa6 0x182c2df85b906f6 0x22e2614c81d080a 0x1c4c4408c290ace))) (q (q (w 0x206c40e860b1736 0x1ba41444b9b901e 0x165c56884ff170e 0x25ce0fd8adb12e6) (w 0x13b44b98b8f1735 0x25ce5228811154a 0x2b6e4f18a970345 0x126c40a85991279)) (q (w 0x242456d881309d2 0xc7c0358797009e 0x25cc174852b0a4a 0x7ec52285b9168e) (w 0x219a4b9cac3102e 0xed443f8a458aae 0x2dc53a8b2695b7 0xadc1b08c1d0646))))) (q (q (q (q (w 0x11ac202858b070a 0x20ec52288f894eb 0x2d3438b865114ea 0x199e1da86670aee) (w 0x2b1c3338a8d15bd 0x2b6c570862515c6 0x1ef2333c97305de 0x19441b085331316)) (q (w 0xadc38987171102 0x2b7c2028b4d070a 0x213c421858b151a 0x25ce5638605153e) (w 0x291638988811171 0x2a7c4278adf169a 0x213441d856f158e 0x8c143810494eb))) (q (q (w 0xcbc058835b15ee 0x15dc4b98aa314ea 0xed42dc884d076a 0x146114973902e) (w 0x16e253acaf706b6 0x2b863128adb876a 0x29963058a651699 0x286257bc7f90511)) (q (w 0x127440a4a1993fa 0x18943be85791162 0x278c2548814964f 0x2b843be8b271026) (w 0x199e33389730c4a 0x24ac084810b0f91 0x8f23e4c5c904a6 0x185460f4973818e)))) (q (q (q (w 0x9bc5e84ae187d6 0x27164e2896a964f 0x21a253bc59f14ed 0xaf4423486983be) (w 0x20bc54783b5102a 0x165c2ce87c510d2 0x138c004486981ca 0x173458b4b8f89c2)) (q (w 0x224c2ea4b9b8b9e 0x1aac421489384a6 0x30a626d8b009847 0x1d9a611c5791846) (w 0x211c2ce8c2313ce 0x1aac5f688429847 0x30ae132840697db 0x29aa5f6c57917d9))) (q (q (w 0x212404b88390c36 0xc9415e8985060a 0x28d43b383af1046 0x210c30a8b2506f6) (w 0x17141f38bed128e 0x308c40a87bb108e 0x210a182c5790b3a 0xfbc355897b09b6)) (q (w 0xc943dd88470b8a 0xeac3b388230142 0x20bc2bc837b076e 0x167431385b5060a) (w 0x1aae182882f0af2 0x20bc3558aa71029 0x23b411e4305860a 0x1aae105800f018e)))))))) (q (q (q (q (q (q (q (w 0x23b62598bc11071 0xd641ad83f305bd 0x2692535cb5f130b 0x181c57249a5814e) (w 0x258c1cb8323108e 0x21143fe80970576 0x1eec2e4820b060a 0x27ea553cb271092)) (q (w 0x237c3f68341012e 0x1c04383870f0d52 0x183415d856d1316 0x16a4067884707ca) (w 0x82c3ae880d04b6 0x2c9c42487bb0e82 0x20bc1bd8305108a 0x1ff23aecaa7075a))) (q (q (w 0x1d7440a83a90162 0xaec454475d8416 0x12cc3c247ed8b52 0x2fac41c81731153) (w 0xd6c3f680d31782 0x211410587410442 0x1fb6197857f060a 0x1e142e8818f0ded)) (q (w 0xaec44b84bd07aa 0xcbc2d484630aca 0x211410582b30bbe 0x2ac35b857f060a) (w 0x17463f682190166 0x2e6c52981690ac9 0x82c2e8884904de 0x1adc197857f0b52)))) (q (q (q (w 0x17463f680b30156 0x21142e882ab174d 0x5bc60b45d1860a 0x63c03981bc954f) (w 0x1d0439f8aa70f0a 0x2b960ad87fb0fae 0x13440b5818f1151 0x20bc47284690aca)) (q (w 0x132458b44d195ca 0x285c2b282f1079e 0x29e4268883908c6 0x8643dd88470ba2) (w 0x16a418288450416 0xcbc2bf875d0ece 0x2cc05586b7012e 0x210a06ac0d50fda))) (q (q (w 0xf54213894b0972 0x5a43c288490aca 0x9bc406827f04fa 0x23c42e2825b04da) (w 0x211c11e823f06e6 0x2ac35b80d50f76 0x82c3a087ed0166 0x15fc2d48305108a)) (q (w 0x25c48b40d5865e 0x237c162883901c6 0x2dc18288450962 0x190c36683790862) (w 0x22b4386870b0802 0x15fc2d485c51316 0x51415d837b065e 0x184c2b4875d0ece))))) (q (q (q (q (w 0x20bc1f58305108a 0x1eec42380d5074a 0xb163ae886301ab 0x100415d8b090d6d) (w 0x96c40689ad0096 0x12c1f643d58e82 0x8f44eb81930d6e 0xfb62d4820b14a6)) (q (w 0xfb413783d51091 0x25e44ef85390e26 0x21143ae87670736 0x35440a83ef060a) (w 0x20bc13a884287ab 0x181c30986111092 0xc14422874107aa 0x20bc13b884287ab))) (q (q (w 0x181430986110bf6 0x2cf213bc5a90e82 0x9dc4bc89df0a72 0x294c0d0806b03ca) (w 0x9244cd884904de 0x211c1f783d50f0a 0x15b42d482c50432 0x1d9c06a88150736)) (q (w 0x25c18288450eba 0x23b43c242778f76 0x275c0b186b702f2 0x88418288450b52) (w 0x1f22162c2770416 0x5ec60088390552 0x1c043c285430d16 0x26d412489791482)))) (q (q (q (w 0x212403b899b0c0e 0xb1412d826f101a 0x8843dd884707de 0x1f5c3a0873f04ee) (w 0xe6c2b6820b0ff6 0x1d743b380d5102a 0x1b6213bc305108a 0x12fc0e384f905c2)) (q (w 0x94c12a85e30a86 0x1a2c38786a904b2 0x12ac3808707020e 0x22406988f7012a) (w 0x1cfc0b981790d6e 0xe6c2b6820b0fae 0x1d743b380d5102a 0x255c12d86df0a9a))) (q (q (w 0x212430387bb0b8a 0x211c182884504de 0x1b7c4548277043e 0x87e13b8305108a) (w 0xc1442284b30dbd 0x1a2c3e4425584ee 0x150c38082a902b6 0x25e44478a4107aa)) (q (w 0x87c12a87850142 0x1eec42480770c0e 0x1cfc12d826f101a 0xe6c3fd87d70e82) (w 0x1d743b380d5102a 0x211c36f8305108a 0xf543dd421f84ee 0x20543ae87670142)))))) (q (q (q (q (q (w 0x87c2ee884701aa 0x187c2fd42558b52 0x266c25588491086 0xe6c0d081e507de) (w 0x1b7c2a480d5102a 0x87c5298277108e 0x9543c282490b52 0x1d743b38305108a)) (q (w 0x4fc0b78c1484b3 0x212442187f913c2 0x2841f7899b0956 0x1fec3eb87410e7e) (w 0x272406a88150736 0xc1442282490416 0x9643dd815b0ece 0x1b7c12a875d0f0a))) (q (q (w 0x86c13b8847043e 0x5ec46f40d584ee 0x22042ea84dd1072 0x3545b085ad0de6) (w 0x171418288450ad2 0x30342718876843f 0x24b421e8b1702aa 0x8f40d081db0a0e)) (q (w 0x9d4530816314a6 0x20bc42185a304de 0x181c30986111092 0x82c3a0821f0c0a) (w 0x87e06a8305108a 0x68411085491471 0x24b212ac00f0122 0x1c40ed80d902aa)))) (q (q (q (w 0x113c1a880b484b3 0x152428e822108a2 0x107406583c70bfe 0x1c14487f903fe) (w 0x95412c81a10fea 0x9bc13a8a53047a 0x212441788430b46 0x181430386130c22)) (q (w 0xc14422820b0e82 0x246c41c425581aa 0x15a42ea84d509ba 0x205213ac305108a) (w 0x82c35b888f17ee 0x2ac110427784aa 0x223c40a857f0553 0x9de12a820b04ee))) (q (q (w 0x9d613b825504e9 0x9542d686f31102 0x15a406a8b61043e 0x87e2e28305108a) (w 0x20e213ac5c504e9 0xecc448427791ea 0x223c4c58815105e 0x137441c86df1782)) (q (w 0x1d9c2eb85d507ba 0xc1442285690492 0x9da162c2750b8a 0x9d4162878502f6) (w 0x171418288450ad2 0x21140bd8ba884eb 0xc1442288df060a 0xb161f78bbe84ef))))) (q (q (q (q (w 0x88404b80b1102a 0x92425987670dbe 0x35441188450416 0x63c58842e1860a) (w 0x2ac05980b10d6e 0x245c04b82c5102a 0xc1442288390dbe 0x1e1425880d51046)) (q (w 0x1c1c354827705c2 0x87c182884504ea 0x964355876684eb 0x58c3c281a10492) (w 0x9bc57f823d14a6 0x212441788430b46 0x181c309861104aa 0x2114105821f04ea))) (q (q (w 0x21141c580d5060a 0x211c06a8823060a 0xf9c4b640d58f76 0x6140e4815e843f) (w 0x264317425588ae 0x246444a858084b3 0x87a13ac42b1046 0x1b3407583470586)) (q (w 0x1bcc37c864310e2 0x16240508be50df6 0x9de123839b0ada 0x266a161c1430239) (w 0x184c13b42e187de 0x15c413a8abf108a 0x1e1213ac1451072 0x9de06f8243151e)))) (q (q (q (w 0x18944a388690b71 0x9dc4ac8274860b 0x96213ac3050f0a 0x2ec55381490082) (w 0x21ec12a8643045a 0x5bc2ed87010e1a 0x1714102856f09ba 0x28ba020c3eb028a)) (q (w 0x20e44a480e50c16 0x243405e83890082 0x9d440a88c11046 0x18943fd87d70e7e) (w 0x1e84182878504ee 0x19e405088148083 0x252455080e50762 0x25c483414984ee))) (q (q (w 0x155c2aa80e50cf2 0x2a7440a86230762 0x11c0a4883909ba 0x25dc53780bd126e) (w 0xc143c28041105e 0x3543d0857904ee 0x1063dd88470b8a 0x52602084b11089)) (q (w 0x134c47381e10bfd 0x154c2a884e109fa 0xccc52d8a6b130a 0x8545e0817702fe) (w 0x78631487411476 0x2c5c59d827b1681 0xfd41f98433087e 0x105458b42558c52))))))) (q (q (q (q (q (q (w 0x26f443e84e309c2 0x18a43a0827d1012 0x10ec20e8af684b3 0x147422742758c52) (w 0x17fc28187f50512 0x95413ac25904ea 0x28440a81e104ab 0x20e43148741012e)) (q (w 0x95213bc1490dbe 0x9a212ac6290e82 0x112c2ff82830a2e 0x2c5a134c629089a) (w 0x1fe421e84e309c2 0x9641348415083a 0x138423d42598e82 0x118c12c835511ca))) (q (q (w 0x86405980ab0d6e 0x23aa0f0c25503c2 0x208c1918639088a 0x138c54e897b1736) (w 0x9561f7874109aa 0xc7440489d50511 0x2c0a134c62908a2 0x9a420e88e70ff2)) (q (w 0x1d0412c880504aa 0x154c59b42558c52 0x11cc0bf8b3284b3 0xa2428c825908ea) (w 0x95422184330c52 0x205402088450736 0x20e413b86df03c2 0x211c3dd85c50292)))) (q (q (q (w 0xc8c43d887284b3 0x13542ed897b0e02 0xd441182bb0a5a 0x96412d827b0be6) (w 0x1e841238589040a 0x177c314856901aa 0x95421f843307de 0x205402088450736)) (q (w 0x20e413b86df03c2 0x1eec2e2882f0292 0x2e6c31c4259908e 0x9ec01a89bf1046) (w 0x10cc12c85ff04b6 0x18a406a87a1048e 0x21141cd82550bbe 0x1b7c0f088150082))) (q (q (w 0x20bc0a4883904ee 0x9d442387bb0b8a 0x78440a839b04aa 0x211c2e2874104ee) (w 0x18a402088450f76 0x20bc0a486df1072 0x2ec2e08656806b 0x21ec387888105a2)) (q (w 0xfc41f186f10de6 0x1714102899b0b5a 0x9842b482470b12 0xd442483a30c0e) (w 0x1eec06a87a10fae 0x1044228511108e 0xfac1d082a0806b 0x16241238569006a))))) (q (q (q (q (w 0x3543d08041108a 0xd63dd88470b8a 0x1d409f8bad124d 0x187c44589450512) (w 0x18da020c1fb0dd2 0xc343718431028e 0x178c0e5840309f2 0x101c495898f03aa)) (q (w 0x1e14020884904c2 0x1d0439f85ad048a 0x171410287fb0fae 0x1a2c2c483eb0a22) (w 0x1c1c45287010e1e 0x184c4c5870b0d9a 0x3543d0839d0ad2 0x211c01a87670f76))) (q (q (w 0x208c3e2895a8083 0xaf445988488293 0x5242dc83b5102a 0x10442285790c4a) (w 0x10601a8767108e 0xd43b381df1089 0xb8a0f0c041105e 0x18dc384829d0616)) (q (w 0x1b6c37189b50c5a 0x13e41f8805b09be 0x7540e5810b0d32 0x178c4958c0104a6) (w 0x135446942558b8a 0x1a2c38085d511be 0x102420584ed04aa 0x1f5c39f89ad0bc6)))) (q (q (q (w 0x15a428885c50ff6 0x2bec5dd42558c0e 0x237c48d80b10766 0x175c26a881507ba) (w 0x1c4c44085d5111e 0x1714102874104aa 0x162431480350ece 0x20e430382610ad2)) (q (w 0x784020882f0962 0x3543d087bb108e 0x1d0437488de84ab 0x96631481550512) (w 0x212412c81fb11bd 0x20bc01a876704aa 0x1b7a12ac1e10082 0x9560f082550962))) (q (q (w 0x1a3212cc41904d1 0x26b42f181cb021a 0x24ac60d81d504a6 0x9a62e2868b0e1e) (w 0x205436f83dd14f9 0x1c0444788f70bae 0x2124130860704d2 0x95441183ad04b2)) (q (w 0x5540f085890ad2 0xd43b38041105e 0x1e8410287410a22 0x1eec42385c501aa) (w 0x191400d81d2806b 0x1641f881ef0622 0x72c31a86730c96 0x75435d86bf0d8a)))))) (q (q (q (q (q (w 0x19b4206892b1802 0x42c086868b0e1e 0x1c04386870b0212 0x81454989111126) (w 0x182413084db0b8a 0x15a44bb88448037 0x1f5c39f801b0ace 0xaec52a40418ff6)) (q (w 0xa2a0f0c571102a 0xe4421881470226 0x1cfc0f08a8d102a 0x1c1c35483eb0ff6) (w 0x210c570870b0d9a 0x78425b884483c3 0x72c0868401061a 0x754129898f0bc6))) (q (q (w 0x1a2c38784071256 0x18240208ae10e02 0x1f5c39f8b6d04c2 0x171406a87a1040a) (w 0x211c01a88430f76 0x12dc42140419046 0x28d440a41e1806a 0x25dc0a488c10ece)) (q (w 0x78442285790c36 0x1eec41180411092 0x10601a8843108e 0x211c01a8c291085) (w 0x91c1c789428293 0x7862ca85690c22 0x1f1c1bd8a9d1029 0x20bc31080e5156a)))) (q (q (q (w 0x78442285df0292 0xd442184db0082 0x1e8442387bb0b8a 0x2acc422414981aa) (w 0x205406a87a103c2 0x136c0208767153a 0x1eec2e280351086 0x51446141e1908e)) (q (w 0x78441783eb080a 0x98402085950b8a 0x182406a87a10f76 0x211c3b381491092) (w 0x1d9c49b80351086 0x8aa0a4c04106be 0x21120f0c785048a 0x52402081df0716))) (q (q (w 0x1a6c151845c83df 0x24ac60081cb0002 0x102408580a50d16 0x2444449897b0e02) (w 0xc9444786eb16d6 0x171410283ef0ae2 0x1824130859509b6 0x21ec0bd81e084ab)) (q (w 0x2a4c41c87011476 0x211405b85690956 0x2c41d981df01fe 0x5540f78255102a) (w 0x1fec3eb87410e7e 0xd442184db040a 0x5240208595108e 0x3543d087bb04c2))))) (q (q (q (q (w 0x2b844878b4c8293 0x1e841308149105e 0x210c42387bb01aa 0x2112020c041006a) (w 0xd442184b7155e 0x10a01ac0411092 0x42c04740418286 0x1ac03881588087)) (q (w 0x3562e488be811f 0x23520a1c20f11b5 0x52610780ab020e 0xd620acc6131225) (w 0x2bba0efc32f0752 0x20245c541e1809a 0x170c5fc41ef8b42 0x9661d7896284ab))) (q (q (w 0x3ce5c380f311c5 0x8f213ac3e511e5 0xd8c5a680b704b6 0x9de20286af0e1e) (w 0x2212145c32f1575 0x79c28742d187de 0xc2e2548786860b 0x1c8c0018a1d15e9)) (q (w 0x129c46787208623 0x169c01a803b006e 0x1c8c188859d0e92 0xe3e2b4874a86a3) (w 0xd424f83510e89 0xc442ce87490b4e 0x2c45d843118e46 0x1cf4255874486a3)))) (q (q (q (w 0xf5606a8992878f 0xe5c36e43ed8e9e 0xd4400680030016 0x1c3c1ea435186f6) (w 0xe8c5ff43d58de2 0x77a1a8c00d06a2 0x262c3a541df8162 0x34001800b0f5a)) (q (w 0x2204001800b0dae 0x101e2d6800d0de6 0x6fc0fd86a1078d 0xec01b800b0382) (w 0xf1e18882450e42 0x16241c78351080d 0x16b2203c3c70622 0xe3c1888589078e))) (q (q (w 0x2b043a543c786a2 0x2c1e386f30f5a 0xf1a204c00d0006 0x1684200874f07aa) (w 0xcbc1d28ac506e2 0xc442c4803d0072 0x1b420488d7080e 0xfb201cc06700de)) (q (w 0x1bc03683110b12 0xf1c378870f00ce 0xfb60aa8c0a87ab 0x1cf40208b510e41) (w 0x288426e832b0e8a 0x75c2ea87ad0176 0x216c2a1853d045a 0x2c1ea85df06c6)))))))))) (q (q (q (w 0xec394802f0006 0x10ac1a8838f0b12 0x190c37886af10f6 0xf1c37988810df6) (w 0xfb45ff80bd048e 0x1bc036840911ae 0x3401b840700ce 0xbe01c87350622)) (q (w 0x175c20783f1059d 0x171405d85c1114e 0xc00587ad1242 0xc44394872d001a) (w 0x2ee08b80e88083 0xe3c2c48041005d 0x2204378887b0856 0x2f412383c70de6))) (w 0x102446b83ed17fe 0x101c033806f00da 0x1cd4188800d006e 0x17c74b0072)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(13,1416267480898621015864248788075209824236134406),(14,130868728892618215167950853),(18,529893349174646373061598748805),(19,73752887702699021316554893),(23,9060745337),(26,1884262),(33,15237393443291700338707),(36,7969714099905478402181),(37,92919739588741),(40,83572548509828),(41,92368641532036),(42,92369178402948),(50,14942214005766452543494),(57,97318121750662),(58,95668115996806),(61,1932097569677254664),(63,92919873962129),(66,9445818464107209826449),(71,123157047681176),(77,9187519006129589092484),(81,12544200349672429264901),(87,72543408219520413025321072),(92,15237474508083852247075),(93,693274532771998166369207230472),(95,10256632915856673923090),(96,10256777031044749778962),(97,212949262803023434589264822288),(98,5903674260050381267080),(106,115457138711701986000461879),(107,819742003801809042),(108,963857191877664914),(109,963870386419859607),(110,963870386419851410),(114,16712130686),(115,2353009604511033763333740687441928),(120,53198971810228306418278551),(121,8006711179641292529798),(123,10805747849),(128,65289890285392777876488328),(141,1279069028584996884),(144,106390194929469984315006999),(145,115457138711704186634117151),(146,1744450650320982405170890815881220),(149,37783433413511579448287288),(160,10478164997470417002516),(161,117108324352147),(164,117108055891995),(172,113643639274794002418409528),(174,77380661420849020523757727),(175,124825206662251983023669283),(177,1107989974220054691),(178,100067035119783),(197,10847144907794660253730),(207,819750800968704162),(208,1035923583082487970),(209,1035927981531652258),(226,589406613808621345643085979123021953564727),(234,7748657933629921570927372143050799),(236,4259616578595181719771503529482617724162637890),(238,633902076091224272377705414861),(239,1098999269787607193),(240,1031421083033739397),(245,11068532865424234455076),(246,1351139264590807057),(247,77380661420831975073251462),(254,9445818464106739736721),(256,1080961229026295967),(259,15237582615369187237947),(264,1040449173949014168),(271,106390194929467785090826265),(275,68626081009277671343630070274090000409),(279,125358553669749),(284,104465886920854),(288,8523220018103743357062),(298,4722929482856751865876),(300,9187446938089251332249),(305,136904567349401),(307,2039866),(308,4605278129172467225694117970118960581892857906),(314,114852675792886372848279611),(315,562187347626382430314834916765587714269266),(325,628948804075755389299491250324),(328,887298196832829572),(329,109412279795844),(330,950348591616016516),(331,1022406185653944452),(336,2535603294400404433195299049766968),(340,1098995419013480595),(344,116561924366468),(345,125358017388676),(348,1753287),(349,1884359),(350,572025878663061589),(353,10478164978777981067276),(354,12544348986602209058836),(360,14020592917858611003477),(363,1724949034416611425),(364,986377388634980484),(365,1058434982672908420),(367,1053968221517553861),(368,4686036011202007179320),(369,128452353245149422426816524),(372,1153054011731583152),(375,136904701550745),(383,106390195001530327400906769),(384,103065649051647038205034588),(385,633902378359595152490049437830),(386,1144045712696983743),(389,131952670539879),(390,18445188629502782599727253331441336326),(391,562182363670514574475410150727000133140535),(395,6308146337773475200461389282394134),(399,123159329734800),(400,131955422757008),(406,14757800630218742456338),(415,12544200349672429617172),(417,17181909175),(418,1107986125325230224),(419,12544330959009425686548),(436,14967054535),(440,999917878962077846),(443,1022576255735541137062188507186),(482,69219342060618477204553852),(484,4722929482856751865924),(495,102762974739760578751537172),(496,15827869416879370706970),(508,15034196180),(511,127006882062499),(518,12913153249393756520478),(520,12913288357382577635358),(528,1531292598621872153),(530,1008928926708973726),(532,1144036915530088606),(556,255045572327589054522597621764),(557,314468810091802614296410963974),(560,1099010816002007204),(571,129757741613220),(574,113945981428162206223736900),(583,130857387475110),(585,62870636635070970534658181),(608,1878069769929400345),(609,1052287421288837999716224221243),(615,77380144848958513820860587),(626,16108069092),(629,136904701305001),(631,1107989974220136617),(633,1107989974220005529),(636,13503521126143666995246),(645,1080995317913796785),(646,1144046262788374702),(647,1144045712696983726),(649,9445881521099398504607),(653,9076798001593970114583),(663,12544321954009999704149),(669,16711852231),(674,134698496884836),(687,73752998414692509659340934),(697,1042378157802076468892043608100),(732,17181909208),(733,958522),(736,1711438235534524523),(739,115457138711701986202050622),(741,9445881516150924820670),(748,1711438235534458972),(752,64685353525544478472675368),(755,14093889002892771967038),(756,14020102026598940573804),(767,1153061708313116862),(768,62870636635070971071570060),(769,1148548761561784510),(789,14499438098204019703812),(790,14647012050793696116740),(792,14794586003383372529668),(793,129659803073003585993244677),(794,15089733908562725355524),(795,15089787958356128956422),(797,2892119),(798,14610172612439680614406),(799,2596457951153752788642407362625561),(800,14351918195407746891782),(801,3547417),(802,129661279064764051601522700),(803,14462598659850004201478),(804,529870376669163829950157144080),(805,14794640053176776130566),(806,1108018015256764582),(807,114856106900799831187292268),(808,3514711),(809,3416379),(810,3186967),(811,285858029665089361087431941435569057001801773109231646),(812,3252503),(814,3350807),(817,115153431089379335219609608),(818,106390195001530327400448025),(819,1121480427371659326),(820,3547421),(821,10662569380665836568582),(822,3547437),(825,14499618272979467206722),(828,2576083914944398493133443833167880),(830,3449143),(832,3547447),(836,3350841),(837,3383611),(840,3547451),(841,89070240825423),(842,3318111),(844,277332120402588647808542720046),(845,2150158270771006118228631549427716),(846,15053106174029839581250),(847,1153058409308151977),(848,125905155538984),(849,1144003375592931454),(851,38690238400123704951062553),(852,3449173),(853,9076834012795984093331),(855,3383639),(857,12987079847173117673559),(858,1026909785281298532),(860,1053962173935091798),(864,819744202422255670),(865,1116981777828708472),(869,9003002020299303198868),(870,3514721),(871,729666712316706840),(872,89070240825468),(873,2150187987981889525463080228667396),(874,3449189),(875,1008895386771816544),(878,954852191243370580),(882,2596457951153642117196159946194992),(883,38388007003777838399291448),(884,77077913367009066889715846),(885,2596457951153826611652997247811634),(886,604181237950387018668943917188),(887,1053962173800874068),(890,2596457950851595156754837512323128),(891,75868766168444007664091299),(894,75566940582470409327886514),(895,8191327264458147020934),(897,1148550411634622662),(898,1143997876692525145),(903,3383679),(904,4686036011202611183672),(910,64683508779089959310008409),(914,132502493905060),(915,972864940955304072),(917,415961757322706005379592093700),(919,69823804988465480478376102),(920,1026943871618064480),(921,1031448573710205060),(924,11437553315291949621286),(934,1144042962843959422),(940,140754200338601),(955,9003042556543971393668),(957,74357940935343790536409266),(967,7969817686545936883848),(969,9187514477238241378452),(971,114910307860625),(982,89070240825402),(983,9445881514501657378984),(984,8523427190834367635608),(986,8523220018652425355398),(991,983098),(996,427415755929323171560023963161679183790084),(997,113643749955241951195758647),(998,1117021365079736440),(1000,106393699950458326626271264),(1002,98416089661564),(1004,5152348602686356694237775029387447),(1006,115457138711704185225273406),(1008,2596462902913688506184227795648582),(1010,76775866424605786626605254),(1011,14020088508102336061532),(1012,115154907256795580531720251),(1016,968378385771675814),(1020,132503030710406),(1022,7969961814379671527572),(1024,609123930057148854766536884358),(1028,140200551514246),(1030,105015642554502),(1067,131956832239737),(1068,1008923978503233625),(1070,102762974766782726271574098),(1071,2793783),(1072,1040432131049070728),(1074,115154907229776732419194936),(1075,972894629447147673),(1077,14020102025498824900667),(1078,1099008066954502308),(1079,1067478470845169868),(1080,3416405),(1082,386576056526328996030301003998396661497862),(1083,125355601207443),(1084,9445818463003201536145),(1085,3383607),(1087,1153058410315030681),(1088,3416445),(1089,17181909238),(1091,1085464828318040198),(1092,106390195055573523063570464),(1093,9445818437714434056345),(1094,115457138711701987074203703),(1095,1711438235534270523),(1096,9003002018649833939091),(1099,9076798002144061595846),(1100,113643639274794002418434104),(1101,3449175),(1102,3137879),(1103,38690312124033660141101094),(1104,871548477969045276132028710937),(1105,1108016365720871078),(1106,3449209),(1109,38690238400128652954697753),(1110,2596457951153752739106110466359328),(1111,7932924208295128989830),(1112,140754200461543),(1113,17114800372),(1114,1031443625975373988),(1115,135806061936788),(1116,1711437685778710625),(1117,14020102025498824941627),(1118,2150158270771006118235229424582662),(1121,21270224100671354205007912149505785888),(1122,21270224100671354684636769964616515664),(1123,1153058410180960472),(1124,1153058410180837559),(1125,1153054011731607721),(1126,16442687572),(1127,132502493905032),(1128,756693258352721960),(1130,7859114700806403817619),(1132,930969599633477189228986802232),(1134,1531279404482338836),(1135,15436415097),(1136,100617059377304),(1137,100617059377302),(1140,855784545857069206),(1143,1153061709118554295),(1144,1107986124989816982),(1145,14020102025498824769595),(1147,1711438235668815973),(1148,136905708314840),(1149,930969599633477189229657653273),(1150,1148518522240098457),(1151,1099008066954502340),(1152,1085463728806477960),(1153,136905573990583),(1154,4990007617582793537179848369430674),(1156,96768365977736),(1157,132502493880456),(1159,3137917),(1160,314474553190503138224532578359),(1161,113643749955258444675719224),(1162,140200014921878),(1163,1099004215442088084),(1165,15839568035),(1166,118210252169363),(1167,132502493888648),(1168,11437553315291949621270),(1169,3121493),(1170,131403384955016),(1172,14093889002891697963059),(1173,11585127269531094761514),(1175,1076457628526428294),(1176,1148550411634622630),(1177,12618036865013412978713),(1178,15436415077),(1180,3121463),(1181,6288116475492480264428802510569513),(1182,1108018015256764614),(1183,1031448573777354885),(1184,8486533698287962366085),(1186,1153025969554137233),(1187,136905708437745),(1190,9408938480160462266546),(1191,9003042556541085728901),(1192,3514649),(1193,96768366002309),(1194,1153054011597389993),(1198,9187478466035421749398),(1199,69520503464754271030100101),(1200,1531279405153427476),(1202,1144050657008795767),(1203,118209782268051),(1204,9408970009754893353000),(1205,1040435979809603753),(1206,106390194929469984315408409),(1207,93694961032856553415655449),(1208,9076761955202013356184),(1209,9076653868811560362131),(1210,4686036011202611159096),(1212,38690238310050062934695961),(1213,309521886043754414385807376404),(1214,12544339963460102823956),(1215,102763306790159455309414420),(1216,1130507972357013670),(1217,972894630655066260),(1219,57430728741759515966472329),(1220,316950433490448332410413842464),(1221,14020102025498824810555),(1222,693273021577830176428195479560),(1223,115457101809206639528230974),(1224,1144045712361414830),(1226,1153054008510062752),(1227,1148550411634647238),(1228,2596457951153937301134534364561464),(1229,4686036011202275639352),(1230,131956697178221),(1231,103367511405016791560798230),(1232,819750800968704165),(1233,115461234177122225445879926),(1234,824246703007883400),(1235,9003042556540749947013),(1236,16442654820),(1237,141303955308640),(1238,115457138711705835902058558),(1239,1144046261780881533),(1240,1153058409308528856),(1241,954846692007223385),(1242,14020102026598940573788),(1243,1153061708111863998),(1244,1148550411970207920),(1245,75566940623001156505100451),(1247,9445818464106203160752),(1248,9445881518900375281854),(1249,316950433490340241070950596628),(1250,1040435979809587369),(1251,1144046255405506681),(1252,968378385771675807),(1253,963853891261898837),(1254,547234787033035532597908938897),(1255,3137913),(1256,8080475629690918437011),(1257,66195256380948201331654803),(1259,1108003718585311379),(1260,1008923425392205920),(1261,131956697145385),(1262,761199607497760901),(1263,126035239624308497970798612),(1264,1148550408412987552),(1265,140754200355045),(1266,136901949841558),(1267,136905708183705),(1268,140754200338648),(1269,76775977105068579482140870),(1270,1053962173263822902),(1271,963857191877664917),(1272,16577233044),(1273,140754200461495),(1274,1107986125593821343),(1275,9224362949183414198299),(1276,115457138711701986201788447),(1277,761192459732680849),(1278,972865490711134341),(1279,1053962173263708200),(1280,562187348600056933836191753496553333391415),(1281,93696215524046855152787481),(1282,15237830329843179225155),(1283,1720445434923499599),(1284,75566940483363176556175494),(1285,126459139850336),(1286,118479416146543790589607942),(1287,84628054252205135909519377),(1288,128657491853436),(1289,17114259622),(1290,14462751817976563679278),(1292,7969750132551123648656),(1293,564532698138107373520033136656),(1294,12013568054),(1295,12987084341976316444751),(1297,100066363891861),(1298,130857387352227),(1299,9445881518900375281886),(1300,115154464377298079441371204),(1301,14056833363716612849684),(1302,9224480056518695936147),(1304,14056981996249016868889),(1305,136351455412344),(1306,4612194978517299453977),(1307,134152700854420),(1309,8449581680387482091654),(1310,74357461319984127709348005),(1311,75264155684695099590377634),(1312,38690238310050061995171865),(1313,115457138711704186097770583),(1314,1724948484660822113),(1315,887309743919513732),(1316,1031447471044313184),(1317,123159664336921),(1318,604183656060523896177241505996),(1319,972894631594631315),(1320,140754200477912),(1321,135252682399910),(1323,1099004218327990441),(1324,12214820918),(1325,66498890031626627358703748),(1326,1108012517295702182),(1327,127005875265686),(1329,11437553315291882373142),(1330,4686036000207494897726),(1331,9003074083391570346188),(1332,7010586999660775391376),(1334,7969952822023823892628),(1336,963875335832797335),(1337,2596462901704283039684189049249817),(1338,4949472509238812141884188002558100),(1339,9408938485109069856946),(1341,9003042556543971721325),(1343,17181909207),(1344,1085497817693896828),(1345,609131789255712101706524459157),(1346,761199607497818261),(1347,21270183535851542844599138460688384080),(1348,7768479826516238589879679764324437),(1349,17114800369),(1350,16711868629),(1351,136905372278936),(1352,16712081623),(1354,140754200477925),(1355,140754200338615),(1356,77380661425348220158402719),(1357,1153058408100192409),(1358,37783433354948290946965529),(1359,140204444393625),(1361,136904701681880),(1362,140754200223897),(1363,170157966931502886444376188834144990691334),(1364,1144012722515509374),(1365,1031449121452834983),(1366,316951037030890310756991287321),(1367,2089209),(1368,140204444647665),(1370,17114800344),(1371,604187585586005030628732084429),(1372,628947897897692317117173514372),(1374,860287595661549730),(1375,136905372770519),(1377,1157562007659872340),(1379,141303955193952),(1380,141303955308656),(1381,116561924366485),(1382,14020552387111433437276),(1383,8818336396986192953488),(1384,1148555360443703471),(1385,140749300031521),(1386,316950433490380778416003285017),(1387,2576106208746360393272029276889094),(1388,37783433323423093555372057),(1389,140754200207513),(1390,1080981019430133872),(1391,1157562007794090070),(1393,141303955292272),(1395,38690238463174099734249497),(1396,115457138711690440658608183),(1397,1144007225158811774),(1398,9445818447612454936752),(1400,1040432131183288470),(1401,1121526065091354788),(1404,950352441181880454),(1405,959382730449256582),(1406,16711131259),(1408,563012083076833305),(1410,115457101809206640400670814),(1411,1116993324915392632),(1412,999917328065290387),(1413,1108016365720379555),(1414,9003042532351829778565),(1415,131407545991345),(1416,761199607497818244),(1417,75566940623002805772632227),(1418,1040457421293019305),(1420,1148555360108077239),(1421,1117008714118381652),(1422,131955422699664),(1423,136901479923860),(1424,1053965472738410592),(1425,534854781218009700555769921681),(1426,16711876791),(1427,140202162446489),(1428,1098976176955883653),(1429,1098976176955924613),(1430,74961333771843249795793016),(1431,7969714099905545527432),(1432,1112515016270315652),(1434,1153061708313092311),(1436,6715371514091954159641),(1439,102763306790159455309299732),(1441,8412670129459619012692),(1442,17181909223),(1443,136903761911961),(1444,16107995177),(1445,2580791),(1446,14093884498192760496190),(1447,1153058410180829337),(1448,132506520461478),(1449,316950433490340241071084838932),(1450,75566940623001156840734867),(1451,136905372770487),(1452,73753109104167449840492708),(1453,1098976176620380293),(1454,16107995257),(1457,1144050660230021239),(1458,9076870067985174937766),(1459,74961333771843249326030968),(1460,9445881518898898723006),(1461,2596462903820604222816884802338884),(1463,77076953924640905016508550),(1464,16644882473),(1465,1153054011731837073),(1466,72846303851795112734556294),(1467,1053967671761666148),(1468,534855083154316699033710788742),(1469,1053962173263577112),(1470,9150616477794412150904),(1471,999917878961954963),(1472,9150670558377631498360),(1473,604183655912936430038829662345),(1474,73752887684684622807072905),(1475,95668317397126),(1476,74961924067653606957940856),(1478,9003042556540750045317),(1479,1085497817693896837),(1480,9003042556543971393685),(1481,1116985627394588792),(1482,92370050998409),(1483,1116981778298609784),(1484,8523418172087891804294),(1486,114854151545928017572012072),(1487,92919806705788),(1488,8006850782430895980628),(1489,1117018066141511797),(1490,15301812341),(1493,1008899236337696864),(1495,74961924184764791938818168),(1497,8892091843135098912902),(1498,134151425695891),(1499,125358553636981),(1500,73752887684684622807212180),(1501,73752592536779443454361734),(1502,75264155698213596127740072),(1503,12544330956260780974100),(1505,1117018612743422072),(1506,93696436957031684236566569),(1507,75264155698214696578891944),(1508,316950433490380775666821537828),(1509,1121522212639391896),(1510,1144003376062832766),(1511,1099004215106412677),(1512,118210252169369),(1513,135801967935590),(1514,1116983427096051752),(1515,954846694020915332),(1516,1080989815724458096),(1517,16644374631),(1518,959355791273533464),(1519,7969754636150751002769),(1520,824255500174786723),(1521,136905574113496),(1522,930969599633477189228852346905),(1523,4949472509238775234862699766775945),(1524,1121522215793533076),(1525,887299847174111366),(1527,126458870366249),(1528,9445818459157528420528),(1529,75264081839163762386681990),(1530,117109935079572),(1533,1117009816449097848),(1534,616563358463458145304990384262),(1536,1414200106143932451),(1537,38690238463179047670816793),(1538,564565341644165324059919712296),(1539,1117015858863579161),(1540,125905893925000),(1543,1098978925734953093),(1544,1031440324218732678),(1545,15906668763),(1548,140754200207543),(1549,7748657933629921570927372143050783),(1550,846789374619841371450957676566),(1551,1711438235534499932),(1552,591806976082720025985688862853),(1554,9482747918920918425685),(1555,9003042548844168765572),(1556,68727060832281),(1557,115464000905005953584685087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2445857,get4 s2445857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2445857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd201cc4e10a45 0x13fc2474041894a 0x1a8c01e803b0082 0x34001800b0c0e) (w 0xbc3a586110e8a 0xec01b88ce8007 0x362cc8a5c8017 0x12a425a87410e7a)) (q (w 0xc3a4803d0076 0xfac543402f8e42 0xf9426d8a86806f 0x128401a40418ae2) (w 0x1b6256873c80cf 0x1d2401e803b0019 0xe03680670006 0xd2006c9e30069))) (q (q (w 0x11fc15d403b90c2 0x19e23f850e807b 0xd2036c45f0069 0x13fc01a406f88ca) (w 0x75e23f8856822f 0xd215dc48b0069 0x123401a42cf8922 0xcae24780348623)) (q (w 0x68a1a8c4950069 0x11fc0d041a388fe 0xd8e2d380348343 0xd21c7c47f0dd1) (w 0x169401a43c78b32 0xfb62cf803487ab 0xd20cbc1970069 0x13ec01a440788ce)))) (q (q (q (w 0x102e28280348813 0xd2207c5090069 0x66c01a44278a02 0x6460c880348337) (w 0xd221ec4890069 0x67401a4195832a 0x6660cc8034833b 0xd2222c9b10069)) (q (w 0x11fc46f445d8e06 0x1196512803488bf 0xd2233caf30069 0x11fc3c9447b9372) (w 0x122e3da80348913 0xd2246ca3f0069 0x11fc0ee448f932e 0x1246551803483bb))) (q (q (w 0xd224ac5130069 0x21b401a44d19162 0x13fe326803489f7 0xd2280c7e50069) (w 0x13ac01a45058b96 0x141e23f893a89d7 0xd204dc09b0069 0x2d1401a450994ba)) (q (w 0x144e3d780348a1f 0xd228ec69f0069 0xbbc01a454d8e5e 0x16065b2803485df) (w 0xd21ffc3ff0069 0x2e2401a45999632 0x169647f80348b3f 0x2d8a2d3c9b70069))))) (q (q (q (q (w 0x2dd401a45c388fe 0x174623f89348b97 0xd22eac47f1415 0x228c01a45dd8f62) (w 0x84610880348c47 0xd2120c2410069 0x297c01a462f975e 0x19365de80348c73)) (q (w 0xd2346c9eb0069 0x28f401a469f978e 0x1b165cc80348d6f 0x250236cc47f16e1) (w 0x11fc14546df88fe 0x1ba658a80348517 0xd237ccbe30069 0x2bc401a470392d6))) (q (q (w 0x1c8e58580348e43 0xd2113c2270069 0x24f401a4729918e 0x157e2af80348e5b) (w 0x2fba397ca010069 0x11fc4af473588fe 0x1cfe49880348e7b 0xd23a0c9c50069)) (q (w 0x11fc355403594ee 0x142e23f850a8d57 0x1d12182c47f0609 0xe01780030016) (w 0x2e29f854312f5 0x17fa017c97d0bb5 0xdd223fc50304e2 0x65c1674375920a)))) (q (q (q (w 0x1894280453f86c6 0xc601881248e8b 0xcaa092cb43102d 0x1b423c47498322) (w 0x1bd23a7c5750e97 0x15b430983e50726 0x1d760ed819e8deb 0xe3a03ac00300e9)) (q (w 0xc3fc438f8006 0x1e16001892e8ecf 0x20223c9c0031001 0xc40647a18006) (w 0x1bfe00186fe8f5f 0xb6a14ac0030529 0xc16c42db8006 0xa5e001829685b3))) (q (q (w 0x28ea148c0030521 0xc44347b18006 0x122e001848a8f6b 0xc0a3ddc003148d) (w 0xc45743038006 0x1f1e0018a5a8f8b 0x2ae23ebc00315f1 0xc03947e58006)) (q (w 0x1fb60018a0880e7 0x2de22e5c0030b95 0xc5c347f58006 0x1fee0018b6e8ff3) (w 0x1b12120c0030481 0xc37646c58006 0x20060018bb28ddb 0x2eea402c00315f5)))))) (q (q (q (q (q (w 0xc2af48098006 0x20360018bfc8abf 0x2faa40ac00317e5 0xc18748238006) (w 0x20be0018c10861f 0x3ca0f7c00303dd 0x199c3b440038006 0xf542b240f39096)) (q (w 0x15d423c4839865e 0x2b8c4bf8ac69087 0x20e0418074908b 0x1f6414589e71505) (w 0xa2e2cd83a7065e 0x2f2c0c18aad0f79 0x1e8c41287690616 0x3cc13087bc8fb3))) (q (q (w 0x2b1c3ec80df108f 0x18142d5833b1592 0x203418547d98f46 0x1f663ec859d13ce) (w 0x20ea406c0b101fd 0xd7c3ec88498936 0x1be441285b510af 0x211a42dca8d0aee)) (q (w 0x3942ce87a3017a 0x2a3441285ab10b6 0x215c2754847902e 0x15dc4f98a8d104a) (w 0x209405e88578f46 0x211c1da8769151a 0xa7c31f48478676 0x13661cc85bf09b2)))) (q (q (q (w 0x66c23289a30475 0x218605e892090b7 0x8e2431c0cb00e9 0xa0403988698196) (w 0x21b63d782888503 0x1d063a0804f0f5d 0x40a439c2b9059d 0x30043e4487d809e)) (q (w 0x1e840ae8074910b 0x1e8608b85f882bb 0x1b5a443c20b179d 0xa2a449c20d041e) (w 0x1f62145c491007a 0x12442dc86250942 0x1e02145cab50516 0x128456347358e6a))) (q (q (w 0x8823ecc7350eb2 0x1d3c106889586a6 0xae42bc86b7091a 0x228e03683c7074e) (w 0xf1c2f684cd0e89 0xccc41788b4914f 0x224c49f88a29153 0x229c45485650416)) (q (w 0xf1c03682bb001a 0xa2c1d382b90fb2 0x12b4563428b8af2 0xa2c41687d98a1e) (w 0x229e2bc86f89147 0x228a457c59d12e1 0xa2e145882d0936 0x251c41889af09b1))))) (q (q (q (q (w 0x15c406f83bb0b36 0x136641b8811106a 0x15c41f783010841 0x224c39e88428603) (w 0x228e0bd8561041a 0x26bc00d84db0601 0x1ddc2a989471062 0x1e744518221161a)) (q (w 0x15c439b87cf0fe6 0x22cc41b858b0b7e 0x20d42bc817b04ce 0x2f5a180c28b1022) (w 0x9fc0e1823d003e 0x2a5c1058917050a 0x20b40bd83010b3a 0x1e0406f85790936))) (q (q (w 0xa6431f43018516 0x15c40bd84db0e9e 0x18142bc86f906f6 0x143c4d585bf158e) (w 0xa2c40887810602 0x136441648a3906a 0x1be4287861b1146 0xc0614585790602)) (q (w 0x2b1c26844d9896a 0x22c61218bc49147 0x22d618084a3158d 0x141a45fc4a30601) (w 0x90c102826110be 0x39440f879d0842 0x20c454a8abf16ae 0x37c41a8267117e)))) (q (q (q (w 0x20b4180828b1022 0x1b5a180c8b509b2 0x5fc0bb879d13ae 0xc943a7881f0036) (w 0x29044bc82990a72 0x18144d5827f04ce 0x228c248800d06f6 0x13644168301078e)) (q (w 0x1fcc14588110ae2 0x15e441a87370f9e 0x31c13f89e48517 0x344f38b470c9a) (w 0xa2c3b183c70922 0x5fc36b817b0e6a 0x136624d84d08603 0xc044168579158e))) (q (q (w 0x1cd64d585b28a0f 0x141a451c4971059 0xc06180882d095a 0xae427d8c210575) (w 0x98c36f804d1086 0x12445a3864c8a0f 0x141c25d87808c9b 0x155c2b084ad105a)) (q (w 0x1b5c5ad80ad163e 0x1d8c1808579176a 0x2a542ea45078516 0x155c2838ac709a2) (w 0xc045da86d716b6 0xc0614587630af2 0x2c40038c271145 0x12a43c08bab0442))))))) (q (q (q (q (q (q (w 0x15e4180820d001e 0x242a283c28b0ec6 0x20c456385b901f2 0x1e045d582210a0e) (w 0xa2c3b185790952 0x141e180820d001e 0x5dc04d45d58fb2 0x1c19d85d5105a)) (q (w 0x2042180c5070602 0x141c1e3830113ce 0x13a2145c28b0ec6 0x2a52180c47b05d2) (w 0x26ac54a450781ca 0x45c2fd45d581ca 0x2d1c16746df87da 0x1b439f47d98a96))) (q (q (w 0x228e1748b209087 0x22d62488b470d19 0x118c14b48bf85de 0x173c0fd88a29183) (w 0x45c30286df0b4e 0x1b7e4a682de8b4f 0x2d4a451c6071369 0x1c8439848c787de)) (q (w 0x233e105828b1066 0x1fe43d7898701f9 0x234e10588e313f6 0x233a46bc5c50f6d) (w 0x20b414588330932 0x234c2538780919f 0x8f41b1828b1066 0x216446348db8416)))) (q (q (q (w 0x231e04b80b11022 0x16fc5e8881f11b6 0x82c48a88370c0e 0x236e41a828b1066) (w 0x21d4091866b0295 0x1c3c33485e309ee 0xfbc44787010e1a 0x1b5c408815b0c72)) (q (w 0x1cdc04b80a70162 0x16fc06f87f30f9e 0xa2c41986070b06 0x12f43c04123906a) (w 0x1dc09188d30297 0x236c12d87af0f6e 0x20dc467857d110e 0xa2c419820b122a))) (q (q (w 0x1c1c354885c8247 0xc9426e815b8bb6 0x2164416866b87de 0x15a42bf857d1022) (w 0x20cc09180cf103e 0x278242ec8350516 0x181c41888370ece 0xc944bd89c309b6)) (q (w 0x2c4408885907de 0xa2c419809701da 0x48c067881f0196 0x292439840ed906a) (w 0x217407682211756 0x20cc09180c70416 0x3b641a88d70516 0xf741f781df1021))))) (q (q (q (q (w 0x52c4194123906a 0x12c441947318516 0x15f442cc82d0516 0xa2c252883290bb) (w 0x98400d8268919f 0x1f3c39b82030f6e 0x181c2c485690fe6 0x6e41a828b1066)) (q (w 0x1dda101c3a910cd 0x12c4416817b00da 0x2cac14588330406 0x175c38088cf0036) (w 0x1e742b4835f0246 0x20dc30385bf01da 0x20d4398828b1066 0x16fc463401b90ba))) (q (q (w 0x20d414588330c0e 0x24fc1dc4123903e 0x1584449804d0202 0x20b40bd8bb50442) (w 0x217400d81230962 0xa2c41980ed106e 0x76c4d0401b8e62 0x1b423d84750203)) (q (w 0x2cd415c41239086 0x13842718b210407 0x1b408b845d0246 0x15a446b85da8247) (w 0x9a641a828b1066 0xdda22ec15117bd 0x147c24a4377840a 0x1cf425b88310f6a)))) (q (q (q (w 0x13423c84750386 0x15842ae820d1126 0x3b42be817b0442 0x1cc400d828b1066) (w 0x248c134401b90b2 0x20cc1cb829f067e 0x20441f780970516 0x20d426e801b0162)) (q (w 0xa2c25b883281db 0x15f40588776892b 0x3b441684631492 0x6c05680a70dae) (w 0x3b624a88308037 0x118e2bf89d90441 0x65c381807f0f5d 0x158449f8892892b))) (q (q (w 0x20cc0a5817b08c6 0x882231c8590516 0x1c9228fc20d02e6 0x52c36bc1730322) (w 0x1294076828b1066 0x118e145883308c6 0x9a4383829f0ae5 0x5b40bd882d09ba)) (q (w 0x6c3b1828b180e 0x20d4231881107de 0x2b44025830284d3 0x91c17088370c3e) (w 0x1574449820b0f3a 0x7ec13482210aae 0x301c0768833106a 0x1d8c14584631022)))))) (q (q (q (q (q (w 0x12cc41942698036 0x187c091882d0516 0x92441a82e1106e 0x204460388330f02) (w 0x6c3b1828b08c6 0x20cc3c084a701da 0x23c4f043038516 0xdb4212408f83b6)) (q (w 0xdb62ff85cf0272 0x68408b85990a0a 0x28dc0b1823b011e 0x82c2d1826f122a) (w 0xb8441b861f0606 0x204460380ed106a 0x9a43c0824908c6 0xa2c419801b0ec6))) (q (q (w 0x9a6258882c811f 0x20cc076861f0246 0x15f413441238516 0xa2c419808f04d3) (w 0xbe1f7802e811f 0x20da181c88110e2 0x266c5f2825b0b4e 0x1e742c482470452)) (q (w 0x20cc2b48183032e 0x6c3b1828b180e 0x204407688cf07de 0x144a282c83508c6) (w 0x166448a826f06da 0x266c41b861f022e 0x65c3c083ef0492 0x301c07688330416)))) (q (q (q (w 0x1d8c14584631022 0xdb641a88cf0036 0x20cc46782690245 0x1bcc28241238516) (w 0x11ec26a83030cf6 0x81441b812303f6 0xdb43ce824705c2 0x3b441a88330ad2)) (q (w 0xa2c2318811180e 0x23c04b801b0ec6 0xc02134c7b7119e 0x210c09181fb09fe) (w 0x20dc30f811707da 0x20d43ce824705c2 0x204460380ed1066 0x6c3b1828b08c6))) (q (q (w 0x1c9200dc269119e 0x8fc04880ed1756 0x6c46783630416 0x20cc0a5808f04d2) (w 0x2c4110401b8516 0x3b62e7815c811f 0xea091cad103dd 0x3c4471403b8e82)) (q (w 0xa22078c7f90326 0x7120a5c61b04de 0x984397415d84c2 0xc241f48430838b) (w 0x140426285a484d3 0x181c503428b8576 0x189c4014301900e 0xc2624d87f68607))))) (q (q (q (q (w 0x1b1c405870f140d 0x18141f28a1f0c36 0x16ac181801b06db 0x118e30d880a87d3) (w 0x181444d8715140e 0x8fc2b082ce88f7 0x2dc05e8795032e 0x1fbc525847b06ce)) (q (w 0xbec17c853b151a 0x8fe2d58303078e 0x8fc3f5839507d1 0x8fe2d583030036) (w 0x1ffc14c85150b49 0xbe417b84bb058e 0x2c1423142c7808e 0xbec17e86970e1e))) (q (q (w 0xc0e2d583030036 0xfa61f28613143d 0x4c00880090d25 0x141630c801a88c7) (w 0x6a1d8c3b10035 0x188400d43ab8756 0x15ce313801a8a27 0x6a1dbc3b70035)) (q (w 0x110400d43b38766 0x1666314801a8883 0x6a219c4330035 0xfd400d45a78c3a) (w 0xc6618c801a87eb 0x6a20cc4190035 0x105c00d4415882a 0x107620e801a882f)))) (q (q (q (w 0x6a20dc41b0035 0x10dc00d4435886a 0xc7618e801a886f 0x6a18dc31b0035) (w 0x10fc00d44498892 0x111e223801a887f 0x6a21cc4390035 0xe9400d43ad875a)) (q (w 0x10ee21d801a874b 0x6a0aac1550035 0xfcc00d44438886 0x104e209801a87e7) (w 0x6a0a7c14f0035 0x54c00d415782ae 0x114e229801a82a7 0x6a225c44b0035))) (q (q (w 0x113c00d444d889a 0x6e228801a889f 0x10921fcc42b07f1 0x10ac18f44258856) (w 0xeee21583ba863f 0xfda1dfc42b077d 0x10ac1fd43f78856 0xf0621583c087f7)) (q (w 0x170a1dcc42b0771 0x187c23f442b8b16 0x3562c780d488a3 0x307223fc58f1119) (w 0x163418b45c38b1a 0x18662ca8a72862f 0x306a30ec2d3156d 0x17240ea46218b92)))))))) (q (q (q (q (q (q (q (w 0x189e30d874483ab 0x14aa163c39f058d 0x18a603a8767084e 0x112c229813102ae) (w 0x166c1d585b48263 0x168420c8a268d2f 0x12dc28788028e5f 0x200c1d889e88e63)) (q (w 0x1fda398c731093e 0x1cc63ff8731095a 0x12f43ca853f0ef1 0x1c5c3288367017a) (w 0x123c4058607140e 0x201c17d82f900da 0x1fda29fc4a50b0e 0xae429f87378962))) (q (q (w 0xecc40187ef0eb6 0x1cc41bd83b1074a 0x1d0625888028e7b 0x1ca639e857f0e52) (w 0x112e18c83f50895 0x1fda3a2c32f1499 0x200a394c3090e52 0x5ec3bc47638b72)) (q (w 0x1d8c2bd84bd08c2 0x1e0639e87290e62 0x12943bc8191037d 0xd6407b8177097a) (w 0xcc41f9844d1012 0x15ec3b1878108c6 0x1cc439e844b0e52 0x1a4c252819088c7)))) (q (q (q (w 0x2cc05880ab150a 0x1d6a394c17b0f62 0xecc1b487ef0a7e 0x118c394837b074a) (w 0x14fe25e877888c7 0xec43b1446388c6 0x1cc423187299006 0x1cc60aa80fe88c7)) (q (w 0x118e39484630e6d 0x12dc394c5731005 0x1b436f473d88c6 0x1ffa01ac32f006a) (w 0x118e23185990e7a 0x2312349c20d0d25 0xbf417b85bf07d6 0xe74403861305f6))) (q (q (w 0x83c34946df88c6 0xd415c848e8d27 0x15ec25b84a50ffe 0xabc36f880b0d26) (w 0x1b452b8778806b 0xd42bd84a5097a 0x1c0c29f40358e6e 0x202c3ca820b04de)) (q (w 0xd42c185850b12 0x1634558880a806b 0x1a4e01a88030aee 0x185c3ca858f1015) (w 0x19241d385b1164a 0x18c030805f0d26 0x15dc16682cb0592 0x12b43ff80351006))))) (q (q (q (q (w 0x202c1d38ab48b63 0x17c2c8858b0c92 0xb2c164806300c2 0x185e01a8803059a) (w 0x1a4e01a8a8d1005 0xd0c45485ed0ac9 0x1e54405820b164a 0xae42ca858d0576)) (q (w 0x185c03686930fde 0x18402f85b11436 0xb3416582c900c6 0x16c601a88030aee) (w 0x185e01a89e71005 0x8fc45788150611 0xd9c05e8795100e 0xe1401a880308f6))) (q (q (w 0x1d6c17d82f908c6 0xb1c15d423f8fde 0x12a425a8a1b00da 0x16cc181823f0ef2) (w 0x1a4c15c86170eb6 0x18c030805f0b62 0x201c16682cb0592 0xd4401857708c6)) (q (w 0x18943ac8778847f 0x126c3ff84a91436 0x17c11f83c70942 0xb2c164806300c2) (w 0xd601a8803059a 0xc2211fc4a909a1 0xb1e2bc84d10eb2 0x1de2181c6051105)))) (q (q (q (w 0xf1c30282c70952 0x16fc3f042c78606 0x16cc3b180e506f6 0x201c17d82fd05f2) (w 0xc9416385790b56 0x192217cc0350fd6 0x17c2d982f90b36 0xb2c164806300c2)) (q (w 0x201a17cc579059a 0xbe4394839106da 0xbf601a87eb0b56 0x220417e85370bad) (w 0xf941c88a1f0d92 0x1fac2b882f90e52 0xb1c2d58807006a 0xb1c25e8802858f))) (q (q (w 0x1b40bd847485f3 0x2a1c50d84d50afa 0xbdc29b85850a5e 0x18c030805f05f6) (w 0x15c416682cb0592 0xfa4364887107ca 0x200c01a87eb100e 0x17e17c8779058e)) (q (w 0x12dc405861f0ffd 0x1b1c387805f0602 0x201c01a87eb07d2 0x17e30282c71006) (w 0x18616384b71005 0x200c2cc84b70ffd 0x1fac1cb805f058e 0x17e1638803006a)))))) (q (q (q (q (q (w 0x18e2be817b1769 0x181c18089cf0f95 0x162401a87eb100e 0x1252164c2c71006) (w 0x14fc165c20b02f6 0x1ffa166c2c71006 0x1ddc03081e103f6 0x9143ad877902f6)) (q (w 0x1b41668795048e 0x15f401a82c71006 0x123c1018b8e859b 0x18440587ff022e) (w 0xac48b87950592 0x5ec3bb847508f2 0x200c1cb806d00be 0x15f401a87eb058e))) (q (q (w 0xb1c401853f059a 0x1fdc1638740806b 0x1ebc2774035806a 0x129401a405f8f8a) (w 0x277a01ac2c71006 0xf642b2406187de 0xf4c3bd42c787ae 0xb363878ae88593)) (q (w 0x167a100c0710401 0xae217bc23d018e 0xbe6374819712ce 0x21d217dc41b089d) (w 0xd422c42fd806a 0xc0e01a863c8603 0x192184c0350c81 0xd43234065806a)))) (q (q (q (w 0xdb601a864a86cf 0x19ca1c2c0350c6d 0xd445e43d3806a 0xf6601a8a0c87af) (w 0x1a6a061c0350185 0xd434e43e9806a 0x118e01a87c888b3 0x221223dc035154d)) (q (w 0xdfc1a04035806a 0xedc5284495864a 0xfd41f989ec89df 0x14de1f687a08a5f) (w 0x159201cc4090071 0x25229fc20b06c6 0x11e40bb82d9041e 0x16161e683d10afa))) (q (q (w 0x16d22cfc3ef183d 0x39458085b18762 0x213a30bc4db0aee 0x15dc0728617128e) (w 0x42c04c81188c2f 0x15ec2308b588133 0x160c30385ac8233 0x53c31446378ad2)) (q (w 0x260a314c59902ae 0x15fc5dc81051706 0x1906197863d8162 0x16e2323c3ab0571) (w 0x192e1db86498ae6 0x19ce27084e30ddd 0x1df43ac849b1025 0x15e431284d10952))))) (q (q (q (q (w 0x15e4312823e8d27 0xc74224886c847f 0x1a6e035831e8893 0x1dda34ec31d0035) (w 0x1b40bd857d129e 0x53c0ab80748d8f 0xdbe20c836e8dbf 0xaea377c6070bc5)) (q (w 0x4341f447298572 0x1cc14443e98216 0x205c25588128e6f 0x1d0624b850e8e7b) (w 0x1cf440c8813102e 0xb9c00d473d8d26 0x82c47e475b889a 0x53c20d801a8ec7))) (q (q (w 0x1cf425888188ef3 0xbc4274473d9026 0x1e0625e877c8ef7 0x1e563c086931031) (w 0x1ecc2f489390e71 0x2d440c181970f32 0x5ec27d84d50c0e 0x143c40c85690afa)) (q (w 0x1e7639e87951036 0x207424781170405 0x5ec27d86730f3a 0x80e39e857d0f2a) (w 0x80c12382cb0f31 0x1cf43ca850f1032 0x1b740fd81e08407 0x5ec3638bb50322)))) (q (q (q (w 0x134440c87810afa 0x80c3af873d0afa 0x31602980c48407 0x2642339c4150a6d) (w 0x11d623a852503ca 0x1a4c40c84a50405 0x9b406882388407 0x1e561ee844e8dbb)) (q (w 0x1e7623982e50a45 0x7940a5843b0bfd 0x1cf20a5c26f03b6 0x323d0c8190eb2) (w 0x205c39e88190946 0x1cf63d0877d0406 0x41439381db0105 0x8c01581e10d8e))) (q (q (w 0x15f4036817b08f2 0x80c25b88168107 0x128445f41db8e7a 0x2a544158c250a22) (w 0x1a8a101c0e504c6 0x8842b0820d127e 0x18c0bd857d0162 0x80c25b88528e4f)) (q (w 0x80c0fd884e8407 0x1b43bb81e1103a 0x21540bd857d0e4e 0x6fc0fa81a28e7b) (w 0x1c02681e1110e 0x1a8a0dfc17b0afa 0x5ec2be81bf184e 0x7d619d873d00c6))))))) (q (q (q (q (q (q (w 0x21540fa8203109d 0x7d4393881c83eb 0x80e256884e83eb 0x7d4393c4b11081) (w 0x80e4a382028e7b 0x15e40fa80e51082 0x1e86106822083eb 0x214a3dbc19709fd)) (q (w 0x21520fac1f50e7a 0x172a39ec33f07de 0x172e105819713ea 0x1cf23e4c1951201) (w 0x21c40fa876f0142 0x143c499882a8e7b 0x12c442985790d2e 0x1ac40fa876f0f52))) (q (q (w 0x12ac42946b18e7a 0x1ac42cc8573109e 0x1f3e12387ca8d63 0x80e07285790405) (w 0x214c4b2824702b1 0x7d43b786b10406 0x215439e86f30f52 0x2b4c1144159853e)) (q (w 0x2afc429824701d6 0x2a744bd882b0a72 0xfbc2e284d5007e 0x21540c184751812) (w 0x8140508b5103f6 0x7d43b7857d0f86 0xfe330867b02f6 0xfc42a89c70f9d)))) (q (q (q (w 0x1dbc28388530de6 0x271c2cf403f83ea 0xba075c84f10aa 0x7ec42a847509aa) (w 0x21c444080eb16a2 0x141c429856d007e 0x21042be80a102f6 0x2152017c1f50ede)) (q (w 0x1f3c3798881111e 0x28d442a403f8c0a 0xfc42985d51592 0x56442087c3005e) (w 0xbe0fa876f0f52 0x3942bc89ab0b69 0xe6c1ca8853007f 0x7d43b7802f06f6))) (q (q (w 0x7d430b876e805f 0x3ae017881d10aa 0x7f20acc1f50e09 0x634230805100ce) (w 0x7ec2bf8b511812 0x1264420418d8dae 0x214c0fa8219031a 0x2cc35186d701d6)) (q (w 0x636017881d0156 0x136c0fec86510d5 0x5640c6884f138e 0x7d43b7824712ca) (w 0x214c2b487c30f52 0x12dc427418d81d6 0x7f2101c0eb10a6 0x2aa411041fd8ad2))))) (q (q (q (q (w 0x12c4420817b055e 0x141e402857f06ba 0x1c9c2cfc17b08c1 0x141c1fa83f30e9a) (w 0x91c4b281fd0c26 0x147c3e187a90ede 0x214c0c682030e0a 0xbc40e857f01d6)) (q (w 0x11d45a840eb83ea 0x1374420818d82f6 0x80c0fd80eb09aa 0x2154017881d0afe) (w 0x262c2cc884e805f 0x16b2075c6051176 0x3ac38388a50e0a 0x214c4b282470ad2))) (q (q (w 0x3ae30287a90ede 0x3ac4d58c291591 0x1dbc01788550f86 0x30a43b7402f83ea) (w 0x1ba442040eb83ea 0xd7c25882b9094a 0x259c57587248407 0x80c41584a5032e)) (q (w 0x27ca101c02f10a6 0x213c10185791592 0x2102075c0eb005e 0xbc24f82cb0956) (w 0x21042be818c8407 0x6360fd84d509ba 0xc740e784cb099d 0x6ec0b5805100d6)))) (q (q (q (w 0x1a8c4b8818f0aa6 0x7d451b80b30156 0x11d62bf802f0416 0x1c9a224c5990891) (w 0x2a7440e847502f6 0x7ec0fa876f06be 0x16640c685c502b2 0x1f0c101884f01d6)) (q (w 0x2384033852a82b3 0x1c9c2be859f0596 0x16640fd802f03ea 0xc7447087c4831b) (w 0xbc10581f5031a 0x17e2d4805e805f 0x20aa0c6c31d0a59 0x80c4278159005e))) (q (q (w 0x15e439a402f81d6 0xbc429815981ca 0xd72017c85501d6 0x15fc00280ab0566) (w 0x7d604f8a0e81d7 0x172101c20f16a9 0x11d6043852d05ea 0xa22267c62509a1)) (q (w 0x10b2283c59902aa 0x121c195407980f2 0x8a41b08183056a 0x179c494853d09da) (w 0x21ec357870f0fba 0x183420283870b12 0x2c40bd88b6890f 0x1db440d883f0a12)))))) (q (q (q (q (q (w 0x71c1eb45098f16 0x1214284453d8396 0xd840c184bd056a 0x1c5c34086510452) (w 0x159c2b587dd0e32 0x226429885330a6a 0x121c37885ad1226 0xe1c30685890c32)) (q (w 0x6441e24229880a 0x20fc284806d00c6 0xad43c5876d1036 0x1f7438b865106c2) (w 0x159c2b4856b0ada 0xe1c30685310a66 0x2d343e042b5880a 0x2e743c5436195d2))) (q (q (w 0x137432743c58c1a 0x5cc35a85bf0dda 0x228a242c6a1173e 0x83436886ed07ba) (w 0x2d72242c4850442 0x13449f81c303f6 0x2c4362848502f2 0x1db44c58754890b)) (q (w 0x206a242c60d090a 0x22041e284851172 0xad430683610e26 0x16241148245048e) (w 0xf16532881286c3 0x12163af881b00c6 0x20fa243ca451359 0x101430684870962)))) (q (q (q (w 0x16241228247056a 0x8a4055822102f6 0x8a41238485041e 0x243c574436186c2) (w 0xd843b9878b1172 0x91412382b50c1a 0x23321b0c5890452 0xd842bf857d078a)) (q (w 0x16fc2e487c086c3 0x1f741f38a88878b 0x91c15a84050c1a 0xd842c48229048a) (w 0x10ba114c4a5078a 0x7cc3fc407980f2 0x18c49f87ac83e7 0x1ee436b875500da))) (q (q (w 0x12c43b987bd048e 0x129425e84b71332 0x1ecc3e085bf07d6 0x9841c3860d0b12) (w 0x9843e042b58452 0xaf415a43618452 0x8a413085bb06c2 0xad6314844e8453)) (q (w 0xc64227813b0851 0x2a4057413b85a6 0xd861ea8622815f 0xf160c184ed0906) (w 0xdba217c3330529 0xdbe1d2832f0b42 0x21b2241c4d50b49 0x12160dd80f1009e))))) (q (q (q (q (w 0x234a01dc2410075 0xa140e180f501f2 0x90624b882081f3 0x2e345984487904a) (w 0x14c6250884a8a13 0x88229ac5991095 0x1e4c11c854701de 0xa040dd804f0f5e)) (q (w 0x218c07f40ef8416 0xea140c7f908ba 0x21f402f4567894a 0x23e4120456b819e) (w 0xec413859d15be 0x167e250803a8483 0xc9442282770d49 0x18940578ac306fa))) (q (q (w 0x167c5cb859d012e 0x15ac2b382410b22 0x64c140820b0ff2 0xec07c80ef031e) (w 0x9062508ae2815f 0x159c01d80af10a2 0x2bc2b98b96815f 0x63c0c982810ace)) (q (w 0xa045e680f901de 0x3e4077818f0326 0x2bc30d8b96815f 0x64c0c782810ace) (w 0x3c2057c0f901de 0x27ec43640ef83e6 0x212c36180c703f6 0x167c07780af0ace)))) (q (q (q (w 0x8d44a2807481e3 0x13407e80f98196 0x64c0c780b101e2 0x3c60578a9b01de) (w 0x1214039827b10d1 0x2bc07c41f3815e 0x7ca07cc1f30326 0xee43c740f181e2)) (q (w 0x8f453481b90b3a 0x2bc10589450512 0x9de07c81f301de 0x1ebc13d804f0385) (w 0x3c61af80f104ee 0x2bc02781b910d9 0x14220dcc1f301de 0x20f213bc5470aa6))) (q (q (w 0x9dc424849b093e 0x9de144823d03f6 0xecc13b827b0385 0x82c07e8103076e) (w 0x3c40dc80af0076 0x4ea078c0ef01f2 0x247a13bc05d05e6 0xebc5cb42818372)) (q (w 0x3f40f9818f06fb 0x3bc0dc81030ace 0x2a5c24340ef81f2 0xa042b380ef104e) (w 0x2be01d80af01e2 0x2bc250817b1091 0x189444140ef8076 0x3be2ce80ef01e3))))))))) (q (q (q (q (q (q (q (q (w 0x6dc02787af0471 0x2c41dc40f9815e 0x238c3fc80f901fa 0x9dc30041b981de) (w 0x3f401485990892 0x2bc47187f901f2 0x20f20f9c7af03f2 0x7cc425849702f6)) (q (w 0xa458389150076 0x238c3fc80f901fa 0xa607781b9015e 0x3bc01488e9172d) (w 0x238c3fc80f901fa 0x238c3fc80f90206 0x3be4e684528053 0x2bc01480c71725))) (q (q (w 0x2bc10c81048373 0x240c2a7879283e7 0x126c41e42398b3a 0x8e4361817504ef) (w 0xec010804f0f5e 0x8e601480c7015e 0xa0624d84a11075 0x6e42ce88f91002)) (q (w 0x8e40f987f90326 0x6e601480cb0076 0x189440082350511 0xa0401d41f380e6) (w 0x6e400180f503e6 0x5211ac0290196 0x8d40be81750942 0x31c057803b03e6)))) (q (q (q (w 0x6e407a80030196 0xa40638bd50052 0x3f2001c0af034a 0x23c43fc810306fa) (w 0x33c2d488e301f2 0xec25280038006 0xee2bf8c0e8053 0x2be1db85050b69)) (q (w 0x15fc51b40f58b46 0x2a605488d481f3 0xf5a0bac20b0e41 0x3ba0bec10d0212) (w 0xeb43fe40ef82a6 0xc3c441b98416 0x13a4178813a83e7 0x9fc428852d14ca))) (q (q (w 0x9bc03e8797005e 0x96c2e587b70f5e 0x6f40bd883d0e06 0xd8c10589f50f6a) (w 0x2f544b38827032e 0x82c4fa87b5037a 0x1e244258363032e 0x2df403f413b895a)) (q (w 0x65c2ee82f90f5e 0x8d409d883c846b 0x3e209dc78903e6 0x7ec29840f997f6) (w 0x22e211ac13b0f12 0x159211cc1450cc6 0x6f2140c4690dee 0x2b6217cc789046a))))) (q (q (q (q (w 0x5ec13b437d8706 0xbe63c4813b05f2 0x11262cc84971095 0x14ac29684c50609) (w 0x22ea242c31d08d3 0x166424244878fd2 0x11042218288890b 0x110e36f82888883)) (q (w 0x173c212449f8b32 0x142613788ef0bfe 0x245a221c5130885 0x27bc24b883d1352) (w 0x1e24105891503e6 0x9d43df45678276 0x15c442586151462 0x2f5442880f91032))) (q (q (w 0x1dac4258567123a 0x64c221818f03e6 0x1e24137823505f2 0x302413b456780d2) (w 0x8d42b389e100fa 0x300a03ec13b0f12 0x18143df88190b8a 0x209c5ea828901f2)) (q (w 0x1d43fd8345025a 0x168c0c781f30ed6 0x64c221820b122a 0x9bc428823505f2) (w 0x2c2203ec07d0f12 0x96c4c78401007a 0x1c3c02586c3165a 0xf942b889b50e02)))) (q (q (q (w 0x82c02f80f91032 0xa9c31645678c16 0x13dc27a830307ae 0x263c2f1846f0806) (w 0x1c3c05c86d513f2 0x137412d87010e0e 0x247447b84550ade 0x5ec5ea883d0112)) (q (w 0x1f7c305856702da 0xbe40c781830e8e 0x17c03b813b0856 0x1efc2e4820b0f12) (w 0x2e6428807d10a6 0xe240bd8ad51079 0xa9e428876b104e 0xa9c07c82bd1031))) (q (q (w 0x101442885bf0c16 0x63c0f980b9104e 0x1f4429878905f2 0x212c43c87ae8173) (w 0x181430484d50512 0xe0c1928ae7153a 0x21442df80f91032 0x121442542a790a6)) (q (w 0x214430286090512 0x1164261430390a6 0xa6c0ea838507ae 0x290412a85430a82) (w 0x19a40a0839915ce 0x1c34384868b0e1e 0xfbc181888f0e02 0x10ac3a387df0142)))))) (q (q (q (q (q (w 0x214c2df80f91032 0xa9c413805f00ee 0x1efc428820b0dbe 0x8d409d81f30ed6) (w 0x64c05c807d031e 0x11d203ec78905f2 0xa2442587af063a 0x5e441e8449092e)) (q (w 0x1b7c03e81b702f6 0x8d417c81930172 0x1efa03ec7890276 0x81401a40b984c2) (w 0x121a02bc05900ae 0xecc39840598c12 0x11141d8869e81f3 0x4ee0d2835f0952))) (q (q (w 0x140435b84c508cd 0x1fb20c7c06d0576 0x1f5c11080b112e2 0xccc2aa857f0416) (w 0x4e42ff41b7865e 0x26620f9c1170ece 0x8d62b4861307d6 0xd62153c5a70e5d)) (q (w 0x23ea17cc32f074a 0x372181c589048e 0x25b2201c333065e 0x27dc06a442b87d6) (w 0x81413085c904a6 0x11602283d8888b 0x1e921ecc5c90389 0x6540dd444980fa)))) (q (q (q (w 0xe7c1ce876a88df 0x203c114879888eb 0x5762e4815c890b 0xfa2042c085063d) (w 0xfa62e482531802 0x2142187c3a5061d 0xe9444b4487914e 0xc3e197830e8987)) (q (w 0x2f2227ac5770b61 0x16fc1c883e502de 0x15c42e944f78c16 0xf1c0c7450187ca) (w 0x159e26282ba8a83 0x1bf2145c06d0515 0x189c15d87bb099a 0xd241e3806d055e))) (q (q (w 0x814130892a8693 0x184426d86a68ad7 0x1e1c3a8878b064a 0x1e244e587890efe) (w 0x26c011874e8b23 0x1da414281c30942 0x1d842cd8abf152a 0x26e19d817b057a)) (q (w 0x251c2cd82bd0ec1 0x26c25687648b3f 0x1da42bc859e8137 0x24240d1409b8136) (w 0x1e5c03580810b3f 0x14ac17485b1863e 0x1d6424d87648b77 0x13ac12083428b93))))) (q (q (q (q (w 0x2c8c597845c8483 0x37c1dd85b888bb 0xa5a275c33b06be 0x10bc40445cb880e) (w 0x1776557883c8bab 0x12ec42545e7896a 0x60c2f388430c2f 0x4414946198312)) (q (w 0x22ca149c0130012 0x12ec3b446238aea 0x179c31186188c9f 0x186625d88168bcf) (w 0x10241ea82b90655 0x2e042d282df09fe 0x15ec25d884b0c47 0x19860c481830ca3))) (q (q (w 0xb5427f854714cd 0x2e5c04a44ff80da 0x155c2aa891b1786 0x4d41b483bd059e) (w 0x113c229841b0272 0x1b42d284fb05d6 0x1d9c314846b1352 0x1f342cc83190a5a)) (q (w 0x12ec4258b8109fe 0x4d60c481830cc2 0x1c041ea81c50f7d 0x1b415e85d7104e) (w 0xf9430585710b7e 0x214c09a881910a2 0x4d60c481ab0bce 0x4d20e2c57b0c45)))) (q (q (q (w 0x4d60c481830ca2 0x1a2c336805703a5 0x9842ec87010e1a 0x94c093838486d3) (w 0x1a04348807b1242 0x1a642f187190e2e 0xda422c84d709be 0x182c2df858f07d6)) (q (w 0xcc3df8261040a 0x6a40d381ab030e 0xf0c0c487df035a 0x179c4298851026a) (w 0x15c416841278a22 0x2c45cb88191236 0x15c41688a6686d3 0x1dac1b480f91032))) (q (q (w 0x2dc2be806d017a 0x145c3ca85da81f3 0x2064533857109aa 0xdcc21383a50dbe) (w 0xf5419a84130622 0x1b405b80f9104e 0x3e62be859905a6 0xb4613087df00ad)) (q (w 0x299c0fa83b30ed5 0x2240948635070a 0x13ec34c8bc30bd6 0x1f7c26a845909be) (w 0xdec2be85bf00da 0x22416881d28113 0x6ac0c281870066 0xb4c2c781a9034e))))))) (q (q (q (q (q (q (w 0x49c28881350786 0x624129892b0396 0x21442df820504c2 0x2022044c5e710a6) (w 0x2f0c19c8a6707e6 0x74c26a891b09f6 0x194c38a808905a2 0x3e4490867b0cfa)) (q (w 0xcc32f86710afa 0x6a40d381ab0306 0x4d4169818900da 0x214c09388510b7e) (w 0x16fc07c40898bce 0x60c044887b1242 0x214409a81890356 0x2262f38853024e))) (q (q (w 0x83c19c80970129 0x18d414c8bc3003a 0x135422c85a509f6 0x41c04682d103a6) (w 0x248405b857d04a6 0x1c3443d868b0cda 0x81413080890e02 0x69c0d581850066)) (q (w 0x6243ef81ad0352 0x21442df81350786 0x1d9a019c5e710a6 0x18a4296844f082e) (w 0xcc3df40898b32 0x2d2c12940338c2e 0x16fc10282611242 0x10141c4898881f3)))) (q (q (q (w 0x41e2df860b028a 0xcc093c4b51079 0x16e43ec85b28067 0x15e42674129878e) (w 0x6160198189026b 0x12ec3b4864d1691 0xcc0c48223034a 0x279c3274187830a)) (q (w 0x61c0c28189078e 0x63c5a441858066 0xf1c0d284cf0a76 0xcc2f382230aee) (w 0x1a4c40b41878312 0x69e25d8ac8831f 0x1c4a0d5c47f0f7d 0x2b8c1f281ab13be))) (q (q (w 0x1a7c1e281a70976 0x61c11181a51692 0x16cc2b98605099e 0xf1c2bc85b706f6) (w 0x61c30c81890066 0x6240198579099e 0x133c30c81850142 0x62401981870af2)) (q (w 0x6161d087108067 0x20fa019c4bd0065 0x51c1c241878c0e 0x13e413486e3028f) (w 0x178c0ea81cb0d32 0x1b3412886210b8e 0x129425b868b0e1e 0x15a44da87010e16))))) (q (q (q (q (w 0x81430385830b8a 0x19020d3c39d04c2 0x209a0d5c3ad02aa 0x155c2a983c71072) (w 0x197422c41ad8aa2 0x9a62bf883883eb 0xb462d384190a6d 0xa2219ac4e30f39)) (q (w 0x80422143698ff2 0x412100c07104e6 0x1e2048c1030122 0xdb435e81038822) (w 0x3240bb88228713 0xd6c0aa880d0f62 0xf162bf80b1065e 0x1fd220bc29106b5))) (q (q (w 0x22aa038c071029a 0x5ec23b84d50582 0xcfc14c89611076 0xe5457183e50c0a) (w 0x5363b480a10ae6 0x53435487071171 0x2b8c2b885731592 0xb9c190414d9096)) (q (w 0x27a442442e7889a 0x2d342b983b109a2 0x20942bb867d0e2a 0x136227fc261151a) (w 0x20ec2b781070ae6 0x13fc53181831796 0x9840798667109a 0x209442385770b56)))) (q (q (q (w 0x16ca26cc18f151a 0x15dc26c80e51592 0x1efc0c78857031e 0x126c28744d98b56) (w 0x16ac26c80df029a 0x13fc3ac883a89ff 0x13642d580df029a 0x13443ac8848829b)) (q (w 0x309441244ff8af2 0x1da445383af0bcf 0x179a2f5c4d9029a 0x1da424d883b04c6) (w 0x13fc2f584d9029a 0x1294165414d909a 0x2d743d1814d1096 0x212a131c14d1096))) (q (q (w 0x8d226cc14d094a 0x51c21844ff8b8a 0x12fc27c830d0dc6 0x15ac0ea862108fe) (w 0x1a2c38782070d9a 0xf9c10287010e16 0x51c4c5884c828f 0x16242b687db0e86)) (q (w 0x183440b839309b2 0x98c3de814d1096 0x15f40bd874a861b 0x212c1a3829916ba) (w 0x7bc1dc45e7829a 0x20c0f0804b050a 0x88400a81950aba 0x5340bd80630d8e)))))) (q (q (q (q (q (w 0x179c04b8b5d0a3e 0x205c0a6884b0d52 0x7bc2be8b5c83df 0x4ac38382470ed2) (w 0x21342e28613111e 0x162440b830d109e 0x1ef4131814d1096 0x2d74425412b89b2)) (q (w 0x1ca2131c14d03df 0x78415683ad161e 0x1ddc23c85570106 0x5ec27d806d0442) (w 0x98a041c2630afa 0x2b400a81910d8e 0x4ac26c8083014e 0x4ae51585da8107))) (q (q (w 0xa6442685c507de 0x13ec036847909aa 0x284131857d02f6 0x1ef404187690736) (w 0x53442588170ada 0xeb4226408389b2 0xa160bd87b084c7 0x2c42156c8050c79)) (q (w 0x2b7405884a50322 0x20c0a6884b0166 0x24fc00a430d82f6 0x147c1108561041e) (w 0x20c2bf817b061a 0x560a6884b16ba 0x20e00a84bd0f0d 0x212a186c3b70b71)))) (q (q (q (w 0x130433d44d98c96 0x209405e884f1242 0x90c2bc85730d2e 0x1da43df80150f0e) (w 0x20c425881709b2 0x13044f987a28983 0x20c42585790ae6 0x3c0d0800c8983)) (q (w 0x80454e80d9133a 0x2bf450989150296 0x1da41bd83ab104a 0x5407a820b1192) (w 0x13042828579102e 0x20ea07ac0831096 0x90c023813b01ce 0x20943b48325017a))) (q (q (w 0x2ad434b837b076e 0x15c42bc80150f0e 0x130407a87a30a0a 0x39e041884b102e) (w 0x3d60418aaf1095 0x20ec00a84f70f0d 0x8e418a80c28277 0x30e30580470856)) (q (w 0xf406182590ed1 0x18840ea82190e9e 0xc8c2a185390652 0x25c59f89c30532) (w 0x88c2df80150f0e 0x1aa4380870f0d16 0x26d438586cd0e0e 0xe441f2860b0ae2))))) (q (q (q (q (w 0x32061c2bd104a 0x275c069827f0912 0x20940618a3717b2 0x542ce87bf057a) (w 0x30e09d884b0af2 0x22c405b895d0ed1 0x51c0c4803d0462 0x1e1c3ed87430722)) (q (w 0x984102858f002a 0x1c3c06a840110f6 0xaf4412413b8e02 0x182c2b8898b0276) (w 0x213c06187a30f7e 0x205c42680e701ea 0x2ed2061c0831096 0xbc41ab413b90ee))) (q (q (w 0x2f433c414b85da 0x2c45ee42018486 0x9662bc808e8473 0xc5605980ab0fc9) (w 0xc8e194809d0681 0x92c000c0010d0d 0xd5e05080a5013a 0xa22244c0150f0d)) (q (w 0x22c196446988d2 0xc2e00a830a8117 0x9bc2848a9911dd 0x185407a884e865b) (w 0x167c0e040f58c16 0x130614884788383 0x220c2ce849b0f3d 0x286226cc1350c4a)))) (q (q (q (w 0x24227bc069026e 0x2f22029c00500a6 0x174426840918722 0x2a9441045098af2) (w 0x20fc1308667057a 0x2a2c28885091082 0x16ac3df830d09b2 0x16ec094430d8c4a)) (q (w 0x136411181e303ce 0x18942dc83b703f6 0x24942dd4129861a 0x4a414480fb0f92) (w 0xedc0fd84d90446 0x4a618686250b72 0xc7c16a830505d1 0x7ec0e08469009e))) (q (q (w 0x13441db83690ff2 0x18942dc81fb0252 0x1364111830d0af2 0x3ec49241299516) (w 0x16c4234852b0ff2 0x12a43c540fb83f6 0x1c04387847e860b 0xfe42228266861b)) (q (w 0x1c3c15e879b0d72 0x15c42e987010d16 0x63c30585bf07ca 0x15442aa8b4f0a22) (w 0x299c27084d501ca 0x16cc2a981dd15b6 0x133c5ab85b9076e 0x2a2c09486250aea)))))))) (q (q (q (q (q (q (w 0x154c0ee80fb060a 0x2d5c2dc85b3076e 0x15d45458625099e 0x4a63b680fb8252) (w 0x18942758a7f1051 0x126c26741298252 0x4a4349857704cf 0x12a43ac878a8253)) (q (w 0x133c3128305907e 0x4a62d581290a8a 0x1e0a18fc1e30511 0x133a1b4c0fb151e) (w 0x18942d58545060a 0x8fc120878a860b 0x1abc499850e8483 0x1e9c05088dd0d4a))) (q (q (w 0x904222c76d1052 0x3ec1d883ab031e 0xc1409485110c4a 0x3c2094c6250b72) (w 0x135454e40f181ca 0x1d640ee8a670efe 0x2a5400685530952 0x3c42df8a8b0aea)) (q (w 0xeac1cc833b0252 0xda20c7c6250b72 0x63c2bc84cf0952 0x7762bc8266831f) (w 0xec42dc418f831e 0x18940c786930483 0x99e44a8478831f 0x2f4450863b0b85)))) (q (q (q (w 0xe7c3b8877f056e 0x41c29987e0860b 0x20842768405056e 0xc143ac81fb0b76) (w 0x12a4548814507d6 0x182c1cf85bf0c4a 0x3c60788129031e 0x2a442dc8c190775)) (q (w 0x3c40c7862501f6 0x143a078c1dd026a 0x3c407d86250b92 0x4a411f87508253) (w 0x1162078c0f101f6 0xc645f840fb870a 0x3c425e88528253 0x1e3209ac02f0f1a))) (q (q (w 0xef20c7c02f097a 0x114c22787670836 0x8fe34d852683bb 0xa1c0b180490301) (w 0x82c58f848b04fe 0xf1c2da85ab0006 0x1262f0878c8007 0x34313856708cd)) (q (w 0xa2a0b1c3c700da 0x165c05741818692 0xec4323868c815f 0x1502145c0f10a0a) (w 0xf1c078853b0302 0xb82006c00d0922 0x1f920c0c39b048e 0x18e410e80a7015a))))) (q (q (q (q (w 0x82c1b180cf0372 0x1bbc12d849e814f 0x160c2df84ed084e 0x2b40268104819f) (w 0x3b607683fc8373 0x28dc1ad8333105d 0x834589421d8af6 0xd261d28b7e860b)) (q (w 0x17fa1b4c03d06dd 0x16845b4436f822e 0xeee2b98696873f 0x12ec42744538af2) (w 0xbe017878d01e2 0x214a233c57309dd 0x1ec2017c18f005e 0x111c295418f8766))) (q (q (w 0x3c4250801488d3 0x128c24842ef85de 0x2b7c3bf8821099f 0x1c2c36686b289a3) (w 0xfac26d87e7005e 0xc2e078830a89b3 0x134426c883b0922 0x1e8a268c0f105de)) (q (w 0x166c4f340b98172 0x13ae143863c89b3 0x962268c4d909a1 0xc2b18403172a) (w 0x13ac143810501fe 0x1284001c5770162 0x966268846b05de 0xbc05c859d13cd)))) (q (q (q (w 0x96407980f10b56 0x96607885ab01be 0x1e6427882d708fd 0x3c407a8029114e) (w 0x12bc2678812850f 0x96456182870efa 0x9662d587bf005e 0xf1c43f428783b6)) (q (w 0x2e407942d78942 0x9641438a9b05ae 0xbc2d580f101be 0x49401b40b98c92) (w 0x101425088b5045e 0x205c5d080f50626 0xdec1da83af076e 0x16ac07885bf0172))) (q (q (w 0x125c41f4037805e 0x2c43c5848717d2 0xed407884890b56 0x2e601b881b006e) (w 0xa079c0371035 0x21341da85b9092e 0xe0d2846b01e2 0xc41f84a10921)) (q (w 0x2e407983b5109a 0x22d2001c0f1006e 0x3c406140378942 0xcec06140b98676) (w 0x128405c800281e7 0x117205cc5790df2 0x16fc0204125809e 0x208441f8313080a)))))) (q (q (q (q (q (w 0x30c01b80418c1e 0x2e41bd83af076e 0xc19d80f1005e 0x3cc0014037895a) (w 0x242001c0f1006e 0x19cc017403787ca 0x15f435082208123 0x10c4160833e8173)) (q (w 0x1861f380610d92 0x12dc3c1848f0911 0xa079c4b108be 0xc4c45587511166) (w 0x122426d85790722 0x1e24078878b01ea 0x2be057800281eb 0x1c1c35484210ea2))) (q (q (w 0x1dfc1f785c50bb6 0x136c07a84530f7e 0x15e4244878b0ae2 0x122207ac78901e2) (w 0xc640764259896e 0x6c2268451063a 0x144c2d08419075a 0x43408480fa81db)) (q (w 0x94412985db038e 0x3ee2e2868f0e0e 0x3b4079c2b901e5 0x3b607a833b04b2) (w 0x1032143c7670a0d 0x18b434a80a5177e 0x1baa16bc6db0dc2 0x160c2b683250902)))) (q (q (q (w 0x137c32242ef8c0e 0x18b41e98307054a 0xeb435e86bb0036 0x13e4177877f081a) (w 0x964288859905ae 0x72c200810d0216 0x75402b82531802 0x11fc2b580d50c42)) (q (w 0x1c7c3ba820504c2 0x1a2c38585830b8a 0x1c1c35487010e1e 0xfbc303856d136a) (w 0x99405f899e854b 0x1a0c60082bf0caa 0xc8c19e824b06ae 0xe0419288d9058a))) (q (q (w 0x1dc422f80a70efe 0x1abc35488a5054a 0x26d438087070d16 0x3b401785830c0e) (w 0x15b438f877511a2 0x1e2c3b983ef01ea 0x3cc02440a78ea2 0xe22024c33b06be)) (q (w 0x196c32c81c7021a 0x484060825104a6 0x19205fc205044a 0x62c33786950206) (w 0x7240e3810d0212 0x81412882530462 0x40e052811a81db 0xf8403c872b07ae))))) (q (q (q (q (w 0x1b341f7871f0eea 0x18b408183d280f3 0x40e20886bd0d76 0x1bac00c846d0da5) (w 0x40c19383c907be 0x72412781cb00f2 0x1c2c2e2871f0eea 0x1aa4191870d0cd2)) (q (w 0x1e61f782750e0e 0xbfc244861f06dd 0x100420886bf06da 0xb041a341038bbe) (w 0x40c444842d0226 0x97c03c8257021a 0x2fc076825b04ba 0x1dc42c482050f96))) (q (q (w 0x171438f85df164e 0x1c04345887b0ea2 0xc8c38586cd114a 0x184c13a87070d52) (w 0x1dfc2b6839307de 0x1dd425b814680f3 0x160c30982750e3e 0x752081c3930ada)) (q (w 0x30041b683570016 0x122c12d845900ee 0x82c5e886850d12 0x30ac08187710496) (w 0xbc2c18975040e 0x1dd4024877f00f2 0xe4c3a883ef0e3e 0x9d4380870f0d16)))) (q (q (q (w 0x29c22f856d0c26 0x2e3c5877301ea 0x24ac350825b13ad 0x15f403681cb08f2) (w 0xa6c3c1821f0cae 0x117c25b829f0582 0x1c4c34585a90c42 0x1dc42a182990d92)) (q (w 0x29044ef82550e02 0x181c4da818115ce 0x15b43ba802f0b06 0x2841cd85c507de) (w 0xcd44ff40498efe 0x1e0c2ac85490b9e 0x117c25882d1022e 0x144c25b8489054e))) (q (q (w 0x182024c0490efe 0x184c0a282751246 0x2841cd856d0092 0x181c07981348093) (w 0xd7c19285911386 0x37c1cd80a10092 0x1dcc1f785c50016 0x2e07a85ab0f16)) (q (w 0x13b4024c3630575 0xbc0d38a430ee2 0x117c079878300da 0x23cc38084b10e1e) (w 0xfac309877f0572 0x1c7c3ba83b30752 0x3cc5c50ad2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11547959046410491445252),(1,17047691417),(4,128657491853445),(5,11274985512),(6,76775977123081877405892710),(8,128657491853459),(9,128657491853475),(10,16107511920),(13,9445732883617782431840),(14,130868728892618215167950853),(18,529893349174646373061598748805),(19,73752887702699021316554893),(20,12282306713),(23,2080894),(24,212945636025510547506212257796),(25,3691323431),(26,6368991072266166685355649527758852),(27,38690238463181247365160996),(28,9445818462457472614502),(29,959367337286467717),(30,1630311),(31,136903694205024),(32,564565340131464744477058072661),(33,15237393443291700338707),(34,118479416078985396119216134),(36,1071980969417171046),(37,92919739588741),(40,83572548509828),(41,7969750132551123624080),(42,92369178402948),(43,777464730501241050458788831238),(44,38388006981262589779492923),(47,968374537145360528),(48,841837916952409171040454049812),(49,125905424031891),(50,1823983139865886726),(51,1144045712696524903),(54,15369789542),(55,15772442726),(56,7969961806681815064724),(57,11879653534),(58,11678236816),(60,537330358548544646546767437864),(61,1932097569677254664),(62,136351723749416),(63,92919873962129),(65,16107118704),(66,77380144857966262898753633),(68,72846488485896527188639840),(69,14757800630218742456341),(71,1098995419013480601),(72,77380476912861037133086816),(76,10478164997470484111379),(77,616545222288380319268761935896),(81,12544200349672429264901),(84,7859114700806605160595),(87,136905573474400),(92,1031422181136023592),(93,693274532771998166369207230472),(95,17678243397040702577357217564136784903707828244479939719610374),(96,10256777031044749778962),(97,16107864176),(98,415996216099426105089445724292),(103,7748477227933685203154270593794144),(106,14093889002891697938487),(107,819742003801809042),(108,963857191877664914),(109,963870386419859607),(110,963870386419851410),(114,16712130686),(115,1080980467190988896),(117,8412706206641659936915),(118,1186366841030374901411088351676606976561164917417858118357502067392518),(119,633890589783012151840377806944),(120,2040049),(121,1148535563998928936),(123,10805747849),(124,38388006724526071716462614),(125,69787005367138436629561697664250281990),(128,819752450236145829),(131,4686036008453832106009),(139,140203907735654),(140,8892362092102117138596),(145,77380661420849022000357520),(146,65289890285401574774874257),(147,136354743648297),(148,9445818459157326856288),(149,2535603292888878115704199061209108),(152,77380144776890474421862496),(157,1099003664679510163),(160,10478164997470417002516),(161,117108324352147),(164,117108055891995),(165,9003078579843499704525),(166,136905305170032),(167,10805829728),(169,88520954880096),(170,10805780576),(171,10805715040),(172,16711139424),(173,2535603292888878156238794932265042),(174,71949049537185222856844536933851267127),(175,124825206662251983023669283),(177,1121522214585532518),(178,100067035119783),(186,100616656568422),(190,262466260354309251631188934662),(192,4686036011201805606937),(194,4686036011202610921497),(195,1026891642064281700),(198,9445818463003671142496),(199,8449568142649826902112),(200,92919941062758),(202,96218610196582),(203,100616656707686),(204,96218475946086),(205,100616522457190),(206,100617059360870),(207,819750800968704162),(208,783718705347706983),(209,819750800901554279),(211,2576175541247168614970311443931142),(213,1026938926835900512),(214,9113790567827639156822),(219,1126017018992451753),(220,972870438983245957),(223,8892362060761673015399),(224,6715407572033548124263),(226,614091105715771085344612483174),(234,945881095413808783310612480047),(235,131956697145447),(236,4259616578595181719771503529482617724162637890),(237,17181605972),(238,42540326499452611225175395246137344096),(239,1098999269787607193),(240,1031421083033739397),(245,11068532865424234455076),(246,1351139264590807057),(247,136355549839472),(249,77380661380285834732953702),(250,1256573022828707906),(254,316950433453563857509160542264),(256,2576083923406989910909086607769608),(257,9224480056518695903379),(264,963870936511217766),(270,8449581680389629862036),(275,68625411516448842184760734186148913177),(276,572023679639806007),(279,125358553669749),(282,37783433413511579448311864),(284,117108861214744),(287,72846562344922167580680289),(288,140754200207456),(300,16107118632),(305,77379443800615120482279520),(307,73752924623210965724709028),(308,9224389968582357172326),(315,136354743648359),(320,609140252474319156062939545763),(322,1031443076219216020),(323,1085471974405382240),(325,9482747976102569623648),(328,108312768168068),(329,128657491853511),(330,116009349562500),(331,124805442584708),(336,2535603294400404433195299049766968),(339,1148550411902967904),(340,1098995419013480595),(342,68916741670833345585684628),(344,116561924366468),(345,125358017388676),(346,77380144785899872699859040),(348,1753287),(349,1108016365385072742),(350,572025878663061589),(353,10478164978777981067276),(355,9076897086833690034331),(356,9076897086833958805682),(357,125906363687014),(358,124826313813703816762581047),(359,1108009766435995750),(363,33526985097673954144971437747388632990039631085574),(364,120407396073604),(365,129203489095812),(367,1053968221517553861),(368,4686036011202007179320),(369,128452353245149422426816524),(371,633897843854618839655090618464),(372,1153054011731583152),(379,5030646705635671413984887353311334),(380,9003002018100078084192),(381,77379369991116979216572512),(382,47189459995473967980527260616219557894),(384,31133492715769044853112836),(385,113643749955257345163845657),(386,9224480056518897189027),(388,1751925545827958790),(389,16711024743),(390,14056995514745352577079),(391,68625756527862214095604325645390643255),(392,1108016365384810598),(394,76775866442608636706701461),(395,770037394747644091391277514774),(396,132505178579040),(397,114912723607648),(398,132505178087520),(399,1153018273375510688),(400,131955422757008),(401,12544308438262711230483),(405,130855172620390),(406,9445881514500516405345),(410,77380255551942604892160205),(415,12544200349672429617172),(417,17181909175),(418,1107986125325230224),(420,8191322759757196058720),(424,9076870065234516426854),(432,1071982619825324134),(433,16577388646),(435,1765436344710070278),(436,1148536116774494304),(440,999917878962077846),(442,609131789255712101706524459154),(443,1022576255735541137062188507191),(446,4612235513113103474713),(450,1841997538375368710),(455,9408924950116770717799),(463,1153061707037991102),(466,119311441764448),(469,136903762042976),(470,119311441272928),(472,136903762026592),(473,119311307055200),(475,136903761535072),(476,1117012018962530401),(477,136905573982304),(479,1117012018962038881),(480,1117012018827821153),(482,8449581681490282094688),(483,16712130662),(489,1769972933713297474),(490,16577650790),(492,8377244301116500038908114895306807),(500,52174774963043872127941037995356897284),(502,17114783846),(505,121510733455456),(506,121510330736736),(507,995415378645057633),(508,14832795745),(509,121510666272865),(511,108863933407334),(513,959382731321753751),(515,15235047526),(516,132507192090726),(517,140203773485158),(519,140203772993638),(521,122610245099616),(522,140202699612256),(523,604180029024783584518598705284),(524,140202699579488),(525,122609976205408),(526,140202699120736),(528,1531292598621872153),(530,1004422578033639521),(531,132507191599206),(532,1144036915530088606),(533,106390195055573522660851737),(535,117112149655684),(537,122610379333728),(538,122610379268192),(539,122610378874976),(540,122610110832736),(541,122610110439520),(542,131404995551334),(543,121510599204960),(544,995414827412619360),(545,1148522370396700768),(546,633900563642411913665552621653),(547,121510061940832),(548,136347495350312),(549,77380144785897674012991584),(550,9445732885817342558304),(551,9445732885816805687392),(552,140203907596463),(553,16711868512),(556,1837537374759501890),(557,314468810091802614296410963974),(559,11275280487),(560,1099010816002007204),(561,52174774864004437486433490827676270596),(562,130854165962854),(563,136905707692128),(564,77380144857958014346600544),(567,6494042136800291520614),(570,136349643186265),(571,129757741613220),(573,20771236197689596407122685676897861638),(574,113945981428162206223736900),(575,14093889002892771680311),(577,1099004216314011750),(578,64685353588594872987426900),(580,16107044904),(581,824256598612508774),(582,75263971091144775895892070),(583,1148550411500175462),(585,62870636635070970534658181),(586,12544308438262644121620),(591,1085471975613513824),(608,73752924623181825243758724),(609,9076798001594171441248),(626,16108069092),(633,1107989974220005529),(634,1153058410315030624),(635,7969853719741069516953),(636,13503521126143666995246),(637,1099008066819752038),(639,37783396506501087670788152),(640,114852675792889672121458773),(643,1085471975613341792),(645,1080995317913362535),(646,1144046262788374702),(647,17181909094),(649,17249067104),(653,9076798001593970114583),(654,1153058406086811750),(655,134151761322132),(663,8634071639123921993782),(664,136355548954727),(666,1157561451730042976),(667,9445881521099398430822),(669,16711852231),(670,222852179097177081185350844422),(671,9224471039422762508390),(678,68312315663529075461636198),(687,9003033546046450606182),(693,1414200105942573098),(697,17249017952),(704,9076870065235590168678),(706,567044850455959669112392810628),(716,17248952416),(722,1099008066820014182),(723,141304358903904),(733,633898146676216413142421135457),(736,1711438235534524523),(739,115457138711701986202050622),(741,124804368728166),(746,9003002018649834012804),(748,1711438235534458972),(750,140203034345572),(756,14020102026598940573804),(767,1153061708313116862),(768,62870636635070971071570060),(769,1148548761561784510),(779,136355548954665),(782,73753367381104129715380429),(784,945881095413808783310612480031),(787,77682671496802798193393766),(788,1085481870210941024),(789,14499438098204019703812),(791,74961370777921386825318502),(792,14794586003383372529668),(793,129659803073003585993244677),(794,15089733908562725355524),(795,13872523569309856497720),(799,2596457951153752788642407362625561),(801,3547417),(805,16711360608),(809,3416379),(811,285858029665089361087431941435569057001801773109231646),(817,115153431089379335219609608),(818,106390195001530327400448025),(820,3547421),(821,37783433390984234858635349),(822,3547437),(825,77380661420846271743967328),(830,3449143),(832,3547447),(837,3383611),(840,3547451),(844,277332120402588647808542720046),(845,114912656744545),(846,77380144785897670455730272),(848,125905155538984),(852,3449173),(853,9076622335366153789543),(858,1026909785281298532),(859,74357276726433804014887014),(864,819744202422255670),(865,1116981777828708472),(867,1031440874243145830),(869,9003002020299303198868),(870,3514721),(871,729666712316706840),(873,2150187987981889525463080228667396),(875,132502493880422),(876,16643842089),(878,100616455315603),(879,11678261344),(882,2596457951153642117196159946194992),(883,38388007003777838399291448),(887,945824578021038818609528160318),(890,37783396506507135588933688),(895,999917878962176150),(897,855784546461098086),(903,3383679),(904,4686036011202611183672),(910,64683508779089959310008409),(913,1108016361559580774),(916,1108016365385203814),(918,1108018015256494182),(921,1031448573710205060),(923,1153025969554194590),(924,11437553315291949621286),(927,1148550411298586726),(928,140754199388261),(930,73752887702700670920073420),(932,1071965574308061286),(933,1099004216314462310),(935,1121522214451314790),(940,140754200338601),(941,9445732883617581105248),(942,819752450236145826),(945,140200014766233),(947,16174686366),(955,9003042556543971393668),(956,9445705861470262386784),(957,130307833233629),(960,116559507824724),(962,131403519107230),(976,134151425777812),(983,12819292304),(984,1031443076219175060),(989,108314177724548),(991,983098),(994,968374537145401488),(995,8117540287063797284996),(998,1117021365079736440),(1000,106393699950458326626271264),(1002,98416089661564),(1010,76775866442589394179342468),(1016,968378385771675814),(1020,11678261401),(1026,117112149713044),(1028,9003002018649834406050),(1030,972894628239057046),(1041,108312969625746),(1052,75566866754954021261688934),(1057,1148550411499913318),(1069,63475626724632088833718208372350566502),(1071,2793783),(1072,93696436884974090198638617),(1077,14020102025498824900667),(1079,1067478470845169868),(1080,3416405),(1081,1108009767509737574),(1085,3383607),(1088,3416445),(1091,1099004215441956997),(1093,9445818437714434056345),(1095,1711438235534270523),(1096,9003002018649833939091),(1100,113643639274794002418434104),(1102,3137879),(1103,38690312124033660141101094),(1105,14020097521899533140060),(1106,3449209),(1107,16711876710),(1108,125908645748947),(1109,38690238400128652954697753),(1110,2596457951153752739106110466359328),(1116,1711437685778710625),(1120,125909316288644),(1121,21270224100671354205007912149505785888),(1124,1153058410180837559),(1125,1153054011731607721),(1128,756693258352721960),(1137,100617059377302),(1145,14020102025498824769595),(1147,1711438235668815973),(1160,314474553190503138224532578359),(1161,113643749955258444675719224),(1162,140200014921878),(1165,15839568035),(1167,132502493888648),(1168,11437553315291949621270),(1183,1031448573777354885),(1186,1153025969554137233),(1192,3514649),(1193,96768366002309),(1194,1153054011597389993),(1203,118209782268051),(1204,9408970009754893353000),(1207,93694961032856553415655449),(1209,9076653868811560362131),(1210,4686036011202611159096),(1213,309521886043754414385807376404),(1216,1130507972357013670),(1221,14020102025498824810555),(1222,693273021577830176428195479560),(1226,1153054008510062752),(1228,2596457951153937301134534364561464),(1229,4686036011202275639352),(1230,131956697178221),(1232,819750800968704165),(1234,824246703007883400),(1235,9003042556540749947013),(1236,16442654820),(1241,954846692007223385),(1242,14020102026598940573788),(1245,75566940623001156505100451),(1247,9445818464106203160752),(1248,9445881518900375281854),(1249,316950433490340241070950596628),(1252,968378385771675807),(1253,963853891261898837),(1256,8080475629690918437011),(1257,66195256380948201331654803),(1259,1108003718585311379),(1261,131956697145385),(1262,761199607497760901),(1272,16577233044),(1278,972865490711134341),(1279,1053962173263708200),(1281,93696215524046855152787481),(1282,15237830329843179225155),(1288,128657491853436),(1289,17114259622),(1290,14462751817976563679278),(1292,7969750132551123648656),(1294,12013568054),(1297,100066363891861),(1300,115154464377298079441371204),(1302,9224480056518695936147),(1305,136351455412344),(1307,134152700854420),(1312,38690238310050061995171865),(1319,972894631594631315),(1320,140754200477912),(1321,135252682399910),(1324,12214820918),(1329,11437553315291882373142),(1331,9003074083391570346188),(1334,7969952822023823892628),(1336,963875335832797335),(1338,4949472509238812141884188002558100),(1341,9003042556543971721325),(1344,1085497817693896828),(1358,37783433354948290946965529),(1359,140204444393625),(1365,1031449121452834983),(1366,316951037030890310756991287321),(1370,17114800344),(1374,860287595661549730),(1381,116561924366485),(1382,14020552387111433437276),(1383,8818336396986192953488),(1387,2576106208746360393272029276889094),(1395,38690238463174099734249497),(1396,115457138711690440658608183),(1398,9445818447612454936752),(1408,563012083076833305),(1411,1116993324915392632),(1412,999917328065290387),(1416,761199607497818244),(1421,1117008714118381652),(1422,131955422699664),(1426,16711876791),(1427,140202162446489),(1428,1098976176955883653),(1434,1153061708313092311),(1436,6715371514091954159641),(1439,102763306790159455309299732),(1443,136903761911961),(1444,16107995177),(1448,132506520461478),(1454,16107995257),(1459,74961333771843249326030968),(1461,2596462903820604222816884802338884),(1465,1153054011731837073),(1467,1053967671761666148),(1469,1053962173263577112),(1471,999917878961954963),(1472,9150670558377631498360),(1474,73752887684684622807072905),(1480,9003042556543971393685),(1481,1116985627394588792),(1483,1116981778298609784),(1488,8006850782430895980628),(1489,1117018066141511797),(1490,15301812341),(1499,125358553636981),(1500,73752887684684622807212180),(1503,12544330956260780974100),(1505,1117018612743422072),(1513,135801967935590),(1514,1116983427096051752),(1517,16644374631),(1520,824255500174786723),(1523,4949472509238775234862699766775945),(1530,117109935079572),(1533,1117009816449097848),(1536,1414200106143932451),(1538,564565341644165324059919712296),(1540,125905893925000),(1545,15906668763),(1556,68727060832281),(1557,115464000905005953584685087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2445857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc03c85ab077d 0x29e3c5800b0efa 0x7fc13f843d0a55 0x1a843e289d71612) (w 0x1b42a68267033a 0x1224258878308be 0x82c05385a90cca 0xc0c2158771060e)) (q (w 0x1c2c20088a50d9a 0x51447988ad0e0e 0x15a42bf83eb0c26 0x1e43a8837b0b8a) (w 0x2c3be878b0ee6 0x109c0ff8344814f 0x2e415d80cf01eb 0x1e0c017831500da))) (q (q (w 0x1c0425880f30e1e 0xae42b4857f11e6 0x29c1d282110416 0x1df43c5877300f2) (w 0x222067c3630016 0xd140088471063a 0x109c350861d06ba 0x99c39688a9062a)) (q (w 0x15fc036848f0576 0xd8c10583a50572 0x46e25887828207 0x84406783dd0206) (w 0x1dcc03c80a7074a 0x33e005877d0f16 0x24540ce81f30885 0x181c017826f1426)))) (q (q (q (w 0x1664105878b019e 0x210a067c45f014e 0x24840c1802f094a 0x16b4378887b045a) (w 0x12dc2448569180a 0x1dcc102878b0b0e 0x40e3bf80bd048e 0x40c30380f3005d)) (q (w 0x12dc24480cf0ee2 0x1e43a880a7074a 0x1dcc005877d06f6 0x112c4b440798f16) (w 0x106415383690a6e 0x181c01780f3014f 0x1e4302878b0c26 0xd62067c00b0efa))) (q (q (w 0x29c08c83fb0432 0xae459a8335065e 0x1df42bf848f00da 0x45c30f80790016) (w 0xfea053c45f0236 0xaac3e3853f079e 0x2e410e817f0666 0xd8c42d83150f62)) (q (w 0x1c3c03687710416 0x12c43808783034e 0x1dd41f5898b094a 0x2c3be857f0e3e) (w 0x1dcc3c585c50ad2 0xbc2c180cf00f2 0x15441a240f3814e 0x73412384d30ee2))))) (q (q (q (q (w 0x149402981f70ea2 0x1024270831d088e 0x27fc35081770072 0x16641fa83f30232) (w 0x46e258878300da 0xc5440483330171 0x15fc105836310b6 0x23442264121805e)) (q (w 0x91c06a87510802 0x1c3c08d81210ee2 0x1df4479899b0e02 0x1e2c2e285690016) (w 0x160c06780790ee6 0x3cc2cc80a7005e 0x1ec208dc4b10f06 0x15fc05888910d42))) (q (q (w 0x16b418786f0826b 0x15a43b982470206 0x1752081c5830f16 0x169427d891b005a) (w 0x1c4c440886b09aa 0x1d4408187710242 0x1e0c08d83dd026a 0x2c3be857f0962)) (q (w 0x1dcc3c585c50ad2 0xbc2c180cf00f2 0x6aa016c0f3014e 0xe8c3bf8751078a) (w 0x117c01640a78716 0x2c3be80f3014e 0x2c043a8402d80f2 0xb6016825880f3)))) (q (q (q (w 0x2c0455a80030ea1 0x2c3be8453074e 0x3c4244878b09b6 0x13d2053c02d0f12) (w 0x101402c8573078e 0x33e26d891104c2 0x2a7c30d807909e9 0x3c4244802f01ca)) (q (w 0x14cc44e836480f3 0x13c406780bd08fe 0x23241e38771056e 0xe341d8857309ea) (w 0x163400187511602 0x1dfc03c85df0c12 0x2c3be857f014e 0x12243c584db0f7e))) (q (q (w 0x2e016878901e2 0x1e24016c0f10911 0x158401089a680f3 0x71c0be40218a9e) (w 0x1e0a053c25104a6 0x3ce24c80cf894e 0x1c8c3a483d50571 0x288c17c80da8207)) (q (w 0x6440b5411b825a 0x2084430879e8243 0x984501412d8f72 0x51e2138524826b) (w 0x98a0bec5cf0ce5 0x24c06b418b8826 0x228a049c1370466 0x10843b240d78ad2)))))) (q (q (q (q (q (w 0x18a417582fa839b 0x4a418c85a50ece 0x2cfa0f9c59909c6 0x11e41108299012e) (w 0x34c3b042078afa 0xd8c1638095018e 0x34c04a42118672 0x20a411487a6843b)) (q (w 0x63e058818e843f 0xc52112ca811099 0x85e2bd8177042e 0xe620480850071) (w 0x8a625e80f110a1 0x8a611484bb1099 0x49e5a480f1024d 0x1e94121808f0ed5))) (q (q (w 0x11fc30582b4811f 0x1efc047815d0e32 0x59c2b282c9079e 0x6943d2819f0b1e) (w 0x1f920aec33101e2 0x5743dd83ff0552 0xbc2bd8479055e 0x13b416780f11702)) (q (w 0x1b415d8517084e 0xf3c5fd835c82bb 0x82c19880f10aca 0x57423886b702c2) (w 0x1b42bd81a5059e 0x14f20aec0f11702 0x16e0e981d100b6 0x12f409382af1465)))) (q (q (q (w 0x11e45168bc282c3 0x1b42bd855d02c2 0x59e25e81270db2 0x15ec238821706b9) (w 0xc440cc86de842f 0xe9428b8809089a 0x198c2ec4199856a 0x25c05b83eb028a)) (q (w 0x99c04bc3590dfe 0x11c0cc860b08ea 0xf3c10b81df0ed6 0xae40b385650592) (w 0xbc114857b02ba 0xcc426a86d900da 0x12f409380f11702 0x101444f87be82bb))) (q (q (w 0x44c07441678c16 0x3e433f895101d3 0x2f43df87390402 0x63c3b5838d008e) (w 0x23c3d2802f02ce 0x298a047c57b01e2 0xdec30580b7062e 0xd6c13083f30b0a)) (q (w 0x5dc5fd87bf06ba 0xcc047847102fe 0x155c5e981ad0f4a 0x8a42bd802f02ba) (w 0x2e0419886d900da 0x3e625e812701e2 0x6b4089c2cd0f49 0x17642b2853f0e02))))) (q (q (q (q (w 0x1efc1ae83dd079e 0x5fc0bb8a3317f6 0x11c4198806d0af6 0x15ec133415d89aa) (w 0x11d4023809682cf 0xb241e781df0ed6 0x25e19883d504d2 0xcac5e98183011d)) (q (w 0x3c415c88270576 0x59c04b808f80da 0x14540ae847902c2 0x2e0407c86050b32) (w 0xbc114857b09aa 0x49c07886d900da 0x34c35b40f9897a 0x25c163814306d6))) (q (q (w 0x25ca04bc1a507aa 0x1c3c57487a506c6 0x9fc1f585d90e02 0x182c1578a33077e) (w 0x44c380415d904e 0xf741e785d90a7e 0x25c413815d0f8e 0x28cc5e1806d0f7e)) (q (w 0xabc27d8177085e 0x25e305857b0b4a 0x15445e9816509a5 0x40411f89a08227) (w 0x57413f89d682bb 0x1024089872d0572 0xaac03682df038a 0x15ec27d8bc30b4a)))) (q (q (q (w 0x31c1df415d81e2 0x9fc0a1835916ce 0xd8c29f82c7079e 0x5865fd842f1466) (w 0x50c15c836b06b1 0x159416386b7079e 0x1a4403d80a682cb 0x1c6438b81b30362)) (q (w 0x6b42028ae9113e 0xcc130820502ca 0x135c26f81610f4a 0x6940ae80970f7e) (w 0x1b43a387df0b7e 0xabc2178a331786 0x13ec0bb8bfb0b4a 0x3c436c857b01f2))) (q (q (w 0x12f409382290c16 0x2dc0a4407b805e 0x1a043488a6304a6 0x8140d68ae90e32) (w 0x1e940b2803304c2 0x28cc5e185bf034a 0x2fec2d282af085e 0x1efc017860b02ee)) (q (w 0x8a42bd80f909f6 0x49c07886d900da 0x34c1df4097897a 0xf3c0a18359018e) (w 0x25c1b1853f058e 0x10bc5198bc300da 0x5dc5fd85a5055e 0x1b642bd80f909f6))))))) (q (q (q (q (q (q (w 0x25e07884bd024e 0x1ec04b803905bd 0x15ec07c85a50556 0x12f409380f10db2) (w 0xae420d83488073 0x44c15d87670202 0xb7c0e284090a4a 0x169427d806d01e2)) (q (w 0x40203dc5990af6 0x149419582bb17a6 0x154406886b6812f 0x43c1ed814301a3) (w 0xc7404b842700ea 0xbe404484390572 0x166403d83f306b2 0x2f0c2178bfb0072))) (q (q (w 0x13ec03681a502ee 0x15ec07c85a5055e 0x12f409380f10db2 0x15ec0d2800c8073) (w 0x49c01c84a90c2e 0x15fc09d400d897a 0x226583848a8073 0x7204bc06d0a7d)) (q (w 0xfa402b816d0532 0x137c34584fb0b4a 0x1a9435684d509ae 0x16fc2b8834112f6) (w 0x76102826107de 0xcf42ed82990905 0x3e62b886ad0e1a 0x118c31a845903d9)))) (q (q (q (w 0x43460080a5013a 0x72080c5bf04a6 0x1ce40d781010366 0x3e434086910cda) (w 0x16fc019832506fe 0x76102826107de 0x4240e981f50181 0x6bc0d8810d011a)) (q (w 0x8c402b82530486 0x1a04348866d0e72 0x9842df858f0066 0x7cc53d4033840a) (w 0xcc38688b90bb6 0x16fc1f7801d104e 0x26a442887bf0ae2 0x1d1c3ef846b005e))) (q (q (w 0x12f400688190c2e 0x274200ec6d900da 0x9fc2968b81058e 0x26940638081047a) (w 0x5440ff82191786 0x1b4443848b0eee 0x209a046c20b06c6 0x2a741638339043a)) (q (w 0x14b2060c4d51702 0xd8c036833501ea 0x290430285a505ca 0x3042d28a670532) (w 0xd8c0368a371786 0x30640c83990416 0x1dac06082191721 0x16fc03687bf011a))))) (q (q (q (q (w 0x1b640068617005e 0x214425e801d0f4a 0x9ec0c6401d897a 0x15f400e408d8f5e) (w 0x3c425d80c2803b 0x49a006c00d003a 0x36006801d897a 0x312042c0850a45)) (q (w 0x742060c76703fe 0x724104815f0352 0xd2062c16f08ae 0xd610280570586) (w 0x178a063cbb71745 0x1c3c12883e9097e 0x294380829b0d16 0x2b345b589c3040a))) (q (q (w 0x1cec3e983ef0f72 0x160c07ac83f0b7e 0x61c40985ab018e 0x3e643d812c818f) (w 0xc941c0825b018d 0x65a063c79f1026 0x16c0b6807f094a 0xe1433a845903e2)) (q (w 0x1e0c02f80770612 0x19b431081d51042 0xc94124868b0e1e 0x1c043868543064e) (w 0x1ee44478ae705c2 0x160c288873b0fa6 0x204c1cd85bf030e 0x514030407f8416)))) (q (q (q (w 0x175c38386a90142 0x1862df839b07ca 0x2e942c482450541 0x4b62ae89808227) (w 0xbc4108b270f3d 0x4ee2c185870b12 0x186c41d84b91079 0xc4c37241498c3e)) (q (w 0x1d9c41d899d0c2a 0x7943fc828903d2 0xfac0a4832d09da 0x1d8c3c1883f0b8a) (w 0xa41378a13164e 0x5762ee802e8293 0x94c076810b017d 0xbc06f825b071e))) (q (q (w 0x17bc22840bf840a 0x2ddc091807505d2 0xe7c44589c1128a 0x44c3c181fb017e) (w 0x171409d873b09fe 0x1b34380868b10f6 0xfac2b48acd0e16 0xe7401788210b42)) (q (w 0x2fe01781490f3e 0xba076c419005d 0xb5430e41138b4e 0x1b6403641238af6) (w 0x17341018bc28293 0x48c2bd87cd0232 0xc1429f8abc82bf 0xcbc0af85cf0c06)))))) (q (q (q (q (q (w 0xfb408b848f0572 0x185c0a486d90e7e 0x362bd800d034a 0x70c11080231465) (w 0x57e18c8aec8293 0xae404a80d107b5 0x1d417c8439021e 0x109c18e83f30d96)) (q (w 0x11c4292852d00f6 0x2fd45e1806d0b32 0x57c1598a330afe 0x104c0cc407b8b32) (w 0x4c428b808f07aa 0x246c0bb8b8102fa 0x1ec5fd835306aa 0x214451982b300da))) (q (q (w 0x16640af87890afe 0x1ec157812680f7 0x3c43ed407b8f12 0x3c43b4408f8fbe) (w 0x105401740d18ed6 0x1d1c078874282c3 0x536078814c82cb 0x1c0a001ca9f0005)) (q (w 0x15f4443417d8416 0x6362ad81b6830f 0x2e0201dc0b30075 0x15fc404419981e2) (w 0x6b62a5855e8353 0xc12051c3990145 0xccc52741af8afa 0x6ce2df86ee8363)))) (q (q (q (w 0xcd2075c33301d5 0x4bc27b41b780da 0x7164028a6c825f 0x189a012c0290049) (w 0xe0c54e41d18b5e 0x77e14786d283a7 0x2320f4c5990569 0x15c431f408d84fe)) (q (w 0x7d62b4899883e7 0xc3a104c2130421 0x168c01742118b1e 0x8762d0802e842f) (w 0xba114c5cd005d 0xfb4017422d8b9e 0x8f630d802e8467 0xba11fc5ed005d))) (q (q (w 0x17dc017424b8c3e 0x9562f9802e849f 0xba08bc117005d 0x140c017425789fa) (w 0x97e2f8802e84bb 0xba131c5f5005d 0x103c017426584de 0x9be211802e84cf)) (q (w 0xba13ac41f005d 0x9cc017427184e2 0xa86205802e84e7 0xba152c513005d) (w 0x17fc01742a7883a 0xace2fd802e855f 0xba15ac5fd005d 0x177c214402f8bf2))))) (q (q (q (q (w 0xafe2ef850c856f 0x9e2033c5df00cd 0x131448d42798bbe 0xaec24681e5057e) (w 0x1b41e380f1059e 0x16613080588583 0xae201fc3ab007d 0xa84017835101da)) (q (w 0x52c3a242c380de 0xe344c6414b865e 0xb361f986ca858b 0xcbc1d280ed0dfd) (w 0x72c3158a1485a3 0x7542b58c0108fe 0xb86130868b0e1e 0x51a172c4071375))) (q (q (w 0x43c4e9414783ee 0xd34110410f8022 0x7de106857f05ca 0xabc15d826f0571) (w 0x1d9c3ae8273080e 0x9be08b824b0466 0x8a4177c2930575 0xbe61198559045a)) (q (w 0x26840cf81f707ed 0xbc13883cb086a 0x26fc29582f90566 0x8cc125811704de) (w 0x20fc0c0876483ef 0xae413483fc8303 0x9be203820d0576 0x78c1fd84470511)))) (q (q (q (w 0x9be295826f033e 0xfcc172869b033d 0x9bc1e6852b0afe 0x3443058aac85f7) (w 0xbfe42887bf104e 0x1ca217dc2fb07f1 0x67c09b840706e6 0x10fc14481e304f2)) (q (w 0xf2c1e682fb088e 0x67e29581f704de 0x209c06885bf03a5 0x1c7437341f790a2) (w 0x243e680111422 0x14440fb426f8026 0x217c5df427981e2 0x1f0441480a1026a))) (q (q (w 0x9e4373876d0f4e 0x209c1c180d0826b 0xbee07885111396 0xbee17d84d50269) (w 0xc1612282470ea1 0xc261828b390ea5 0x27fc3e6824916f5 0xc4e124800a861f)) (q (w 0xc5618984b10ec9 0xc5418bc01d0f11 0xbc418784e101e2 0x99415a430f81e2) (w 0x129c0364315842e 0xcae2be820b0aca 0x14aa196c4a706c5 0x9ac13d831d00ce)))))))) (q (q (q (q (q (q (q (w 0xcb4195426b8f5e 0x1d4418287531826 0xf341e780f10ed6 0x11a4144427b861e) (w 0x27240d0876703ca 0x1594036826b14a6 0x304c2d4857d035e 0x1e94105831504f2)) (q (w 0x16643c488190486 0xf341f9827b0626 0xc3c16e83cb079e 0xff20d0c4d501e2) (w 0x6c09e83b307a2 0x20f424e808884f3 0xf2c219819913fa 0x7fc29080cb04f2))) (q (q (w 0x3c41788507050e 0x18ba13cc59902aa 0x66415b883d093a 0x99413683cb0866) (w 0x93213dc0f104f2 0x64600809d0002 0x1c1c34586a9067a 0xc942ed897b0e02)) (q (w 0xeb440c88270ae2 0x9ec00d837b0766 0x1ebc2df831d0f7e 0x1e9413c825b04ca) (w 0x214406f84d507ba 0x166407887470fbe 0x5b4080400182aa 0xc04048874b04c2)))) (q (q (q (w 0xcf405282990536 0x1654192849506ee 0xdec1d68323104e 0x8142cc87470fbe) (w 0x3c442885710786 0x6241b040198d16 0x37413881e314c6 0x14c09780b700ea)) (q (w 0x148418e82891432 0x1aa400c801b0a2e 0x1c34383887b0cda 0x15f42b885db0e02) (w 0xf3c1f98c131032 0x5543c484d507ba 0x16643df85c50446 0x100a00cc0f110a2))) (q (q (w 0x14845c28289025e 0x15fc00d880d020a 0x6641fe83b30162 0x5542cc82f10032) (w 0x6ac06e40198446 0xff440680390272 0x641e584330332 0xbc40aa80010446)) (q (w 0x607887890342 0x61c0d786ab05b1 0xf3c1e68c130122 0x15f404b4039842e) (w 0x55409e8286812f 0x3762cc826a813b 0x37414380cb0139 0xf446098039012e))))) (q (q (q (q (w 0xbc41fe82dd079e 0x12f400040398b32 0x6d429540018016 0x25411b8440813b) (w 0x27436e81111772 0x293a04ec1fb0b32 0xb6c2b2809d087e 0x15fc0c681730432)) (q (w 0x132416e803b0416 0x427084c7098a 0x27617882dd07fa 0x274065c17b09d1) (w 0xaba04ec00105e2 0xa2424f843704ba 0x1f206ec59904ca 0x40d280f1094a))) (q (q (w 0x4040cb81bc8203 0x27604e800103f6 0x14ac0e1831d00a1 0x4be0fd80008203) (w 0xbe4048823305dd 0xf3437f40918226 0xa4209cc2930572 0x8c08087770152)) (q (w 0xaec2ab85470e96 0x1d409b81330272 0x111c18e843f0512 0x70c036852b086a) (w 0x16640de8191032a 0xbc400084e1025e 0x1dec054c00102f6 0x2cc4028b84825f)))) (q (q (q (w 0x5e41fe81c30afe 0xb6c0d883fc8267 0x148421f81030266 0x2a400082f11196) (w 0x2a62cc812f05ba 0x254c223831f0345 0x42cc81fb0a56 0x40e00380a9013a)) (q (w 0x4be3b682470f4d 0x4ce1fe80b10559 0x4de139827100e9 0x55409983b307f9) (w 0x416e84e10273 0x5cc080413d85e2 0x166408181b105b6 0x40e000813d03f6))) (q (q (w 0x40c09ec43f0a55 0xb742cc81fb07fa 0x2dea081c00105e2 0xfcc29787cd048e) (w 0x78c00381a28313 0x13a40bd8b510202 0x11a40fd85990512 0xbc42cc818d83f6)) (q (w 0x40c054809d0002 0x6864608732832f 0x230423c818f0561 0x13a42be81bf00c6) (w 0x40c06581970152 0x682054c2f10002 0x40e0c781e100c6 0x19c0e0804f026d)))))) (q (q (q (q (q (w 0x8c399419783ce 0x40c0c48aab08f2 0x70c0de80f10afa 0x32c0de81e509d2) (w 0x27405484c50a32 0x1e2a000c2f10002 0x7943f8409d894e 0xe403381f704d6)) (q (w 0x25c03e81a501ba 0x146426a85110416 0xf341e783cb09d2 0x1f3428a83f303b6) (w 0xe607882f1098a 0x1f7c13080a30069 0x19a4380868b0e8e 0x176c38386a90e1a))) (q (q (w 0x21442e280a10ae2 0x146a054c4d501e2 0x164c12d822b007a 0x97408b821d093e) (w 0x14640e988270152 0x176c380887b040a 0x21442b887bf0b8a 0x40a054c4d501e2)) (q (w 0x1dac00c81a18196 0x146400083dd0152 0x76c1e683cb09d2 0xbc426287cd07e6) (w 0x3c401c87a50a2a 0x146426281a08033 0x2a625e800a8073 0x131427480390032)))) (q (q (q (w 0x129c350403985e2 0x23043738119022e 0x28440088b7b0746 0x13541ee83f30012) (w 0x131417884e90002 0x1e820d8c0390032 0x15f405a82d902ee 0x6d65a8845e816b)) (q (w 0x37412e81170346 0x131417884e90a32 0x2d4404e40dd8032 0x4d204ec06703ca) (w 0x1b404b8a2d07aa 0x2762be86e7013a 0x181c06b830d0ea5 0x272c3b6875516fe))) (q (q (w 0x37404e837b0736 0x13b400084d507ba 0xf2c0ed801909d2 0x6c41fe83cd079e) (w 0xbc428a84c50072 0x1c06e400f801e 0x6c41fe800f016a 0x131417884e90072)) (q (w 0x8c60480a8813b 0x642be80670e96 0xff400780b502fe 0x13a401c81b10a32) (w 0x3e04e84c505e2 0x3c0f281b5084d 0x6426282f109d2 0x4414a8416801f))))) (q (q (q (q (w 0x2c42bf80090026 0xdd200cc3f30766 0x24201cc3a507aa 0xf74078803904de) (w 0x64007800109aa 0x4414b82950526 0xbc41f980130012 0x4c00882970092)) (q (w 0x3c17880090526 0xae4396400987e6 0x1324105836304d2 0x22008c009098e) (w 0x1d740cf40138e5a 0x2cc5c28bb9123e 0xe9419782e505b6 0xc442bf85990572))) (q (q (w 0x138400782f10026 0x4400484c70992 0x138400e800a8023 0x2cc59440138012) (w 0x4c2bf86d705b6 0x2600480110aae 0x4c0fd813d0389 0x3c004820f0156)) (q (w 0x8c08040098b32 0x40c0e1857d0e96 0xff416e80cb09d2 0x166400782f103f6) (w 0x24c37f40118012 0xac082822105f6 0x15f43a587770046 0xf54538401380da)))) (q (q (q (w 0xb642b2858500a6 0x5fc0bb82150432 0x15f4036801308e2 0x4dc3d783cf079a) (w 0x10fc14483fd1826 0x148421a8447063a 0x76c00082f107ba 0x600885990012)) (q (w 0x28b400d83d50779 0xff405a83cb079e 0xbc4078806d0afa 0x85410c810e8027) (w 0x5dc00983fd05b2 0x1d9c314800902fe 0x13842cc80010a56 0xc42009c2f1001e))) (q (q (w 0x28dc110875d0aae 0x1d2c3bb802b000e 0x242be806d0026 0x1664000852b0022) (w 0x24178886f001e 0x3c425282768003 0x1f40c640098002 0x3c17880f10f12)) (q (w 0x1b6425280010b32 0x24270800101e2 0xb740d08c128013 0x4e42708018801f) (w 0xbc40fd800f07fa 0x4078800917b6 0x3b410e84c28003 0x3b410e802e8013))))))) (q (q (q (q (q (q (w 0x4621f8954801f 0x2f82009c3551595 0xe940a5401982e6 0x82408880948037) (w 0x99415282888073 0x45c12582b28093 0x24625e878a80a7 0xae2049c2c70221)) (q (w 0x8a404ac2bb001e 0x8cc27d84e70542 0x12b441e409d80da 0x1392055cb5d03de) (w 0x83c3ea40b38002 0x4dc17c8052816b 0x20ea029c233022e 0x35e07880cb9602))) (q (q (w 0xeec05781cd1041 0x229a057c83f0af2 0x57206ec3af0942 0x1d941c880dd0082) (w 0x1c1c35480af01ae 0x204c11783ef0bb6 0x3c44ce883b0b56 0x10641f87b90b8a)) (q (w 0x2be078899d0195 0x2bc2b984a10a1d 0x20ec02080030eca 0x5d2020c0f1107e) (w 0xec35a80d3094a 0x7e403080191026 0x2084124878300be 0x82c1d081070e22)))) (q (q (q (w 0x1c1c45283030f3e 0x15a430987b91316 0x5f200cc041107a 0x10441e803b894a) (w 0x17c25e878280bf 0xc0c3cf801904ca 0x184c4c58707114a 0x1ee4020883d0ad2)) (q (w 0x10425e883c8033 0x1240fd81d680bf 0x1e0c0be81930dbe 0x99410b8a5300be) (w 0x18600c8041107a 0x304c227801b056d 0x23418e857f0166 0x9f4020883d00fe))) (q (q (w 0x20f45ae826d0f5e 0x20f43c1803b0082 0x1e7c03080190082 0x6e020883d097a) (w 0xee02084a51079 0x204c378821101f1 0x37c30381810c6e 0xe8c12382230f72)) (q (w 0xba418e805280c3 0x18403fc1170a56 0x10441e81fb0076 0x7f201dc01b0032) (w 0x20ec4ce86110746 0x91c2c487830076 0x1ee400d8041107a 0xe8427f401b803a))))) (q (q (q (q (w 0x10441e82470b12 0xec03082a48077 0x1ee4020883d0036 0x5f44ed87828077) (w 0x10441e827f03ae 0x642cc803b0f3e 0x2d7441e40198036 0xa9c143401b8082)) (q (w 0x13fa01dc24b055e 0xe1c11a4061870e 0x4ec2838613017e 0x1ee42e28041107a) (w 0x7ec00c87650496 0x2fa057c05f0f06 0x20f409d861300c2 0x643b287b90082))) (q (q (w 0xbd44aa40618496 0x3bc1d6802500ba 0x544030831d0c02 0x7ec057813704e6) (w 0x1d94125805f0f06 0x93c227405f8032 0xbd4179852900c3 0x3bc1d6802500ba)) (q (w 0xc7412287830c02 0x4dc139879f03fe 0x92c020883d04ca 0x33c08b402582aa) (w 0x20f4283803b03f6 0x16a012c0250082 0x19dc0e181f102da 0x424053806509be)))) (q (q (q (w 0x13c0e581c7021a 0x8143c1825104a6 0x1e7c03b81ff048a 0x1cec12d8265026e) (w 0x1a2c2e285110fa6 0x262c386866d0e02 0x9430987b90ad2 0x20f400c876500be)) (q (w 0xe1c3e8403b8082 0x1fe412e80bf055e 0x1b341f58289027e 0x1ee42b4898b0e16) (w 0x17c01286130496 0x10441e80190eca 0xd8c27940258076 0x1e0c12280f30f3e))) (q (q (w 0xec01281fb0ece 0x1d94020883d00be 0x743c140258032 0x1e7a027c1fb0077) (w 0xfac01d8029034e 0x1cec02785070f72 0x1d94020883d0fa6 0x1ee2027c0250032)) (q (w 0x1e7c3e9873b034e 0x20f400c87650052 0xec1f580250082 0x72c16b84f88077) (w 0x7542f281b30c42 0x1c3c354856b1802 0xc9c19484a50d16 0x223c07a87010e0e)))))) (q (q (q (q (q (w 0x6ac40983ef072e 0x4ec2b487d30e76 0x9430385bf0a22 0x13c12d8041107a) (w 0x1e0c014879f040a 0x1d9401d87b9003a 0x201453a405b8032 0x31c2bf80b10766)) (q (w 0x1e0c014805b1042 0x94020883d003a 0x643b2803b009e 0x1fa00cc83f0036) (w 0x39427a401b854a 0x7ec00d4025854a 0xc5407680d88077 0x238c11d812d0426))) (q (q (w 0x85c0a786df0326 0x10613282a50052 0x13e11982290585 0x176a02dc1530d39) (w 0x56418b405f9452 0xb4408d844c80cb 0xe3405d407f81da 0x3a057c0bd058a)) (q (w 0xfcc3e682290542 0x3e1d2807f07ea 0x8cc11482a10565 0x2ee25880188167) (w 0x126400d406580ca 0x941bf875e817f 0x55c1bd81250ed6 0x9940208736818f)))) (q (q (q (w 0x31c3b040cb854a 0x31e0ab837b024a 0xc9414f83ef00bd 0xecc1db8819104e) (w 0x6426e856f024a 0x12b406840cf82ae 0x1efc2e28019019e 0xa9c0658137018e)) (q (w 0x2942065c06501da 0x55421d876b01ca 0x19415280cb0e6e 0xfc405340cb854e) (w 0x1d040a640cf8396 0x366152882701af 0xa94012837d03b5 0x27742e5858081bb))) (q (q (w 0xd641ee80fa81df 0x8c45fd867d100a 0x1dc07781830322 0x112410287470fbe) (w 0x125c5c9857f034a 0x69422485950ade 0x2014013849281df 0x9e2bf8bfb0d86)) (q (w 0xd2c2b281690379 0x10cc013820d0a3e 0x55c00c80ef0872 0xea013cb930afe) (w 0x3b401380150936 0x20640d28449017a 0x64153807306fa 0xdf440c81430b8a))))) (q (q (q (q (w 0x171406c80dd0222 0x98c127825f0f7e 0x58400c825b026e 0xa9c07680db00ca) (w 0x2942013c0cb01be 0xa9407287370876 0x6542c040d9854e 0x126c11981ad04ce)) (q (w 0xa2436f84370876 0x209c1be8819054a 0xa9c03987bf0b8a 0x32c01380d901da) (w 0x122013c01900ca 0xa9c03980270082 0xa9406b402780ca 0x16c25680148083))) (q (q (w 0x9c09b82a5075a 0x2062024c01900ca 0x31c09283b30cd6 0x15bc3b58049104e) (w 0x69400c804100fa 0x171409b815700ca 0x38431940498f7e 0xa8c315833f02e2)) (q (w 0xbf40538367022a 0x5040e481cb038e 0x10c334825104a6 0x1c04386870b0d16) (w 0xfbc07d85db0d52 0x8142e2856f0142 0xf4007404389ba 0x10c40c857f0012)))) (q (q (q (w 0x11243a387df054a 0x1efc0d2804100fa 0x942004c0df00ee 0x19f432980fb019e) (w 0x6ea007c5c50cf6 0xc6c04080eb1726 0x126c0274043889e 0x60c02183f50312)) (q (w 0x2064007896f0462 0x209c05e859506fa 0x81402480df0012 0x1cc03b81570b8a) (w 0x96c13981370f7e 0x1d1c3ef856f054a 0x9c020807d0892 0x2603281a50032))) (q (q (w 0x25141d682e70ef1 0x3e0aa828903f6 0x1f343ad837b02b5 0x8cc05982b5045a) (w 0x176c380837708aa 0x16542b7832507de 0xb3409940438b8a 0x2c42bf875b089a)) (q (w 0x1efc02188190766 0x1cdc26e800f104e 0x1124152876b02aa 0x69400c80270082) (w 0x4aa007c00900ca 0x2841f78399053e 0xfd403f40438ade 0x10c40c4049874a))))))))) (q (q (q (q (q (q (q (q (w 0x8a43e684dd0092 0xad42a485bd045a 0x10403e82a5043a 0x1940d28019004e) (w 0x12600780df0012 0xfcc3e684a10165 0x2fea027c321089e 0xd74167805b8322)) (q (w 0x2c7415a85590ab6 0xfd4285844f0466 0x7e400a804f05aa 0xa94157828903f6) (w 0x1e14567404f8afe 0x13c0a786df02ae 0xa9406f82af0572 0x1efc2e2837d1032))) (q (q (w 0x240078049104e 0x19400c80270082 0x12ac05f80148013 0x642558008801f) (w 0x540fd80be804f 0x240328019004e 0xa9423384448013 0xfc012881b01ca)) (q (w 0x125c28e402590a2 0xa94428814d004a 0x9cc039800e804b 0x640328009004a) (w 0x7ec2558014804f 0xfe15280250512 0x9401f8283001d 0x640328009004e)))) (q (q (q (w 0x1e9407887a28013 0x2f9c5dc81c2801f 0x9e24d8018804b 0x109410d820317a9) (w 0xbc03780690386 0xbe427480530102 0x1494174852b1826 0x3c4125811703f6)) (q (w 0x2c01382330012 0x9c28780aa8013 0x8f4055403f8012 0x1fe2004c009007e) (w 0x1c4082807308de 0xfe1d48bb917ce 0x5e410d820305b5 0x1cb403781c30572))) (q (q (w 0x13a402982f90102 0x7ec29282e90a56 0x8cc12586d7022e 0x2d740044041804e) (w 0x2132004c00b0082 0x30a020c85101e2 0x22024c84b0006 0xb843df4009803a)) (q (w 0x17c19181710a86 0x23c1c88037053e 0x1c1c35484dd02ca 0x175c38080270b1e) (w 0x642b783eb0b7e 0x7600480410c16 0xfc5d08ae90f7d 0x20642bf8805004a))))) (q (q (q (q (w 0x9c36b8b97003a 0x1c3c078807903f6 0xfac2df85d70e02 0x2430580190ade) (w 0x112200ec1270082 0x124078801d024e 0x1efc10282e0803b 0x962c78165011e)) (q (w 0x16fc01bc4dd0085 0x64020801d01a2 0x22c1bb403f8012 0x27c012863108aa) (w 0x171c02b8c01023a 0xfc3df82610132 0x59404784490b1e 0x41c1f5814501e2))) (q (q (w 0x1a2c2b7801d01a2 0x1c3433487010e1e 0x24020860b11ee 0x7ac1b3403f8032) (w 0x26423d809f0c56 0xfac0a280c51856 0x19a4380870f0d16 0x19b426e816f03da)) (q (w 0x2430588f70e1a 0xfc021c7bf0032 0x3440b2808f0082 0x10c020403f803a) (w 0x74068803f0912 0x7605d808f02ca 0x2f9a01fc0bb0081 0x17a021c0b1100a)))) (q (q (q (w 0x3243614049864a 0x2e5c1d680ff0372 0x209c1bf8048809f 0xfbc24d86d7009e) (w 0x6426e856f053e 0xfc0aa80090b7e 0x412024c01d01e2 0x15fc1d980b10086)) (q (w 0x55407880491032 0x49c0054043803a 0x2ec078876b0086 0x16fc01b80188087) (w 0x260218009007e 0x15fc1ad8bb90291 0x3ac4114037900a 0x15fc1ae815f0292))) (q (q (w 0x10e0788bfb100a 0xdc02180010021 0x3c40fd86d717f6 0x12d400540118b32) (w 0x2440c80270022 0x12c400c801d01e2 0x15cc12040098032 0xfc00e80e71096)) (q (w 0x2424484b30012 0x2600c84ad0032 0x94a008c5730a69 0x19fc329895101d2) (w 0x2f4100896f0cf6 0x8141218047071a 0x91c3cc401984c2 0x11ac004401d8ebe)))))) (q (q (q (q (q (w 0x287415486c0804f 0x1dc449f817b0dae 0x1224036857b048e 0x11411340378012) (w 0x5ec3b8871f015e 0x1d415c811f0cae 0x7a4226831d074a 0x13ec0a384010dbe)) (q (w 0x170426a83d303b2 0x1c3c32188810bd2 0x1bcc1ee83f107c6 0x16b40fa86f10df6) (w 0x181c0c285990746 0x15a42bd85bf0b06 0x22aa01fc0090912 0x13541d18613060e))) (q (q (w 0x7fc5b9801b0a56 0xfc08b824b00a6 0x12240368123006e 0x2fec110401b8012) (w 0x24fc0bd86d71466 0x15ec244801b0f12 0x27200dc00900da 0x6a01bc4790556)) (q (w 0x16c588401b896e 0x24fc0bd8a330442 0x1b42bd801b0f12 0x12f400dc00901be) (w 0x1ec2908130807f 0x11e41f9833106a6 0x212c008811909f6 0x2fec0bb806d0af6)))) (q (q (q (w 0x30a442540438012 0x1260068008808b 0x1f0200dc01b007e 0x4c0d4403f87b2) (w 0x8840b38191069e 0x11e405a8b110556 0x1b42bd893f02f6 0x118400440138012)) (q (w 0x37c009809080b7 0x1b42bd80368027 0x20e415c40378012 0x45c09182f90576) (w 0x24119806d0af6 0x6c009885080bf 0x6e0d387548027 0x8e4367820f0441))) (q (q (w 0x24fc0bd8b110322 0x196004806d0af6 0x1dac03284bd0ea1 0x18c28f84c080cb) (w 0x1b42bd893f02f6 0x1dc2034c0090162 0xa74171406f897a 0x1a6422d802509be)) (q (w 0x171c25d81cb0216 0x94c23f81d501aa 0x1a2c38780570ad6 0x182c2df87010e12) (w 0x984102858f0e8e 0x32012c3eb0f7e 0x194034800b097a 0x2a2006c0090026))))) (q (q (q (q (w 0x24a009c0090596 0x2d9c069814304da 0x2fec51b817f1786 0x15e004820b0af6) (w 0x5ac1408427039d 0x15c0bb819b08ca 0x15ec19d8b1b104e 0x24105836300da)) (q (w 0xd1418e81e880af 0x1f3421383f30592 0x28dc39682bb1786 0xd7c08380430572) (w 0x15ec009876b00ae 0x144410582cb06c6 0x10e004806d0246 0x2202bc57b0011))) (q (q (w 0x15f400440658aea 0x1d60bd800880e3 0x2203bc4770011 0x5dc004407988e6) (w 0x1fe0bf800880f7 0x22040c4790011 0x1d64004408b8f62 0x24e5a88008811f)) (q (w 0x2204cc2df0011 0x246c004409f8eee 0x2ae5e18008814f 0x22057ca670011) (w 0x1d3c00440b39812 0x2ee27d8008816b 0x22036c06d0011 0x61c00440bd8596)))) (q (q (q (w 0x3160f08008817f 0x22063c8a90011 0x18c00440c98d8e 0x32e0df800880c7) (w 0x22067c3350011 0x66400440d5836e 0x366142800881af 0x2206dc1af0011)) (q (w 0x59c00440dd82c6 0x386094800881bf 0x22013c02703bd 0xa2c00440b98172) (w 0x3a6103800881cf 0x22075c2250011 0xb0400440218042 0x3be0c7800881db))) (q (q (w 0x2204ec09d0011 0x1ccc0044097812e 0x3d6460800881e7 0xafa004caab0011) (w 0xb3c15d819d099a 0x12207cc36300da 0x3405e800b0026 0x1b44b38872801b)) (q (w 0x1d4076404986c6 0x143c29d823d01ba 0x37607c823e817b 0x31c29d85650576) (w 0x2f4592820b0686 0x15c00680f1078e 0x12f412c400d80da 0xa9401d803680af))))))) (q (q (q (q (q (q (w 0x1bc41bb87aa806f 0xa3c14686130606 0x15a43c885890eae 0x1bc201dc00d0fbe) (w 0x16241d185ad140a 0x181c3c882470ad2 0x3b600687570fbe 0x1f7c25e80370ee9)) (q (w 0xde076803b001a 0x1d401dc4bd0ee9 0xde00687df006e 0xaec07582750571) (w 0x35417c8085005e 0x1b4426824b022e 0x1f8c00640858466 0x12dc3ed4037806e))) (q (q (w 0x1f7c3f185690086 0x15a021c037001a 0x343ef820b00be 0x25a01bc043006e) (w 0x14ec06382bb01ba 0x1b405e8343164a 0x1c02021c3c701e2 0x10c01b405f87b2)) (q (w 0x1f7c01d8069006f 0x2c1c17b400d801a 0xdc001800c8077 0x1ecc02f88b8801b) (w 0x25d4006806d0f32 0xde1ea860d0ad2 0x10e03880750175 0x1bc41ea806d007d)))) (q (q (q (w 0xdc40d87a71226 0xde3068583001a 0xdc2428975043d 0x10c0544037801a) (w 0x1c6c00d8752807f 0x28143548b3f0142 0x14041f287010e0e 0x18342c185690b7e)) (q (w 0x20414c800d1366 0x4bc038806d00ea 0x13540068309003a 0x33407e401b807e) (w 0x31402683b900e6 0x1fe414881b9015a 0x1d40ca81910102 0x3403680c900c6))) (q (q (w 0x6c054803f80e2 0x1bd43d9401b806e 0x21201bc61303fa 0x14c061404d896e) (w 0x83c148804b096e 0x1c1c35480e9041a 0xfac01b85d9003a 0x13542c4804d0c26)) (q (w 0x10c176800d1366 0x1c403680750102 0x1d4c30981f2803b 0x743cc87a714b2) (w 0x20426a89b30532 0x1b403a8043007e 0x76038801b001a 0x1e0201bc2450015))))) (q (q (q (q (w 0xa6403c404b801a 0x226437a847d09aa 0xe4c038806d0c26 0x1c4025804d07ce) (w 0x7403780370b12 0x1aa459f401b8036 0x176c1ca80a10e0e 0x135414c85c50ed6)) (q (w 0x10c04087bf007e 0xf94036807100ea 0x6c40c88510ae2 0x944da401d801a) (w 0xf943d287df0c16 0x3440c88510ae2 0x9600d801d0f12 0x2bc017827501ad))) (q (q (w 0xaec06782b905f2 0x3403681170496 0x94017c6170466 0x6c00e878900e2) (w 0x45c08980948037 0xbe200ec23300da 0x1b408b8113019e 0x2ca00ec01d0a92)) (q (w 0x340fd80f30046 0x1c403a806d0102 0x20a012c0570047 0x76c3be85990972) (w 0x160c1cb81f4807f 0xfc30383ef0b7e 0xdc006801b004a 0x244012806f004a)))) (q (q (q (w 0xa9404e4025804a 0x1d404082ed003a 0xde021807100da 0x6c012801d00ad) (w 0x1b41068120804b 0x5c079403f80ea 0x1c3433480a1006a 0x13542ed87010d16)) (q (w 0xfbc2b885bf0086 0x1d4006881910a2 0x1e943df826100da 0x5e01287470fbe) (w 0x2e5c15c89f10575 0x5c3b58155009e 0x139c26284cb007e 0x10c040802305da))) (q (q (w 0x9400d806d00ea 0x1b7c0ee401780e2 0x51c18c80e105d6 0x4406b80af00f2) (w 0x6c006806d1096 0xcc3864023804a 0x13541f780190bb6 0x1f7c3a3806d015e)) (q (w 0x1c442885bf0ae2 0x1efc00b87890f4a 0x3401288190ed6 0x12ec011401985a6) (w 0x5c3c480710032 0x2940134019804a 0xc8c24a83770396 0xc941bf8c010ad6)))))) (q (q (q (q (q (w 0x1c1c413868b0d52 0x42ed818b0e02 0x212c00880af09aa 0x15c42c7874700da) (w 0x6c0aa80710b7e 0xfbc3d287bf04c2 0x9440c88510032 0x1e2425d82d3001a)) (q (w 0x302011c025002e 0x1fc05580e1172e 0x35c05d80af014e 0x34036884b0022) (w 0x6c0aa8071004a 0x1e2400c80230976 0x185a008c025002e 0x9400d8011003a))) (q (q (w 0x6c00880370f12 0x4e0098011804a 0x38a00bc2c903d1 0x51402380a30062) (w 0xe200cc3910142 0x300400c876b172e 0x96c13687bf1856 0x2ac5b3833701a6)) (q (w 0xc8c074807b00fe 0x1a2c38786430d52 0x1c043868707104e 0x1b430588b9057a) (w 0x1c403e87df0446 0x20641c883e50ae2 0x441058013001a 0x44038807d005e)))) (q (q (q (w 0x6600988510026 0x28dc079802b0101 0x1c4008800d00da 0x21c070805c8037) (w 0x1b7c1a2831d03fe 0x2ac02a8049033a 0xd8c2cc801b00fe 0x4c00c807d034a)) (q (w 0x4403e86170022 0x5c06b401b8026 0x1b418e808d0002 0xec105808900e2) (w 0x441b180bf0026 0x6403e801b0c2e 0x2ba008c0130022 0xaec0e882d5098a))) (q (q (w 0x30a43af4013968e 0x12ec00540179036 0x136c580809b0033 0x2d403a80188037) (w 0x1b24438833f0532 0x1db405081450cca 0x30c00b83e70036 0x39c30280f1001a)) (q (w 0x16dc1bd85b3047a 0x4c0088065078e 0x3403685b30b6e 0x3600883c700ca) (w 0x194072823d0b65 0x4e0f280668023 0x128c22480590f7d 0x65a00bc571001a))))) (q (q (q (q (w 0x7ec14485bb04ae 0x1fe200cc00d0496 0x7ec00c85bb04ba 0x1da00cc00d0496) (w 0x18200dc0d70132 0xc744aa852b0002 0x60fd82a5026e 0x265200ec4a50019)) (q (w 0x55415280150002 0x8e254800c802b 0x9600684a10081 0x10aa013c2470309) (w 0x1c542b581d515ae 0x19fc33e86530d9a 0x98446182050cf6 0x162c30585bf07d6))) (q (q (w 0x37a015c00d028a 0x31c1bc85530aae 0x298c05b83710782 0x98446184010056) (w 0x24c0c187bf05fe 0x16fc2c5803d00ea 0x51423a83eb0c16 0x3401387df0e8e)) (q (w 0x74005800f01a2 0x34250802d0912 0x36410680de801f 0x20404f82910162) (w 0x1c424480cb01ea 0x34005806300ea 0x3400784a1004f 0x32007c00d0952)))) (q (q (q (w 0x8405c40138026 0x4c0808005003e 0x16c04981fb0166 0x12242cc800b00ea) (w 0x34250800f00e2 0x1425b8026800b 0x4c00b88188027 0x9c005807501de)) (q (w 0x1600780050c96 0x12007c30b0019 0x7402040058046 0x1600684a1000a) (w 0x882000c27d0001 0x1ac07b80510042 0x2cc000849f0512 0x92c038807503f6))) (q (q (w 0x92c022876a8003 0x4e00e8005047a 0x8b412e80db0345 0x24c0fd801b0b76) (w 0x1d400e807100b6 0x341978005043a 0x36c12a8288802f 0x8b4198808b01ee)) (q (w 0x7400b801b077e 0x1c403a805b011e 0x16ec12e81a30166 0x34049800503f6) (w 0x5c003809e802f 0x16ec12e81a30012 0x30a4244809303f6 0x1d4009808f0ed6)))))))) (q (q (q (w 0x7400280710016 0x1e00684a9001a 0x1c008801d10a1 0x45ed4007800a) (w 0x14c40068005000e 0x2a000c00d003a 0x128400740078952 0x2f6a000c00d0002)) (q (w 0x3400080050032 0x26006801d0a62 0x3c400184a10185 0xe00680010012) (w 0x14288801517b5 0x3400080030c96 0x4001864b0a62 0x1122000c00d003a))) (q (q (w 0x400e82230046 0x16614800e8007 0x16ac00284a101a1 0x92002c00d0006) (w 0x1600280030b56 0x140008029000d 0x15cc1a14005801a 0x280010006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h14 h22 h36 h52 h92 h93 h94 h100 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2445857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4125,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1231 u86 86),Z2382,Z3262⟩,⟨(R u71 Z367 71),(R u96 Z1641 96),(R u52 Z2595 52),Z3579⟩,⟨(R Z596 u92 92),(R u101 (R u71 Z1997 71) 101),Z2839,Z3873⟩,⟨(R Z913 u86 86),Z2226,Z2999,Z3992⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u90 Z1338 90) u92 92),Z2424,(R u96 Z3300 96)⟩,⟨(R u14 Z453 14),(R u36 Z1727 36),(R u52 (R u36 Z2653 36) 52),Z3677⟩,⟨(R u7 Z710 7),(R Z2060 u100 100),Z2901,Z3900⟩,⟨Z966,Z2242,(R u121 Z3037 121),Z4045⟩⟩,⟨⟨⟨Z155,Z4157,Z155,Z155⟩,(R Z1392 u92 92),Z2473,Z3338⟩,⟨Z515,(R u52 (R u36 Z1830 36) 52),(R u37 Z2719 37),Z3755⟩,⟨(R u14 Z759 14),Z2140,(R u57 Z2926 57),Z3930⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2275 u100 100),(R u57 Z3110 57),(R (R Z4063 u93 93) u126 126)⟩⟩,⟨⟨(R u7 Z315 7),Z1566,(R u121 Z2519 121),Z3433⟩,⟨Z564,(R u37 Z1910 37),Z2780,Z3824⟩,⟨(R u65 Z840 65),Z2191,(R u121 Z2943 121),Z3952⟩,⟨(R u71 Z1169 71),Z2335,Z3232,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4129 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1253 57),Z2394,Z3266⟩,⟨Z387,(R u96 (R Z1657 u92 92) 96),Z2639,Z3587⟩,⟨(R u14 Z602 14),(R u36 Z2022 36),Z2850,Z3877⟩,⟨Z926,Z2230,(R u57 Z3003 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4145 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1363,Z2434,(R u96 Z3310 96)⟩,⟨Z470,Z1732,(R u52 (R u36 Z2657 36) 52),Z3710⟩,⟨(R u7 Z720 7),(R u57 Z2074 57),Z2909,Z3913⟩,⟨(R u52 Z977 52),Z2253,(R u121 Z3041 121),Z4049⟩⟩,⟨⟨⟨Z178,Z4161,Z178,Z178⟩,Z1414,Z2479,Z3385⟩,⟨Z523,(R u37 Z1873 37),(R u101 Z2734 101),Z3759⟩,⟨Z776,Z2145,(R u121 Z2931 121),Z3934⟩,⟨(R u22 Z1028 22),Z2299,(R u57 Z3118 57),Z4086⟩⟩,⟨⟨(R u71 Z320 71),Z1572,(R u121 Z2532 121),Z3458⟩,⟨Z571,(R u101 Z1934 101),(R (R Z2804 u86 86) u126 126),Z3830⟩,⟨(R u65 Z853 65),Z2201,(R u57 Z2947 57),Z3956⟩,⟨Z1182,Z2343,Z3236,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1276 121),Z2408,Z3275⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1692 65) 101),(R Z2644 u116 116),Z3596⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z2027,Z2859,Z3881⟩,⟨Z947,(R u36 Z2234 36),(R u57 Z3013 57),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4149,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1367,Z2461,Z3323⟩,⟨(R u90 Z482 90),(R Z1760 u100 100),(R u52 (R u36 Z2661 36) 52),Z3718⟩,⟨(R u71 Z740 71),(R u121 Z2096 121),(R u57 Z2915 57),Z3922⟩,⟨(R u52 Z988 52),Z2261,(R Z3099 u116 116),(R Z4055 u93 93)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4165 u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1469 u30 30),Z2486,Z3397⟩,⟨Z531,(R u101 Z1889 101),(R u101 Z2746 101),Z3773⟩,⟨(R u96 Z801 96),Z2156,(R u121 Z2935 121),Z3940⟩,⟨(R (R u22 Z1098 22) u30 30),(R u101 Z2311 101),(R (R Z3155 u93 93) u126 126),Z4090⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1588 96),Z2586,Z3527⟩,⟨Z577,(R u101 Z1939 101),Z2811,Z3858⟩,⟨(R u22 Z883 22),Z2218,(R u57 Z2952 57),Z3982⟩,⟨(R Z1207 u32 32),(R u14 Z2349 14),Z3253,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4137,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 (R u90 Z1331 90) 94),Z2414,Z3296⟩,⟨(R u14 Z441 14),Z1712,(R u52 Z2649 52),Z3663⟩,⟨(R (R u14 Z675 14) u30 30),Z2051,Z2889,Z3886⟩,⟨Z956,(R u36 Z2238 36),(R u121 Z3027 121),Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4153,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1388 u92 92),Z2466,Z3331⟩,⟨Z496,(R Z1813 u100 100),(R u52 Z2665 52),Z3739⟩,⟨(R u71 Z749 71),(R u121 Z2109 121),(R u57 Z2921 57),Z3926⟩,⟨Z1002,(R Z2270 u100 100),(R (R Z3103 u92 92) u116 116),(R Z4059 u93 93)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1473,(R u57 Z2499 57),Z3425⟩,⟨Z541,(R u101 Z1898 101),Z2764,Z3820⟩,⟨(R Z806 u78 78),Z2166,(R u121 Z2939 121),Z3947⟩,⟨(R u7 Z1149 7),(R u101 Z2322 101),(R Z3182 u30 30),Z4094⟩⟩,⟨⟨(R u7 Z343 7),(R Z1605 u93 93),(R Z2591 u116 116),Z3572⟩,⟨Z587,(R u37 (R u7 Z1971 7) 37),Z2829,Z3863⟩,⟨(R u90 Z904 90),Z2222,(R u121 (R u90 Z2976 90) 121),Z3988⟩,⟨(R u96 Z1225 96),(R (R Z2378 u78 78) u126 126),Z3258,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4126,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,Z2385,Z3263⟩,⟨(R u71 Z368 71),(R u96 (R u94 Z1646 94) 96),(R u52 Z2601 52),Z3581⟩,⟨(R Z597 u92 92),(R u101 (R u71 Z1999 71) 101),Z2841,Z3874⟩,⟨Z917,Z2227,(R u57 Z3000 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,Z2427,Z3307⟩,⟨Z455,Z1729,(R u52 Z2654 52),Z3703⟩,⟨(R u7 Z713 7),Z2064,(R Z2906 u116 116),Z3906⟩,⟨Z969,(R u36 Z2243 36),(R u121 Z3038 121),Z4046⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,Z1402,Z2474,Z3339⟩,⟨Z519,(R u36 Z1831 36),Z2722,Z3756⟩,⟨(R u14 Z769 14),Z2141,(R u57 Z2928 57),Z3931⟩,⟨(R (R Z1022 u92 92) u116 116),Z2276,(R u57 Z3111 57),(R Z4064 u93 93)⟩⟩,⟨⟨(R u7 Z316 7),Z1568,(R u121 Z2523 121),Z3437⟩,⟨Z568,Z1931,Z2791,Z3825⟩,⟨(R u65 Z845 65),Z2193,(R u121 Z2944 121),Z3953⟩,⟨(R u71 Z1172 71),(R u14 Z2339 14),Z3233,(R Z4099 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u90 Z1265 90) 121),Z2401,Z3267⟩,⟨(R u1 Z396 1),(R u37 (R u1 Z1666 1) 37),(R Z2641 u116 116),Z3589⟩,⟨(R u14 Z605 14),(R u36 Z2024 36),Z2855,Z3878⟩,⟨Z940,(R u36 Z2231 36),(R u57 Z3010 57),(R Z3997 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1364,Z2435,Z3319⟩,⟨(R u90 Z476 90),Z1755,(R u52 Z2658 52),Z3713⟩,⟨(R u7 Z723 7),(R u57 Z2076 57),(R Z2910 u116 116),Z3914⟩,⟨(R u52 Z979 52),Z2255,Z3052,(R Z4051 u93 93)⟩⟩,⟨⟨⟨Z179,Z4162,Z179,Z179⟩,(R (R Z1415 u26 26) u32 32),Z2482,Z3386⟩,⟨Z525,(R u37 Z1879 37),(R u101 Z2736 101),Z3760⟩,⟨(R Z783 u32 32),Z2147,(R u121 Z2932 121),(R Z3936 u126 126)⟩,⟨(R u22 Z1032 22),(R u101 Z2304 101),(R u57 Z3124 57),Z4087⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1584 96),Z2541,Z3469⟩,⟨Z572,(R u101 Z1936 101),(R (R Z2805 u86 86) u126 126),Z3833⟩,⟨Z859,Z2205,(R u57 Z2948 57),Z3957⟩,⟨(R u22 Z1183 22),(R u14 Z2345 14),Z3237,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4134,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1277 121),Z2409,Z3276⟩,⟨(R u65 Z427 65),(R u101 (R u65 Z1698 65) 101),(R Z2645 u116 116),Z3613⟩,⟨(R u14 Z653 14),(R u36 Z2028 36),Z2883,Z3882⟩,⟨Z948,Z2235,(R u57 Z3014 57),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4150,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1379,Z2462,Z3325⟩,⟨(R u90 Z486 90),(R Z1761 u100 100),(R u52 Z2662 52),Z3719⟩,⟨(R u71 Z745 71),(R u121 Z2100 121),(R u57 Z2917 57),Z3923⟩,⟨(R u52 Z990 52),Z2262,(R (R Z3100 u92 92) u116 116),(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4166,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1470 u30 30),Z2487,Z3401⟩,⟨Z535,(R u101 Z1891 101),Z2748,Z3774⟩,⟨Z802,Z2158,(R u121 Z2936 121),Z3943⟩,⟨(R (R u22 Z1102 22) u30 30),(R u101 Z2313 101),Z3179,Z4091⟩⟩,⟨⟨(R u71 Z332 71),(R u96 Z1589 96),(R Z2588 u116 116),Z3534⟩,⟨Z579,(R u101 Z1940 101),Z2815,Z3859⟩,⟨(R u90 Z892 90),Z2219,(R u57 Z2954 57),(R Z3983 u93 93)⟩,⟨(R u96 Z1213 96),Z2356,Z3255,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4138 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 (R u90 Z1332 90) 94),Z2415,(R u96 Z3297 96)⟩,⟨Z444,(R u36 Z1723 36),(R u52 (R u36 Z2650 36) 52),Z3665⟩,⟨(R (R u14 Z677 14) u30 30),Z2052,Z2894,Z3895⟩,⟨Z958,Z2239,(R u121 Z3028 121),Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4154,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1389 u92 92),Z2468,Z3333⟩,⟨Z499,(R Z1814 u100 100),(R u52 (R u36 Z2666 36) 52),Z3752⟩,⟨(R u71 Z751 71),Z2117,(R u57 Z2922 57),Z3927⟩,⟨(R Z1017 u92 92),(R Z2271 u100 100),(R (R Z3104 u92 92) u116 116),(R Z4060 u93 93)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1553,(R u57 Z2503 57),Z3427⟩,⟨Z544,(R u101 Z1899 101),(R u22 Z2768 22),Z3821⟩,⟨Z811,Z2167,(R u121 Z2940 121),Z3949⟩,⟨(R u71 Z1161 71),Z2325,(R Z3183 u30 30),Z4095⟩⟩,⟨⟨Z360,(R u96 (R u94 Z1634 94) 96),Z2592,Z3574⟩,⟨Z590,(R u37 (R u7 Z1973 7) 37),Z2833,Z3864⟩,⟨(R u90 Z905 90),Z2223,(R u121 Z2980 121),Z3989⟩,⟨(R u96 Z1226 96),(R (R Z2379 u78 78) u126 126),Z3259,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4127,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1248 57),Z2388,Z3264⟩,⟨(R u71 Z370 71),(R u96 (R u94 Z1647 94) 96),(R u52 Z2604 52),Z3585⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z2000 71) 101),Z2843,Z3875⟩,⟨Z919,(R u36 Z2228 36),(R u57 Z3001 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4143,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1347,Z2430,(R u96 Z3308 96)⟩,⟨(R u14 Z458 14),Z1730,(R u52 (R u36 Z2655 36) 52),Z3707⟩,⟨(R u7 Z714 7),(R u57 Z2067 57),(R Z2907 u116 116),(R Z3907 u93 93)⟩,⟨Z970,Z2250,(R u121 Z3039 121),Z4047⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4159,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1403,Z2475,Z3382⟩,⟨Z520,(R u52 (R u36 Z1837 36) 52),(R u101 Z2729 101),Z3757⟩,⟨(R u14 Z771 14),Z2142,(R u57 Z2929 57),Z3932⟩,⟨Z1023,(R u37 Z2278 37),(R u57 Z3112 57),Z4083⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1569,(R u121 Z2525 121),Z3439⟩,⟨Z569,(R u101 Z1932 101),(R (R Z2801 u86 86) u126 126),Z3827⟩,⟨(R u65 Z849 65),Z2194,(R u121 Z2945 121),Z3954⟩,⟨(R u71 Z1174 71),Z2341,Z3234,(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2404,Z3270⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1677 1) 37),(R Z2642 u116 116),Z3591⟩,⟨(R u14 Z609 14),Z2025,Z2856,Z3879⟩,⟨Z944,(R u36 Z2232 36),(R u57 Z3011 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1365,Z2456,Z3321⟩,⟨(R u90 Z480 90),Z1757,(R u52 (R u36 Z2659 36) 52),Z3715⟩,⟨(R u71 Z736 71),Z2086,(R Z2911 u116 116),Z3919⟩,⟨(R u52 Z980 52),Z2256,Z3075,(R Z4052 u93 93)⟩⟩,⟨⟨⟨Z181,(R Z4163 u126 126),Z181,Z181⟩,(R (R Z1417 u26 26) u32 32),Z2484,Z3388⟩,⟨Z526,(R u37 Z1880 37),(R u101 Z2740 101),Z3762⟩,⟨(R u96 Z790 96),Z2150,(R u121 Z2933 121),Z3937⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R u101 Z2307 101),(R u121 Z3142 121),Z4088⟩⟩,⟨⟨(R u71 Z327 71),(R u96 Z1585 96),(R u52 Z2544 52),Z3477⟩,⟨Z573,(R u101 Z1937 101),Z2806,Z3841⟩,⟨Z864,Z2214,(R u57 Z2949 57),(R Z3958 u126 126)⟩,⟨(R u22 Z1194 22),(R u14 Z2347 14),Z3239,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4135,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 (R u90 Z1319 90) 94),Z2411,Z3278⟩,⟨Z436,(R u101 (R u65 Z1703 65) 101),Z2646,Z3620⟩,⟨(R u14 Z654 14),(R u36 Z2029 36),Z2887,Z3883⟩,⟨Z950,Z2236,(R u57 Z3015 57),Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4151 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1384,Z2463,Z3327⟩,⟨(R Z488 u78 78),Z1765,(R u52 (R u36 Z2663 36) 52),Z3722⟩,⟨(R u71 Z746 71),(R u121 Z2102 121),(R u57 Z2918 57),Z3924⟩,⟨Z997,Z2265,(R Z3101 u92 92),(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4167 u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1471 u30 30),(R u57 Z2490 57),Z3422⟩,⟨Z538,(R u101 Z1892 101),Z2753,Z3778⟩,⟨(R u96 Z803 96),Z2161,(R u121 Z2937 121),(R Z3944 u93 93)⟩,⟨(R u7 Z1145 7),(R u101 Z2316 101),(R Z3180 u30 30),Z4092⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1597,(R Z2589 u116 116),Z3545⟩,⟨Z581,(R u101 Z1941 101),Z2817,Z3860⟩,⟨Z894,Z2220,(R u121 Z2974 121),Z3985⟩,⟨Z1215,Z2366,Z3256,Z4119⟩⟩⟩,⟨⟨⟨⟨Z61,Z4139,Z61,Z61⟩,(R u94 (R u90 Z1333 90) 94),Z2418,Z3298⟩,⟨(R u14 Z447 14),(R u36 Z1725 36),(R u52 Z2651 52),Z3670⟩,⟨(R (R u14 Z678 14) u30 30),Z2057,Z2895,Z3896⟩,⟨Z961,(R u36 Z2240 36),(R u121 Z3029 121),Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4155,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1390 u92 92),Z2470,Z3336⟩,⟨Z503,(R u36 Z1819 36),(R u52 (R u36 Z2667 36) 52),Z3753⟩,⟨Z754,Z2138,(R u57 Z2924 57),Z3928⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z2273 u100 100),Z3105,(R Z4061 u93 93)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1564,Z2511,Z3430⟩,⟨Z545,(R u101 Z1901 101),(R u22 Z2771 22),Z3822⟩,⟨(R u1 Z830 1),Z2168,(R u121 Z2941 121),Z3950⟩,⟨(R u71 Z1165 71),Z2329,(R Z3184 u30 30),Z4096⟩⟩,⟨⟨(R u71 Z365 71),(R u96 (R u94 Z1635 94) 96),(R Z2593 u116 116),Z3575⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1974 7) 37),Z2834,Z3866⟩,⟨Z906,Z2224,(R u121 (R u90 Z2981 90) 121),Z3990⟩,⟨Z1227,(R (R Z2380 u78 78) u126 126),Z3260,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4128 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1251 57),Z2392,Z3265⟩,⟨Z386,(R u96 (R u94 Z1648 94) 96),Z2613,Z3586⟩,⟨Z599,Z2011,Z2847,Z3876⟩,⟨Z922,Z2229,(R u57 Z3002 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4144,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1362,Z2432,(R u96 Z3309 96)⟩,⟨(R u90 Z469 90),Z1731,(R u52 Z2656 52),Z3708⟩,⟨(R u7 Z716 7),(R u57 Z2070 57),(R Z2908 u116 116),(R Z3908 u93 93)⟩,⟨(R u52 Z974 52),Z2252,(R u121 Z3040 121),(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4160 u126 126),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1404,Z2476,Z3384⟩,⟨Z522,(R u36 Z1840 36),(R u101 Z2732 101),Z3758⟩,⟨(R u14 Z773 14),Z2143,(R u121 Z2930 121),Z3933⟩,⟨(R u22 Z1025 22),(R u37 Z2291 37),(R u57 Z3117 57),Z4084⟩⟩,⟨⟨(R u71 Z319 71),Z1571,(R u121 Z2529 121),Z3452⟩,⟨Z570,(R u101 Z1933 101),(R (R Z2803 u86 86) u126 126),Z3829⟩,⟨(R u65 Z851 65),Z2195,Z2946,Z3955⟩,⟨(R u71 Z1175 71),(R u14 Z2342 14),Z3235,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u90 Z1271 90) 121),Z2406,Z3272⟩,⟨Z410,(R u37 (R u1 Z1678 1) 37),(R Z2643 u116 116),Z3593⟩,⟨Z638,Z2026,Z2858,Z3880⟩,⟨Z945,Z2233,(R u57 Z3012 57),(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,Z1366,Z2458,Z3322⟩,⟨Z481,Z1758,(R u52 Z2660 52),Z3716⟩,⟨(R u71 Z739 71),(R u121 Z2093 121),(R u57 Z2914 57),Z3920⟩,⟨(R u52 Z985 52),Z2259,Z3084,(R Z4054 u93 93)⟩⟩,⟨⟨⟨Z184,Z4164,Z184,Z184⟩,Z1461,Z2485,Z3390⟩,⟨Z529,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101),Z3763⟩,⟨(R u96 Z794 96),Z2152,(R u121 Z2934 121),Z3938⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u101 Z2310 101),(R u121 Z3143 121),Z4089⟩⟩,⟨⟨(R u71 Z328 71),(R u96 Z1586 96),Z2566,Z3505⟩,⟨Z574,(R u101 Z1938 101),Z2808,Z3854⟩,⟨(R u22 Z877 22),Z2217,(R u57 Z2951 57),Z3959⟩,⟨(R u22 Z1198 22),(R u14 Z2348 14),Z3251,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4136,Z35,Z35⟩,(R u90 Z1322 90),Z2412,Z3295⟩,⟨Z440,(R u101 (R u65 Z1704 65) 101),(R u52 Z2648 52),Z3652⟩,⟨(R u14 Z665 14),Z2031,Z2888,Z3885⟩,⟨Z952,(R u36 Z2237 36),(R u121 Z3026 121),Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4152,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1386,Z2465,Z3328⟩,⟨Z493,(R u36 Z1773 36),(R u52 (R u36 Z2664 36) 52),Z3733⟩,⟨(R u71 Z748 71),(R u121 Z2106 121),(R u57 Z2919 57),Z3925⟩,⟨Z999,Z2268,(R (R Z3102 u92 92) u116 116),(R Z4058 u93 93)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R Z1472 u30 30),(R u57 Z2497 57),Z3424⟩,⟨Z540,(R u101 Z1896 101),(R u22 Z2762 22),Z3806⟩,⟨(R u96 Z804 96),Z2164,(R u121 Z2938 121),Z3946⟩,⟨(R u7 Z1146 7),(R u101 Z2320 101),(R Z3181 u30 30),Z4093⟩⟩,⟨⟨Z334,Z1598,(R Z2590 u116 116),Z3550⟩,⟨Z583,(R u37 (R u7 Z1962 7) 37),Z2824,Z3861⟩,⟨(R u90 Z899 90),Z2221,(R u121 Z2975 121),Z3986⟩,⟨(R u96 Z1217 96),(R Z2376 u126 126),Z3257,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1334 90),Z2420,(R u96 Z3299 96)⟩,⟨(R u14 Z451 14),(R u36 Z1726 36),(R u52 Z2652 52),Z3675⟩,⟨Z705,(R Z2059 u100 100),Z2900,Z3899⟩,⟨Z964,(R u36 Z2241 36),(R u121 Z3036 121),Z4044⟩⟩,⟨⟨⟨Z141,(R Z4156 u126 126),Z141,Z141⟩,(R Z1391 u92 92),Z2472,Z3337⟩,⟨Z514,(R u52 (R u36 Z1821 36) 52),(R u37 Z2716 37),Z3754⟩,⟨Z758,Z2139,(R u57 Z2925 57),Z3929⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z2274 u100 100),(R u57 Z3106 57),(R Z4062 u93 93)⟩⟩,⟨⟨(R u7 Z306 7),Z1565,(R u121 Z2516 121),Z3432⟩,⟨Z546,(R u101 (R Z1904 u69 69) 101),(R u22 Z2773 22),Z3823⟩,⟨Z833,Z2170,(R u121 Z2942 121),Z3951⟩,⟨(R u71 Z1167 71),Z2330,Z3211,Z4097⟩⟩,⟨⟨(R u71 Z366 71),(R u96 (R u94 Z1636 94) 96),Z2594,Z3578⟩,⟨(R Z595 u92 92),(R u101 (R u71 Z1988 71) 101),Z2837,Z3868⟩,⟨(R u90 Z910 90),(R u36 Z2225 36),(R u121 (R u90 Z2982 90) 121),Z3991⟩,⟨(R u96 Z1228 96),(R (R Z2381 u78 78) u126 126),Z3261,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
