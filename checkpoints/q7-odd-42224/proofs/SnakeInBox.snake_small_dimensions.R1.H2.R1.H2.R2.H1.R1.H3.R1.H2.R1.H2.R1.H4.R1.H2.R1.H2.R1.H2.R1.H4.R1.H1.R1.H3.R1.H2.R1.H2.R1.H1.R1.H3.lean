import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 62128917192777) (lf 111225898279995991999184944)) (node (node (lf 29138736029715) (lf 15033172020) (lf 29138736029715) (lf 29138736029715)) (lf 31339772813353) (lf 6376104027) (lf 70926084087873)) (node (node (lf 103914654638229) (lf 15435874383) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 1013431976446263456) (lf 3408183)) (node (lf 55528894308389) (lf 15369609413) (lf 1941739) (lf 3539313))) (node (node (node (lf 1630343) (lf 10469629980) (lf 1630343) (lf 1630343)) (lf 26941189365801) (lf 8855446076609906966672) (lf 991333)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719529) (lf 14832853149) (lf 3178765)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 96114251527134608856825886) (lf 130307766132933) (lf 3547567)) (node (lf 56628540203047) (lf 99135754527527676485877828) (lf 68726792429613) (lf 3441023))) (node (node (node (lf 9887797112474236461060) (lf 11274936360) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132503030849709) (lf 122060287959238) (lf 139104127525053)) (node (node (lf 101715094462613) (lf 117660629778496) (lf 101715094462613) (lf 101715094462613)) (lf 104466222637210) (lf 53332690001951) (lf 3522841)) (node (node (lf 87046200935750735069642768) (lf 136355548954736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833759) (lf 57731273498697) (lf 3178833)) (node (lf 89464347790445215167578120) (lf 876635) (lf 130307497500845) (lf 12483354682))) (node (node (node (lf 3288473613) (lf 117659287601196) (lf 3288473613) (lf 3288473613)) (lf 34638307581975) (lf 14564384921) (lf 140203773386943)) (node (node (lf 50029859659795) (lf 13422420040) (lf 50029859659795) (lf 50029859659795)) (lf 68723839311917) (lf 70925010214945) (lf 3522857)) (node (lf 2617548835) (lf 106115691389105) (lf 136904835915977) (lf 3514795)) (node (lf 10994736874783114616866) (lf 14832738501) (lf 110620845065368920025317422) (lf 16643981319)))) (node (node (node (node (lf 2483101701) (lf 131951596797976) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 101553310987325458780586000) (lf 111225898279994892218925104)) (node (node (lf 29138736029701) (lf 16643981364) (lf 29138736029701) (lf 29138736029701)) (lf 66524816023607) (lf 14967070875) (lf 3195139)) (node (node (lf 4228112407) (lf 16643981391) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 1876131) (lf 3522871)) (node (lf 125905692565667) (lf 98530627489893313900199942) (lf 1925291) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 125354795368476) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446959) (lf 14765719700) (lf 827445)) (node (node (lf 819742003801809030) (lf 139650191573046) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614297241) (lf 15101304989) (lf 3244303)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 61029808136231) (lf 3342663)) (node (lf 100617059377319) (lf 128106595147973) (lf 132507057873069) (lf 3244417))) (node (node (node (lf 112160656195725) (lf 125355600674856) (lf 112160656195725) (lf 112160656195725)) (lf 106114751766697) (lf 122060220711062) (lf 139104060407996)) (node (node (lf 101715631349909) (lf 131954281152576) (lf 101715631349909) (lf 101715631349909)) (lf 1548349) (lf 140202833862875) (lf 3391773)) (node (node (lf 123705863954585) (lf 139654620758136) (lf 123705863954585) (lf 123705863954585)) (lf 1581121) (lf 66527500755017) (lf 3490135)) (node (lf 97318121824393) (lf 1925325) (lf 9298240007368015970476) (lf 1695751))) (node (node (node (lf 14026940557) (lf 131952938975276) (lf 14026940557) (lf 14026940557)) (lf 11437260579666835849238) (lf 136903762043033) (lf 140203706269886)) (node (node (lf 120409073885339) (lf 125357748158536) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 106390194929471084095471648) (lf 3391789)) (node (lf 1351843) (lf 869299194305052832) (lf 132506789388457) (lf 3424615)) (node (lf 1053937981860438178) (lf 1695823) (lf 140203907735727) (lf 17046757502)))) (node (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 123709085556881) (lf 132507192074417)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 35737953542185) (lf 53332555816989) (lf 3293443)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 128658297356450) (lf 3277119)) (node (lf 1368103) (lf 963883583378350214) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 138548935098396) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605713) (lf 1761367) (lf 16712007896)) (node (node (lf 13745439023113) (lf 117660227125306) (lf 13745439023113) (lf 13745439023113)) (lf 136901614182553) (lf 14832738461) (lf 3522835)) (node (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 13208364209916567142438) (lf 3490121)) (node (lf 6715398561535624495238) (lf 128107132035269) (lf 139104396091621) (lf 10469212167))) (node (node (node (lf 1433745) (lf 138549740404776) (lf 1433745) (lf 1433745)) (lf 132503030833297) (lf 53332287348761) (lf 70927023726687)) (node (node (lf 7969714099905612644488) (lf 13422362691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 140202699612319) (lf 3260711)) (node (lf 123705863938193) (lf 96716463925156082222497824) (lf 62129454227497) (lf 3244383)) (node (lf 8560118005452542083208) (lf 128657491869900) (lf 69826572574827) (lf 14362402902))) (node (node (node (lf 11879587985) (lf 12214255668) (lf 11879587985) (lf 11879587985)) (lf 855785096552431766) (lf 16711885001) (lf 70927023808609)) (node (node (lf 18143888236565) (lf 138551887888456) (lf 18143888236565) (lf 18143888236565)) (lf 139100906021037) (lf 123710025212113) (lf 3457327)) (node (lf 1351717) (lf 581699) (lf 136905372803273) (lf 3285391)) (node (lf 90671650296583557193433100) (lf 909391) (lf 8855513644349823500462) (lf 10200973336)))) (node (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 12819226791) (lf 132505178546321) (lf 1085498367919390896)) (node (node (lf 47830836387863) (lf 13893025846) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119897) (lf 12839492372788972978204) (lf 3482023)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 15906709733) (lf 3440961)) (node (lf 56628003282983) (lf 44535120453641) (lf 62129722662957) (lf 3506557))) (node (node (node (lf 756688309946753158) (lf 100066832859176) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695639569) (lf 1540279456911376406) (lf 136904768684216)) (node (node (lf 84628054252200188107210772) (lf 138550948364346) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414164371881812010) (lf 1826911) (lf 3408153)) (node (node (lf 35736342700049) (lf 131956831289446) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866551) (lf 16040911047) (lf 3244363)) (node (lf 26940786663461) (lf 8560226109437932765320) (lf 139104396091565) (lf 425991))) (node (node (node (lf 1695903) (lf 102266124582956) (lf 1695903) (lf 1695903)) (lf 132504104607889) (lf 53332287234073) (lf 1720445434923434046)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 1843297) (lf 3408169)) (node (lf 123708011454617) (lf 96718788228421268019740704) (lf 62129453998121) (lf 3408225)) (node (lf 32438747504683) (lf 5167947789) (lf 69826572574767) (lf 15301927012))) (node (node (node (lf 1543675923) (lf 13422362676) (lf 1543675923) (lf 1543675923)) (lf 855785096552431766) (lf 123709622395033) (lf 70926889525345)) (node (node (lf 85835946946058649289785356) (lf 15033172047) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472861) (lf 123709622460577) (lf 3473717)) (node (lf 29140078370853) (lf 11953832472922519257092) (lf 1925227) (lf 3441009)) (node (lf 130304007577771) (lf 1958095) (lf 62129856946225) (lf 10201096216))))) (node (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 53331750363153) (lf 111225344864161882050265136)) (node (node (lf 29139004465171) (lf 15301640244) (lf 29139004465171) (lf 29139004465171)) (lf 31339772813337) (lf 6376087579) (lf 116061638510497148659695712)) (node (node (lf 8117414157133615939732) (lf 15436734566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 1013430876934635680) (lf 3424567)) (node (lf 55528088969221) (lf 125358017413317) (lf 15906726059) (lf 3252619))) (node (node (node (lf 1122313) (lf 13892812828) (lf 1122313) (lf 1122313)) (lf 35737416622125) (lf 14832836805) (lf 991285)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184567) (lf 139103053766813) (lf 3326221)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 96114251522628260181950494) (lf 1062977070777794724) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 99135754527523827993837576) (lf 59930162339885) (lf 3473791))) (node (node (node (lf 9887797121270329483268) (lf 13892911144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783081) (lf 999917878962077846) (lf 16980476124)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (lf 855787295844155546) (lf 69825498701855) (lf 3195163)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 7084410014100092207262) (lf 57731273498665) (lf 3359063)) (node (lf 89464347826474012186542088) (lf 12175328519692063703106) (lf 139104127393965) (lf 12886007872))) (node (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (lf 1396149973103861798) (lf 123709622509769) (lf 17114710238)) (node (node (lf 10404368998033204142098) (lf 13893173320) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311901) (lf 106390194929471084095537232) (lf 3195179)) (node (lf 2886000675) (lf 106115557171377) (lf 136904835915945) (lf 3539297)) (node (lf 102816082665643) (lf 15906480325) (lf 110621361578709332567638062) (lf 16644104312)))) (node (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 101553901283135817486237712) (lf 132507192107241)) (node (node (lf 10182836931262867980292) (lf 16912449588) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 31339772715033) (lf 122060556427418) (lf 3227907)) (node (node (lf 6375596055) (lf 16644694136) (lf 6375596055) (lf 6375596055)) (lf 35738356211759) (lf 1925351) (lf 3359035)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 1941613) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 14497120404) (lf 2039929)) (node (node (lf 963857191877664902) (lf 105565599039546) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288604825) (lf 139103322218701) (lf 3260687)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117051) (lf 1612349146718330950) (lf 3375433)) (node (lf 127005338443943) (lf 110514274869385) (lf 139104127639781) (lf 3342721))) (node (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 1777753) (lf 139104060407996)) (node (node (lf 101715094446217) (lf 136352327729216) (lf 101715094446217) (lf 101715094446217)) (lf 35738222026805) (lf 140202833862871) (lf 3440927)) (node (node (lf 123708011454623) (lf 139654889193596) (lf 123708011454623) (lf 123708011454623)) (lf 35738356260913) (lf 66527500754985) (lf 3539287)) (node (lf 128104984289447) (lf 1794255) (lf 9298226494919463764140) (lf 1105999))) (node (node (node (lf 10805715081) (lf 136350985551916) (lf 10805715081) (lf 10805715081)) (lf 105015777091751) (lf 15101272265) (lf 140203706269886)) (node (node (lf 102265185861787) (lf 126457259802696) (lf 102265185861787) (lf 102265185861787)) (lf 106115557187741) (lf 106390194929471083827036192) (lf 3457325)) (node (lf 11476983971) (lf 869299194036617376) (lf 136904835899593) (lf 3457383)) (node (lf 1053944579064422562) (lf 663631) (lf 140203773485287) (lf 85772107743256)))) (node (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 11745452199) (lf 132505178579089) (lf 1085498367919587536)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 68725987057741) (lf 3326211)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 1876069) (lf 3350935)) (node (lf 30239321546787) (lf 1035941177416278150) (lf 59930565189677) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 139648446742556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446957) (lf 52232641372183) (lf 16712007864)) (node (node (lf 31338296188937) (lf 123157785346106) (lf 31338296188937) (lf 31338296188937)) (lf 864792845495894168) (lf 16980353181) (lf 3195157)) (node (node (lf 35736342732817) (lf 136354743648356) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117039) (lf 15638257863) (lf 3539273)) (node (lf 8486285992611741450374) (lf 119311039013001) (lf 132507057823949) (lf 10470088732))) (node (node (node (lf 1302663) (lf 139649252048936) (lf 1302663) (lf 1302663)) (lf 106114751733905) (lf 66526426882121) (lf 70927023595583)) (node (node (lf 7969822190145161576596) (lf 14362001475) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504365) (lf 140202699579551) (lf 3309863)) (node (lf 123708011454621) (lf 96718788228421268288241712) (lf 66527500738601) (lf 3318163)) (node (lf 8560118009301034123400) (lf 1679437) (lf 62129856929839) (lf 15033171975))) (node (node (node (lf 14027071633) (lf 12482723892) (lf 14027071633) (lf 14027071633)) (lf 104465954168998) (lf 14564270233) (lf 70927023743073)) (node (node (lf 15944730714125) (lf 139651399532616) (lf 15944730714125) (lf 15944730714125)) (lf 139100906021021) (lf 123710025179297) (lf 3178801)) (node (lf 29139809902627) (lf 1613893) (lf 136905372803241) (lf 3309935)) (node (lf 90673421238059478307651620) (lf 1712335) (lf 9372026984762365821102) (lf 100065759117336)))) (node (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 132506252353681) (lf 1085498367650955440)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 35737953443865) (lf 15101305051) (lf 3547567)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 15638241477) (lf 3473729)) (node (lf 56628540153895) (lf 48933166964745) (lf 68727060930637) (lf 3539325))) (node (node (node (lf 900803498022609030) (lf 102265856147496) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446929) (lf 12617996333166656798742) (lf 136904768684216)) (node (node (lf 84628054252196339615170568) (lf 109964048269376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1414164371881811994) (lf 53332690034775) (lf 3424537)) (node (node (lf 53328528744465) (lf 136354877866086) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866543) (lf 1071984270166769830) (lf 3260747)) (node (lf 57727649128487) (lf 8560262138234951729288) (lf 132507057627309) (lf 1105972))) (node (node (node (lf 1695919) (lf 105564659515436) (lf 1695919) (lf 1695919)) (lf 33538661720085) (lf 15101272279) (lf 1720445434923302974)) (node (node (lf 32437673631771) (lf 16107044931) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977629) (lf 53332690051153) (lf 3424553)) (node (lf 123708011454609) (lf 96718788228420168508112928) (lf 66527500509225) (lf 3440993)) (node (lf 32438613270563) (lf 14027432133) (lf 69826438324327) (lf 15436144742))) (node (node (node (lf 1234000593027235859) (lf 647220) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 104465886920854) (lf 136904298930329) (lf 70926889525313)) (node (node (lf 85837127663781805736280084) (lf 15034081376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 1013431976714764496) (lf 3506485)) (node (lf 24741763391493) (lf 11953940561512599404548) (lf 7449976939) (lf 3457393)) (node (lf 8707655931444491223180) (lf 1712209) (lf 70926084202545) (lf 109961363914776))))) (node (node (node (node (node (lf 1327238) (lf 125354526933016) (lf 1327238) (lf 1327238)) (lf 7449485359) (lf 62127843385361) (lf 111225898279995991998988336)) (node (node (lf 15944596496389) (lf 15435874356) (lf 15944596496389) (lf 15944596496389)) (lf 35737953558569) (lf 14967087323) (lf 3162371)) (node (node (lf 2214846491) (lf 16107044943) (lf 2214846491) (lf 2214846491)) (lf 35738356244527) (lf 1892581) (lf 3473719)) (node (lf 55528894341157) (lf 1630279) (lf 1958123) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 14765719748) (lf 1024101)) (node (node (lf 118209782161559) (lf 136351656640566) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 15101305037) (lf 3162383)) (node (node (lf 35736342749213) (lf 126458870415456) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405495) (lf 1892455) (lf 3227973)) (node (lf 100616656707747) (lf 99135754527527676485877768) (lf 132507057873125) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 122060287959190) (lf 16980476092)) (node (node (lf 101715631349911) (lf 125357211287616) (lf 101715631349911) (lf 101715631349911)) (lf 103366643761306) (lf 105785658223678075989245982) (lf 3244315)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751483038) (lf 62129454243913) (lf 3424599)) (node (lf 89464347826477860678582280) (lf 1695949) (lf 9298240007368016167116) (lf 1105987))) (node (node (node (lf 5435957257) (lf 125355869110316) (lf 5435957257) (lf 5435957257)) (lf 1396149973103861782) (lf 136904298930391) (lf 17114710206)) (node (node (lf 102815008792731) (lf 117661166649416) (lf 102815008792731) (lf 102815008792731)) (lf 33538661785629) (lf 106389051217826615441096736) (lf 3309867)) (node (lf 11208532131) (lf 869299194305118384) (lf 136905372803301) (lf 3391845)) (node (lf 102815948431523) (lf 13758931085) (lf 140203907735787) (lf 16912449543)))) (node (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 91277957943850287122169894) (lf 101553901350691461298487312) (lf 132507192107217)) (node (node (lf 10537345173) (lf 17046683700) (lf 10537345173) (lf 10537345173)) (lf 66524279136297) (lf 1810525) (lf 3252619)) (node (node (lf 6375858207) (lf 16912449615) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 1892515) (lf 3391803)) (node (lf 94569275629730) (lf 98531217821735768159698950) (lf 62129722712165) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 131951865233436) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 14765555860) (lf 13872528070709319761976)) (node (node (lf 1253401) (lf 12482895930) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 139103322218653) (lf 3293455)) (node (node (lf 53330676293663) (lf 139653010145376) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 1612349146718330918) (lf 3424585)) (node (lf 127005875314855) (lf 128107132035271) (lf 130307900350637) (lf 10200743943))) (node (node (node (lf 1187975) (lf 131952670539816) (lf 1187975) (lf 1187975)) (lf 106114751766673) (lf 53332287348809) (lf 139104060407996)) (node (node (lf 119309428007061) (lf 138551351017536) (lf 119309428007061) (lf 119309428007061)) (lf 35738222026797) (lf 140202833862815) (lf 3522847)) (node (lf 123705863938201) (lf 35738356260897) (lf 57731273269289) (lf 3277149)) (node (lf 6789194545579406164104) (lf 1925327) (lf 1957999) (lf 1695879))) (node (node (node (lf 11879456905) (lf 138550008840236) (lf 11879456905) (lf 11879456905)) (lf 105015777091735) (lf 16711950553) (lf 70927023841377)) (node (node (lf 119857371906203) (lf 131954818023496) (lf 119857371906203) (lf 119857371906203)) (lf 139101174472891) (lf 106390194929469984315408416) (lf 3522861)) (node (lf 1368227) (lf 869298094524989600) (lf 136904835899561) (lf 3506535)) (node (lf 1417261) (lf 647239) (lf 140203773485231) (lf 92369177608216)))) (node (node (node (node (lf 188423) (lf 10469408796) (lf 188423) (lf 188423)) (lf 12819226795) (lf 132506252353737) (lf 1085498367919587504)) (node (node (lf 47830433718291) (lf 109963377180726) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 53332555702301) (lf 3350935)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 59930162274341) (lf 3375425)) (node (lf 56627600613411) (lf 1035945575865442438) (lf 68727060930661) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 94569274638376) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 1540282755513507910) (lf 16711876792)) (node (node (lf 84626873552489231146975240) (lf 125356808634426) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1531963) (lf 139103053652125) (lf 3211543)) (node (node (lf 53328528777233) (lf 138553766936676) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117023) (lf 15638257831) (lf 3162443)) (node (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 132507057823917) (lf 11275395112))) (node (node (node (lf 1433735) (lf 11543150636) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 48934106505241) (lf 69826438225983)) (node (node (lf 7969822186296669536392) (lf 15033172035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504349) (lf 8265145767599913156766) (lf 3326247)) (node (lf 106113677861009) (lf 96718788228421268288241696) (lf 57731139051561) (lf 3342687)) (node (lf 8560118009301034107016) (lf 6241787981) (lf 69826572574823) (lf 15033491552))) (node (node (node (lf 14027202705) (lf 12885426228) (lf 14027202705) (lf 14027202705)) (lf 104465954168982) (lf 16711884953) (lf 70927023743041)) (node (node (lf 33537319477269) (lf 14362001487) (lf 33537319477269) (lf 33537319477269)) (lf 106115557073053) (lf 123709890961617) (lf 3391797)) (node (lf 55528088969251) (lf 55530505183301) (lf 136904835670185) (lf 3342703)) (node (lf 90673421238057828838834188) (lf 1695943) (lf 9372022478413690945710) (lf 102264782405656)))) (node (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 8265082710607389065360) (lf 1085497268139327664)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 139103322218715) (lf 3383707)) (node (node (lf 12819095703) (lf 136353804124246) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 15906676933) (lf 3506497)) (node (lf 30239724199971) (lf 44535120437257) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 105564391079976) (lf 900812294652502150) (lf 900812294652502150)) (lf 91882494582086001678942224) (lf 122610110881991) (lf 2072701)) (node (node (lf 84628054252200188107210760) (lf 12885549120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105016045559963) (lf 69825498701915) (lf 3473689)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 1908841) (lf 3293515)) (node (lf 89462576903014139050622984) (lf 8560262142083443769480) (lf 139104127590605) (lf 12214255623))) (node (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464596172608667668) (lf 14564384969) (lf 14093889002892771967038)) (node (node (lf 32437539397651) (lf 16643981379) (lf 32437539397651) (lf 32437539397651)) (lf 68723839311925) (lf 70925010329681) (lf 3457321)) (node (lf 8264866511433774596240) (lf 106115691421881) (lf 136904835916005) (lf 3473761)) (node (lf 58826892337187) (lf 14832771277) (lf 69826438324271) (lf 16107044871))) (node (node (node (lf 1220629) (lf 1695796) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 136903761928345) (lf 70926889394241)) (node (node (lf 85837127663781805736230924) (lf 15301640271) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 864795044787617948) (lf 1013431976714764448) (lf 3522869)) (node (lf 55528357437477) (lf 13758963909) (lf 7449960491) (lf 3482023)) (node (lf 8707709976289488486540) (lf 53331750395977) (lf 62129722695729) (lf 10201194520))))) (node (node (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 62128917192721) (lf 111225898279995991730552880)) (node (node (lf 29139004497941) (lf 16107044916) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558553) (lf 14832853147) (lf 3187075)) (node (node (lf 4228128799) (lf 16107823216) (lf 4228128799) (lf 4228128799)) (lf 35738356244511) (lf 1925349) (lf 3506487)) (node (lf 125905424130211) (lf 56630687899719) (lf 16040943787) (lf 3424633))) (node (node (node (lf 40133852209157) (lf 123155772080156) (lf 40133852209157) (lf 40133852209157)) (lf 62125695688745) (lf 120960776175764) (lf 1024053)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 16980386013) (lf 3211535)) (node (node (lf 53328528793629) (lf 131956428636256) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405487) (lf 61029942616103) (lf 3227975)) (node (lf 127004935774371) (lf 99135754527527676485861384) (lf 139104396091627) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 118761685827734) (lf 16980345020)) (node (node (lf 119307280507017) (lf 126456722931776) (lf 119307280507017) (lf 119307280507017)) (lf 104466155389082) (lf 123710025195735) (lf 3277083)) (node (node (lf 106113677910169) (lf 138555109113976) (lf 106113677910169) (lf 106113677910169)) (lf 9371806279240076607646) (lf 62129454243881) (lf 3473751)) (node (lf 89464347826477860678565896) (lf 1794253) (lf 8855504637150434525356) (lf 13422878792))) (node (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 1396146674501730326) (lf 136903762043081) (lf 17114579134)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 106390194929471084095537184) (lf 3375405)) (node (lf 11476967587) (lf 869299194305118368) (lf 132506789388489) (lf 3359079)) (node (lf 129205167038635) (lf 15906611405) (lf 140203907735783) (lf 16912539772)))) (node (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 132506252353741) (lf 132507192074449)) (node (node (lf 10470228117) (lf 102266795671606) (lf 10470228117) (lf 10470228117)) (lf 66524279136281) (lf 68725987057755) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 16913129596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 1925283) (lf 3522875)) (node (lf 125355869642914) (lf 127008023060679) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 136349911810076) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 120960776175764) (lf 136904835801273)) (node (node (lf 18143619768341) (lf 13893058618) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184537) (lf 16980353229) (lf 3326223)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 1612345848116068390) (lf 3457353)) (node (lf 127005875298467) (lf 119311039013061) (lf 139104127639725) (lf 10201653272))) (node (node (node (lf 1302673) (lf 136350717116456) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 66526963769431) (lf 2089087)) (node (node (lf 101715631349897) (lf 139650862661696) (lf 101715631349897) (lf 101715631349897)) (lf 35738222026781) (lf 140202699612375) (lf 3178785)) (node (lf 106113677893777) (lf 70922862583841) (lf 62129454227529) (lf 3211615)) (node (lf 8560081976655523119240) (lf 1925339) (lf 62129856929895) (lf 14362001415))) (node (node (node (lf 14026940553) (lf 139649520484396) (lf 14026940553) (lf 14026940553)) (lf 105015642742935) (lf 15101272217) (lf 70927023841345)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (lf 103916399599773) (lf 123710025212121) (lf 3359023)) (node (lf 1400995) (lf 565315) (lf 128108474212521) (lf 3539303)) (node (lf 26941055131661) (lf 778319) (lf 140203773452463) (lf 94568200896536)))) (node (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 16040452267) (lf 123709085524113) (lf 8892402629997261095088)) (node (node (lf 30238650343447) (lf 12214460470) (lf 30238650343447) (lf 30238650343447)) (lf 31339638497305) (lf 68725987057693) (lf 3449251)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 13134568226422339960868) (lf 3408193)) (node (lf 30239724216359) (lf 1646665) (lf 62129722662989) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 11274715176) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 1540282755513507862) (lf 136904768684216)) (node (node (lf 84628054144109948558278664) (lf 131953878499386) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11584834534455803985946) (lf 9298167940976811278492) (lf 3375385)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309471) (lf 131407277777095) (lf 3195211)) (node (lf 1384489) (lf 7969930299079227113608) (lf 139104396091597) (lf 11543830572))) (node (node (node (lf 1433759) (lf 100067101294636) (lf 1433759) (lf 1433759)) (lf 132503030800529) (lf 66526963769417) (lf 1720445434923434078)) (node (node (lf 7969822190145161576584) (lf 15301640259) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860085) (lf 9371954918371161129118) (lf 3375401)) (node (lf 123705863905425) (lf 96718788228421268288176160) (lf 66528037642281) (lf 3375457)) (node (lf 1400875) (lf 7315529805) (lf 62129856897071) (lf 15301640199))) (node (node (node (lf 7674638256168252833928) (lf 548916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352037526) (lf 136904298930377) (lf 70927023611969)) (node (node (lf 51131384569877) (lf 14362992726) (lf 51131384569877) (lf 51131384569877)) (lf 139101174472877) (lf 123709890961569) (lf 3424565)) (node (lf 29140078338083) (lf 55530236715013) (lf 8855486620552901755048) (lf 3375473)) (node (lf 90673421238059478307602444) (lf 1827023) (lf 1974385) (lf 105563317338136)))) (node (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 8855378520966094717072) (lf 1024121)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 16980353243) (lf 3178761)) (node (node (lf 14966579351) (lf 138552827412566) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 15369543845) (lf 3522881)) (node (lf 56628540137507) (lf 57729796874249) (lf 62129722466349) (lf 3383707))) (node (node (node (lf 42334217707533) (lf 109962437656616) (lf 42334217707533) (lf 42334217707533)) (lf 106114751783085) (lf 122610110881943) (lf 14020102025498287898684)) (node (node (lf 84628054252200188107194376) (lf 13893107776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104466222637226) (lf 69825498701911) (lf 3490073)) (node (node (lf 53330676293649) (lf 139653412798566) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833775) (lf 62129454243941) (lf 3342667)) (node (lf 89464347826477860678582308) (lf 8560262142083443753096) (lf 139104127590573) (lf 12214919222))) (node (node (node (lf 1187857) (lf 13892943916) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 16711885015) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 16912449603) (lf 50031738724379) (lf 50031738724379)) (lf 35738221912093) (lf 53332689952801) (lf 3506473)) (node (lf 8265006124671624773776) (lf 106115691421873) (lf 136905372803303) (lf 3490145)) (node (lf 58827831877675) (lf 15906513101) (lf 69826438291503) (lf 16107233392))) (node (node (node (lf 15944596496403) (lf 14362001460) (lf 15944596496403) (lf 15944596496403)) (lf 35737953558581) (lf 1794139) (lf 70926620958785)) (node (node (lf 121506572230805) (lf 15302516836) (lf 121506572230805) (lf 121506572230805)) (lf 1135012671898730652) (lf 1013431976714698912) (lf 3359031)) (node (lf 29139809902597) (lf 15369576645) (lf 16040960235) (lf 3506545)) (node (lf 8707709974640019669132) (lf 62128917192781) (lf 111225898279995991999184976) (lf 13892780056))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e2511c097012625aa36eca230db92c1e2328634960b06944e24b0381360992126c3870a5d08fe126823f00b92c0609884ec95ab116457046c188b22b5235dc7890d751a6e34d86c095ff0a4c46746a78d4e012a37ac25d0dea02fa57ec3870a552bee157897c92bb0ac44be469d8d3a026c4ae4af98e321c0c5654af78ac218c257ac47d0c691a6634c86dc95e7102c578c04b0e821e3c3524aef835a09ca576c67f026e25be4b7862c95d725b40e346db8f121b6a574c30303362b2c4ea81c495cf071c1ac896d92da1b6a572c401027a0e9c1ac8ae392da1cb2570c40109d92b7e167812f06a92b7636e877d0d792b6e052844695b30abc234863495ab04c456a4ad78ad618c256ac031017d2b4e154847b0c69030e06181cc8e770b341a9468f87861a3c39d46bf8ec21afa568c96d0d75115e22b862c959f156420083a4959b029413b4acb8336098a4c5c2f506ca0db419a898a9593005400b8266958f150c0cd81be958b066c2a681c295870c3c33a83529583127c216442f894e11b421747438f3e1d0a55fc48701d92af60aa825305560daa191c04b06461c4635587710e212aee08a807100b9131e2638440957313243314ab7861e0d4a55ac7b312e50916122805c8a4f149c32c4ab38f662ac62868004848f0964123805c955f0ccc3324aad8b4e1cd62db83d08d0f1a1c39a83c29557175425f865c955306840cf896a954f04640754aa58baa151c4ac4211843608440e94aa386320992550c1e5057d2a7e3138850953b0abc31a47378e6e0f0a54dc58b0c850cf619d833d00b92a662658666952f187c4454a9583ca0b12549c08d14cd0ca622387d0864f0c9c1944a91897e196a547c62310292a362598a8b85e6191a544c08d01a12a1e2b88630950b12b43234a8386fe10ba540c30104e929fe25982f90c8d29f631187bb148111e620a84790a0529ee16c82cb10b129e6199833500b905960e9816503a927364e6876694e711d45394a77926629d6314888894e7023406a4a698fc629a44444a718c4e20c2537c2f3058129b616c82dd10d929ae3f18a6992e628ca533c4b30851299628783d0830f061c0e84a638c46213a504c5b91411298617b864694bf14144254a5d8c3e214252dc623106d1b263cb86c894b30dfc2d885228c9b16e43264a5782da001252ac48d0c85294e12585b90c3929461f183e10c85293e2388630949b27d41ad4a4b88ee18c2524c5b10c85291e2f38664948b04543334a43871e111a4b7c96f06b529064b98a3f8c42220a51ec4850c8528ee198827487cb11c431b404987ca012251cc56d12d128de0ac847b01ad28d61988664946718a4499432986520172518c01f000928960d48a24945f188c4654a2d841e28ae089805c945318845104a27834a09da512c32d04e1288e34c86f89443188c4414a1f87e60fd41de46eb8efa1baa50ec62910c9286e121805c8ecb1e5c3b24a198f7625ca34bc6970eb5285e3148848942b16fc5044a138b721912508c505100d283e2658444941b14144424a0b8c522012504c2f70c89281e0c581ce8d871e4436146e98f2e1ba2502c6211111280e12a8a018fbe00124ffc7e3000927f6314883693f718a43f849f98f7600124fbc5bf0c8927d612e86f30e2d27ce3db80048dc71e4437149f18f5e25ca4f7c5bf0c9527b623889eb8aea18ea4f4c2b10556232a4f3c7c3000927963e0800493c709540e949e18996198a368c7710da1277e4c68352932316ac4c849dd8aba18c24edc56d0c752766181897893af269c3ab49d592ea1b5a4e9c11b01d927461f08382939f117c31a49cd8f3e1dda4e5c26501721bfe37f879f0d6d272602583c30d4e1e4439b49c7879e12da4e2c27304ee047405549c386aa27064bb8264937f159431849bd8966191a4ddc5b10c8926e618089b78972199a4dac5650c6526ce25384289363157431949af89ce26b638e875f8ec21d7a3cac4750c6d1d663ca87970eb126ae30086571353269c3bb498d8cb21e764c6879c8ed31e243b447098d361c224d3c79f0f39269614d835893471da43c487a08a6b14d413947878f121e1a4d0c1170151267e34e8743086d267625f84e6933704bc1ad49998f421c0e3c48702932f10dc4cac7a113271e243a249918b7a0f424c7c50511d526363cf87148dfb1a6c37e46f58dea1e5c35c469f8662199a019c04b00661a943c7869e8d5f1ca434ac04b0d2a1aba4c5c14f00b9262641f8987855a25c24b3c76712b1080638286990ed614b20fec967130223c20b3c20103fa059c0f549858e2e260e3cb87949303189c43c497f855225f623a863492f71e7c3b34979850a08ac0cd835104c625de38a89758f3e1bfa4b9c509000925c62b9863292df1e1c4b6c7890e3125ae000804b0d121e44353468d80021a2e346868a92cf21e433188e30bca25ac4b3864292d716c44b4c62911d11c7e34d871e92cf127c25783d092cb0cc419c82fc92c7013c02883428e7300041e1868b0f061ce24b0c4a70c851bde34b86f692bf106c12b861a8d27000434a869292bb1bfc13246f38f2e1bd211ec04b047a1a943c786f292b717a43324959833614b24abc09b08a210e24aac09f098210da24ac3ff092a13b24a9c4910976139a229c453089e115c4724453922a114c473495186fe10924a7c23306a5253613f82870fe1) (ReplayFast.packedGroup 6 0x309e41685b1105130962e185af17b1308e1808664984312e43314c1f845e08dc42d4c1d859e306e09b83548e770c2439d4c19802a004c05e4c1787d60fc43034c158b7e24c2609c3eb07de13aa182c225060a0d4a608c129021602e2607c3f107de195a18dc4c30635303642183d098170eec1da806f00711b4618183550e2a25d436289a71546098c15c82bb1812196c32c8093012e08240b1848301c6068c36886c698130c245dd4c078a121e42602c47715ad300e2ea865689bf181c26f865c980317442c6860086370c6c32d49ab8a8e17544d54bff8a1a27fa5fec5ab0c952fee28489fe97f30c2456f4bf7854609da5fac191012209da5f9c2a306da0d9c197823e97e30644048827a97df0a8c3194bed917e0f425b1c17916c52fae36e81c697d305e45d64be785f6192a053c0a7088d2f9638a89a70cb92f8e0bc8a4c97c30c44189869097bf1dbc2954bdd8b7a16ac5ec4bdb86122a425ecc87d07a12f5e2bf85f097ab09cc13b811d01552f4e09e812f104d2f4644c83d0979f10dc5e6c7430d6d029e05384d708812f2e3af877e979308640d94bc79522226a5e2c99508692f0e1848bc186a62efe3ce8bba8a3314643214baf88060ff45d74bbd8ac218da5ddc5d50cb12ee6282893c87171a44393838a976f15c45d04bb58e5a1de25d9c46715ad2ec617b864c975f12f426189c8975b00c42ac81c69757141449d4ba990be1cd44344ba78592191a399c6e10e652e960cb85d904c6266432c4ba388ca18c25d0c4670c612b9601882370ab22b925cfcae3074d2e7635886bc8003000437281e097372c0c43f4b998abe18ca5cbc50d0e612e564ba8aca8e7708ac39d4b93959627540df4acf806211645674b918602199a5c7c13d16192e3605d86ff15452e2e3838b898de210e25c3c19b04cd2e161f686af07192e0e119860897032b4405f4b7f8abe18c25aac17d038d2d160cb82628eab08a42c789c88e7b1a543aa472f8e5e1cf44b547cd8992122a3d9c339058d0b0e072833705851e7e408818110511e5e3ea80048f231f9c002478f8f5e00123c4c7bf00091e0e3e880048efb1ecc002477b8fb200123b5c7e900091d863da80048ea71f1c00247498f9a0f4239ec7cb00091cde00880048e630084002472f8f8a00121cac3f507290e461fa839087270fd41c947138f9a00121c6c3ed07190e2e1f6838a87130fb41c4438d86e20e321c5c37107150e261b883888dab1c4c36a46a38e261a8a1e1c7530785012e3a9804a80031d4c00047278f061c9a390c7910e6d1a263c886888d671e4435946a58f1e1a92087c721021d01ee390807a8dc31c8437046ed8e421bb2396c7890e591c363cb870c8de31d843a446ef8ec21cc2356c77d0d591b363be877a8d971df43b546b18efa1cba106c79f04190f0e39e83c2841b1bbc10646ad8de20832087c6cd021d1aa6365810e80f71ac403d404b8d5a012a352c6a500951a46354804a80031a440004321846e0c82598cb4516a9288e00a8a2295d30a1457449d9859a2762019c01300652aae3398aaa946f0abc51b41a3802e068a2f1c3f10bc5102e1f5840a8bc30fc42f044c587de13121bdc36f06f50de61b78378871b00641c6438b80320e2a1c4c019071110261f58408881b0fac20640a1802a028255fc3f916612aee1fb8aba8073006c01c403b803600ea20fc3f3083d10761f9841c88430fcc21040ab803a02aa054c01d015106ce00f81b28be30fe42f841b1803e06c20dac01f0369135e1fb84d68be70fe42f944d587ee13522fac3f90be900f600d803c81ff03fc55f49a1803a26825bec33106d51aae355804a92cf1e7c4b34b7b8136099a458c09b11611a26344800096f3066c0e14a2d8122111a387c4b90cd51c2e390870e8d8b1e7c385407180e228b22e0c4c90ccd01de1ef807684a30944120805c8b5b17042d683d08d17038c000868b0d892dde4d3878496eb12143334b39854a2ce23b3c79f0ece14aa457c01d003e09c23e0c8af0f812dce2f2866496e30f741f3861896df06044984b6d89722dae2e6866a8d9f012c352878f0d9d2da60c58522868f0144027834696cf17ac3324b658b9a181a3b8c3f707e61402388c5d50a590c86113823906421c4402546ab8ee21aaa5b1c18110c92d86174832b06d12d7e17781e783ce0afa5aec50510912d6e28288a096b30fe41fa853a96af1f6c0024b558c3618741f3857f07a12d4e242844096a314144024b4f8a0a2312196c32f065a01725a6c18502f221225a5c4cb08812d265a4855b0a92212a5a4c83f0a9623aa50dc25314352d1e19f834100b92d161fc83f30c352d0e129805c8b4316842ce8930968300740024b3f8a0a227a59ec4010c112cee2828924967309cc0d4805d014609d259bc50512311f063e0805c966b0244599c4b908892cc628285070be92cbe25d8434965b19b432d46858f1e1a1400047258f061c923a2c4e70d2f1a5c3a24b2b8b6e190a512c2a114492ca658186ff01792c9e4bd86d68c7715cc31d4b2585ba233a39fc73f07852c8e581897792ee0d52590c1810aa2071a525c57114952c7e05e8ad106b52c76156863a9637223458cc629126d2c5e311888c962b25cc49b4b13893e122a588c403074928ae13b8275043228aa587c47d0aea00dc1dd4b0d850e0c0c1a88b0b92ee2c0a584c57108ee)) (q (ReplayFast.packedGroup 6 0x226c141887e9b0f361c6c488909b0f0a4c6c34cb38aea32ca522c05d14f229141b54d9191460a0c443421b8c3a186c10d8d8f8afe17d26c6c15d06d533c625f85d51b1633c43b64d8b8a7e14b26c4c87505061fda6c3c94d10e1361633b8a909b0704f414d8d6e822f045c0554d81811a11cc2134d7f8112009c05f49b388b626ca6becd7d107a0a4c3f64d7d85220a5c3fb4d7b9af220f413f88389af30a4414088909aef19f4340894285cf0b9c16d88cc9aeb0a4c1aa482390460f426b9c2dd1ae308dc1488352998f0e1c22684bf198d2f0e33a8bc29323242c4c84aad92162ab26b7c03108b202fa6b6c85702f220e26b5c749000935a61fc83f70cc5359e24884bd09cd359620084e284f3028c13c4d63814a118422340f581ea03dc27646858d0a1c8c1bc4aaf8bde2aba6b0c5b912c1278625a85b70c95053e2f389e08287053c0a1805c9abf169c3224ccb890a2dd466586629abb179c33181210cc90196032806309d5039e073848a9ab7117c31b4d5988be10a26abc13d0cfa0d6a55bc66f156d35562328b4b0c62158c2ba83929577094c12182ad14f20d9c55d86669aa7176c4e44d518d3602f26a6c45f1a99353e3ce8c388eab08ec2cd87549a9b27b431b8563072634da6a5c387087525ae0cb819312d535263a1843a9a4f026c22a83871a4e10e26a3c2671a8b31ec2974d279a4e1d1a6a1c55f1a7535065dd89a393462a92630c71f0e952cc623b8415077a00e4035806d18c214042428b309a7f04f454880bd1a7b1a6c3d34d3b8bce291c29d850d043206c269ac6f11a6934e632d89d709cd34de22f8cf69a6b026c1c38438989f0a2c34d86e1189e02f2699c46d056618d2698c07f0d1934be2b186369a5b0ac468b4d2b8aba18da694c5650c712be61428af89a4f1b2c29744bb898212ec4e44d25854e25c2691c471150d348625484fc9a3f184451a4d1d815609d268dc11104e908fe0a78143065a08fa68cc2a71a2f15b43194d15854e337a689c667087f10fc13a4d118622343e18989c88bb3151c2eb86068ba317642e889c89a1b269c5964d0b8ac614ea4f5c46713d52ed601784051a122ed43034d098a8a0e1c1d24d07888a09dc10c812106891c4629f87109a0b175457e4d03878e121463c49958cb6265421d4d0185c20d4a67fc1af04f532ae655843a92b3150c4ac423f847e0d9267ec40109d533de2238cf7088133ee2e1864a99f31d8c3ad871f19de0d6a67bc11f015133d62ea852a99e71c1c678c6f1086d33be36d86bb017e096c0e34997935a13aa350c27304ee0c0404889970cb9010635286a1008127160d689c499db0d64648860499d70e84674c52b12f61caa673c13f06b1339624f84288d83021c3604ce388a230e44cf871499c30e1421d4cdf8ac618ca66ecccd0c0d336e331866509720c042758cd9935a0d6266bc4010ab2181a66ac5990c01334e24f864699a311c457b4ccf87ce191a57ac2a915e9269609e89a4999b27342954ccb866617c2664c5cd0cc5331e295876d0de210d2662c2ad0c65330e2368630998308742f84cbf845631c265ec6dd175932ee2d783d095f308dc1878af9158532e62368634996f0a6c65b4c2392ea25ec6114cb7827a08dc01884010ab202fc35e86bb0d9a1c643ad860706b219542754cb588be18c2659c27d0c6508062a3819b0baa08041334cb1979a10e2657c131017132b64d38a9098df0e1c6374cab8de21db2654c71906a12b760e38add0179312e62588b50c5221ca653cbcb0c1132962c2866495cb1164572475d8d621d72651c29b046e2eb2650cc9106b527464e88428993f29441c1496d92da0712575caeb06b532762538646993711cc2154c99858e0afc17580ec992f0c34096c12d06a9319e1688c66992b0d5c649c60919231b3438d4c8f8596222a646c45f08812e0610c821b0cc900260448a4d06b600245c04257842605ac0f4424584ae0912645c6310abe15c41c94c398cee30e2644c30f04c92d2e2328b4a990f047c0554c858972048c27e46af8a5a14ac0cc86ae99070a8c31a46af8d5e0e22640c27d0c6931fe046842898fb066c565853118f71b2c3824c798706109263bc4a5081e140a63ac49b099213f2639c099012a25aa638c17d158e2e5436b4c6f8a9a066c1428c6d8a5e1dbc3848aca98d70dfc21549a98cae26a42ff45ed8bda1992611c28b033614b42e68c2304c531a635d875a98cf0b744394c658a9a0e1c1d283fb0c261734295424f849e0bd41b44c63897e195a630c41508ee140a60bc3eb07da305c5da83a4933708dc4cd4c5f85160a6c4484c5d86322a444cc8b0298b721e42b08884862f0c64565899917750c5618b83150d2131662828c578a122d5a62aca191105314e44f85090f1108161048205037d31462f286629883132c6204c4f84c20712626c22506220d4a625c50913c90b5e16882d710e9312611a813906b5311e2848a00825704ac04b80bc988b2b243de4c438b7e20d2620c46309f930fe11988348b9f173c2954c3d97e202f20c1c0250306071a0b0c1c702c207125f8cbf103892bc657884089877243c1e84c39827a0d5261bc309046e0b2c1a94c35941a220a39acc2f0e6930ce11681c6986316e42e18c2c985f16c42de8c2d920e0f4239ac93111fe1cd2615c8870b62220a60ac5b9182930a643485b110c9) (q (ReplayFast.packedGroup 6 0x305660a8c289bb3217c1e84dd792160f421cac02107290e4e01083929bab05ac0d94dd38a8e08dc0df4dd1880604ec1d28b9d973a02f258ec56d1639373e2d786449b9b19e431f4dcb8136114465743a1880215141d0497792ee098a6e4c19b0a9a349a658c38708aa32c405c4dc392260f426d4c8791b2221fa6ccc8e91b22245a681c71906b1266e14d899a947f112c22c844d10162b6c48e42998a8a0e1c3b341ad835a28fc14c8a6a94832ffc49d4a3f835a27163dd8a4111111a8654b88888a6b141451f41ad8d4214d44e281ad1a05353628d84249a0709f450b86330aba212c6c889cf108926a633985950926123c2e889a8835b06b44e286a1072e353426c864f04fa36646d4845f1a0636de00e8021088d36ce2ce893496af189c49a41ad96ae06b435083971a9a1364327827d0fb6340a5abc27d19bd06b66a680ad04fa06b43508d4d04fa2d5a6d4cd911b4f18a448b4b57815a2d5c6c887d1160a1e0a5abc0ad16ad06b60d68bd4872300841c84b578fb62c145ab49c584fa02b46a686a10a6a20dc4e287bb072e13643278d02938b1eec43f8d91138a22126cccd191a9914d613e85350c6528e63af8cfc8a6b14d414b86a104fa28e26c9c4bf19f928e66c988851362368a29ac29704fa0a6c6a686a110ea222c6c988851362220c31a8559147214d41808d99045e215417b86470c8a0f9c6cec5af1b37127c5ec4d99880219cc3048777134e117c6caca9110fd28e62c585991471364e6c88d8f939e21fa640c4b50c9128e632282f710a91a866a6867304fa28e46c78d93106e0a6c43a8c810896119c43f8bef0ad6316c35088829b270a5c13e8629109215ac3194d8f907e0a5c43c4a3984fa32cc43c8a390c65340e6ad845f0ada158c1c980a7991a340c0534d89835a342a6a6cc95051e32cc6a68d9a851f0a3c141829911490a3e444828f10e1353613e8633192a15b46a682831ad318a444f4d4d992a158c6c98d911b1202b413e87bb1a99325664a8871051620da64ac283052e20e255dc03b016632cc13e8db71b3a363c66f8da9157632546c889cf1ad136462a285d5198d363e45182871191361e3a1843492bf100c27546978d2e10ea4a6c541049900ee01d8d250421195e3e187bf050e1eba10dc277023a09ca108cd87129a1fda01dc573016632cc13e82550c72337c692821b0076185430d83df083a014432b403b8422187401d85f50792107432bc06f1b3108462bf85f50077014401d821089f319b432b44f38c2a186c1ef80730839086e12a821b03a600ec028895f083617d42bf861c8437095410d84f908360dac10c81b50076059221fc61d1b1e186a059c27d12e202cc6e1827d087e02cc6ca8dc2887f10fc6c840b39b8609f468b84f31b4e18940594db1867219926d4c8c7050e2282279c0b304fa17dc6e1843f09e5366e44a828310f1364e4428283114113ce312827d1a2e364a059c5f71b8609f468b80b309e610fc6c9c89f0506220a279c27d1a2e02cc6d38dc28167370c27980b31b0d35a646082871135325644e8287118502ce6e180b304fa18d422f8d92816709f431a844b19be370c6598db31b520e1c64a84b908da10d46d7840109721d1c3a186b10eae34240598cfd0d0218a443a4c9584fa17dc66f86670cc60cfc6d84b4387062b0227bc681027a100464a44f384fa17dc6e18cb3087e13cc19a8dc904fa337c68b8d691b362d0c27b4d9b84fa18d417b846d148a0a0c6cd88789b1b1d0c4bd8d8c9b370a0c6cd888504fa18cc29e85f7139e36241c38dcb0eda14ac2e6866309aa0f1c1e7849f0b8e190a6e5c3870de2255a6c6c52b087630862e68c20948b18a443844f384fa17dc21f86351b8632cc522824306ca0dac6e582f90cce13cc6c64dcb9b8637264538283111529162fb827d19be2d0c31a844b0c6614f43338665097217342f883cf0afe2914478893d114e333422f891e999b0e1c04d8cab0a5529166b4827d0c6614f466f863509ee190c17b84ef1b36273c26a8d89009e291410f8dc9050622544508ccd10ad372643c888510aa333620083870b3233343014b438f7e0a0c3dd443f866222bc1988db50cce0fdc3198b43087e050c6e4836a968718d46da83310cce0fdc27984cd16862df221fc3311b1a199c1fb843e9b1b014402b82431b1910fe19886330cce10fc6e4c2530396017408f8270887f0cc41b58d1b0cce337c31a8a350be20f3c21f84d49b8f116420086790eb1371621e86629b8709f46e14dc1999a17fa55dc27d197113de66f863512e22aec322864706da0d941f384f71b81370e68b89fb93f620126e0c1131b82332c1e84dc1879e15fc33189cf09a936fe3328663024213524e8c9d1085536f600e801f04ed36ee3128c528eb304c424b84ed0eb218fa6dcc8a7050e23326dbc8bb050e22526dac1a9067e09ca6d9c8bb052621e26d8c5850be136be4408293118527364e686009b5b0fec01183b89b5704440554da9910a0a4c4634da791060a4c4624da58622177c32c4d8b8c4e1fc23b4c8c104662182350c4bf0ed217540c886a08ed317546c58cf10ed202443d0827506022aaa6d1c6271b4318944414d9f891a34e26cec8cf050e22a26cdc881050622724adc33312b536660e98d9782ca06d24a6c94d0fe536564648293110d2bfe57f888c9b272304149887e9b13) (ReplayFast.packedGroup 6 0x69e49d85731271054e165835480833884677890f07e60fdc02088fb08da38aa020c04107ea0fe40a981a71205172e2b183e985621e521e5c4bf19e5054e0a983cb117e244c02085cb07ea0fcc6c888e30aea0fa43ff8cb3027a114423883bd0b3e008c44c809b061e02f469e8aaa8b3f0a9c31b43e9808215d423e8e24879b38dc1ac43cb9c3601041e2c2ad1a2d080616c894e83e304fc11d835a83631a4c39441a7834e342a020c041108506261c3843482b3066c388404190fa0104311890a80b304f411b82970ab200c467c8cfc808321f40208297050206243ff4041808222fc02c8afb0ffd01660ac80591132054c71481b082a70fd41fb815280b30fd41fb805902a7323447b4059808222fc1518153060202b421880591a39056602088bf1906244c44c83f507ee110447b8e27013608042e5415387ea0fdc646815302b21ffa0c4c97f113105660208afb117d054e0a988fb11ee244c2e5815911c636440d8415991ee054c47d891302b2226402088bf08e2320a0acc5cb16061c0c3d08cd11556240a0a9c8f7008222fc1e583cd07e60fdc1e281590ffe062444c8b0301361c1c35f81f111c611dc280812302a6208c0438629016a23fc011856b143d07c602088bf02b21ffc22a8031017a048c2368770831301046ee88be8083244c2e582370cea06c42ea8041131a243c02d885f03e20b2c0c441f18b9608dc33a85d500b6217c4c6890f05222f0c0c4ce131895016e14889de8083172c0d885d50a8e149433a818911320a4411b81b70796016c1e683c506020c246258627121e2d646ea827305521ffc02086010b16191416482f105e6217c41181791c0501060c4889906020c24625805b036e06c42928627121e2d646ea827305521ffc0eb83130622172c2a38675052208dc3e483e90f021bb43708e3915ea0094709885f05b205e40f8859f1c060102709c2f10c8a16fc709459f85b2167c70c4af5805600bc3ff8af511c538e614885cb046e2c840e388ff02f2217c4fbc2f113ed38de64886068363240c2828e12831306dc12f89130312240c0d8855d1c25062618785cb0cea0a4411b83cb079a0f142a38af90baa189c38982c905b6243c3818823150a1e840c488fa82b311ec0ac45cb8b96386e70d88fe9c6b0e1c636496d812210ea483c19112d9172e71085cb120e0fcc1fc85650c2532b665687149c43242c3108e2111fd38ce0bc825c98370b6c60d4e318456355a717c19b04d138b617686449c57129c27d415982b21dc2714c47508e21ffc6e488e298c3318421a4cef8c4e21f25acc3cb00b20afc16382f301d906c602d8b590a1a06c2389c2811595172e48383cb0b9616d46178cef0c4a23fa0d3c1a70e25389e481850d0e25389601b8a1e9c3f09fc18782628b97387c2e54e2386022a422e5c3cd078a172c710c5090e25387e1e583cd1c361cd270ec12f1619386e314887c9c3308ac0bc81f29c2f18a44624b6f951a2dba709c62911fd277e16c89de9b3324bc6cc89229af3142449b491387f20fdc33189129ae718a44464b6f911614246e84acd88ee11941c8498d931a35ca54acd7910ea0a144384a6592ea269c64484df966a196a177c2a91599062638c877909be0d62023c2ef152a0794023818914ca0efa2d6c84d16de221a1dfcda31c2507fe1df83b70ac20e520c4c1890b5a07fa70ac887046e20da709cdd11115384649586251245383e2fb8e070a9e2122706c9230c522202705c96910f1011e54a80469977230c46488bb119e36444634a65952a0bbc259864b0b8632ea023c04714c92656423883f108a214441c884b0fda12fc1c3866d013626526ffc847107e21146ff884a9c13221c5dd8884978f2f1c44e45439c12150c49785471261150e2a1855112713826424884d0a7e212a703ce070aa215644744e07926215544764e0586fa12c42124e03810e04bc5264ccf999e1912700c02f162137fe4268d9110a537f618c8262938f0f244e34dfb893e12bc5e84a9585de03a454a4df988e225426fbcb7715210ebe2b285230c3a18c41ed83af083937d631188a49be7189c4534df18c360f7c30a4def9b76229a6f6c4850cc537ae09d802b01791dce02587729bcf0ab46f34de988be322c69b4de784aa0db20c6c52302d206326f2c0e90581160e2c182be9bc724dc187889e9a1b30e4686871488af0a7422b4de1892e04dc25f844d1a71377e6de8ab087cb15c41f24ddd88da320a6edc17f02e61a32557c53b0a1a28d455781b08d9f16cc2d28c3a82831b3c0a04ca98db632a2636c19b0a8631b25aac55516a9374631489349a3717a430a4cef8b7616a461d4c9b86fe326a671c49f0c851b4614386d0976b08e45da4cb7805a32da572c45915c91a1614d8684960b0a4458246d18cea1b42666c29719dd2ed62ac8bb4999712fc6714cb788b23742639c45519992ebe1f78bae986f0f3c665423f85ea08fa2e8c3f10ba1272e14189ca89770fbc25d496b802e25aa572c681196d1cde00a8c7280130a4c004472f8e6e1cba342c68115c90dbe1b78684960b19d461b4a2b9b7a28aa2ecc0031609089e11385d89a0b14fc6824c8f8682346a598c5711661322e0108c8a98930a6c6244abb815a2aea5edc67717b5302633a8c0898630b4464747cd89361f325c2c01917092ea65d48c2f8b5e30c2614c5ab185d)))) (q (q (ReplayFast.packedGroup 6 0x5042258a81897e0e1c5e282a515023612748c4bf070e2f1425f8387086a04dc25f86770e961d0c38f875706aa04b46b3813507aa0c444e485db18c5031e0638a968c3f0e1c5e240c782820a9429a861f014a031c23986230c4222146d48883110e15a4748461f88e6187c25f84b90a6a0e4c2248e828c3f19dc29a844b0c461ee443b887b110a21e42a4846110fe187c1c38cc7151a2f1421a85db0bbe205432d8743026e0c4c3ab83d51ace04d44e4461f90f221cc43f83870c3d3a460c389f89c5322bc71482708c3f2f145ed41e78c3e247a0a0c14103ce11d446541e78282079c23a89289d1f0bec5094d798b4e33ba0f3c14103ce11d444441e78282079c6bc4e8d8c4e252a5e4c277179209d26bcc47518c3189c4a341e78282079c1488c6083cf05040f384751291079e0a081e718c311d442741e7828214d46bc8e8908ea0b6c09b84730cee112c49d88ef08c2247425f838718c2079c6258bdb1d171e740a94c61897e0b6c09b8677045631841ad41e78c7a21ac17881e69d1311d44174d798cee05046bc84611cde2a34625830917b61e9c38f870b02a60aec09180d908ea03bc31e864d190202340814e6f88ea24726bcc47517db1f245194b498c3e23320a0c141152d2c5e03281c686e30dc473788d2828305044af48598a0e2fb233fc3930891084e6bc876a8283084c739406380c60502109c67f162d05ae0b582128cff2164230867f052a14d42258473169218b43c2878b0e861d7c74184bf1d0a397418983110c4621dc43d888510f220546638387026a04dc2ed8b2f0d2a0f5439f4e5d9cba1e12743c82b070e207a742c015003210ea42cc4610cfe0a5429a844b08e62d243168a8514b61e3438f8785134e2a3433f88590c461cec4394e1985b23862741c62310fd3a062db8bd882d709ec0b582be983b04dc60e83551cff0b544394e699cd239fc42a82df102939fe73d8e7d85b6204a251c4a3020539ee16c822b06a5084e13d82bf042606ca73cc67f08960a74316861f0ab611cc4784e77853a39d6115835a9cd30d4c1aa822b026e204a5ffc50d13f114d65ff8e690a69257e3118874826b04d44af4e738c462202738c23517c1049609281330d212bce17889ee8aaf155c1ea84eb046a2bca096c313025939be25f843487170fb41c54e6d934e36144694e6b8d222f841128358952f188c54b48b9923e2f6c45c485990c22f6c42c4e698c462ffa14ac295053a20da733c62313f129b6536888b05c22152732c83705ba2142731ca7b10e60b3442a481b903627e2730cc6705ae222a41dc83b106d2ffe23a8bfe9acb19cc6b24e5f8c4e24aa72ec9a71b09396e60e83f58f3a2f6a0f3c1e70e3a1d7c2738cfd091a0fd20f3c86b128e0d541ad8301046e079c47183f497c708ac5f14e59894212c45ec4e5791820a6c4224e519b6e25ca6b1ce510ccd1cc63988d62966f2cdc48b4e55891a139a22bc55b08ad394e26986689ca3134c02e466b899e19aa0a3c155028e0172727c2f10c8938fe17d864b0a0e38fa726c61300ea1852725c4a51bad2dae5b58604830f06940c34e49966a18ca723c30116d939164d6835a9c8708dc66b4e418ac615d41c94c8185e60bec625873b10d52796023878e9157170c64048198b56190a16bc81905ae0b74455481993ca233216ac2d505b60b2c40c49e5859622e240dc2cb13c90b5645582d5103538fe25184b51bad38f625788be98af315c4974e3b8a0e0e0271cc4af07a138de19c827a9c570df41e84e2983520172713c64d0851381622e8e049c4b116c1c0842488c7118c2804e138956384a2a9c55b0aa623a21c0c38107a138862f283d09c3712bc709c5bd0c8537b63238ccf093e375a5eac50507250406265845b094e26cc32384fd0202023a0d7c1af17a9155e11b85569bab024405e483b859620ea3e4c63d05b619343e44dc390fa25be257849f0a0e375a2abc55712dd34f64c586670cca134c2f4805c9a271a243a784c4931b0cc4689423f847e263268ec60b14692b863408ae0975317dc32286470c16169c6f68ba88213042405e4cf9899e1122677c4a307a1327e1198c43827a1a041ad4bf384da111a5acc4230a4605a42838d6a968f127c45f4b41894e22fa4cbc13d132e0d5259cc52108492cd652385e704d614ea592cc4312c12bd62e68cec950b0bec4de4a83969a2d8c41a4a79897233f2521c48d09d128ae28383f6943f190c28e842c9437141c6e149df895221f2020c0411435011e0208046847f010411f41438082050a4c6c04117e50916020824487a301041e8432d80820cb2038c04100e1262e0208b46867b010419e494f808229e249fc0411671094602082509227010451542478082091a487c04113150c9e020832680bb010402e438d8082011c00241b183620e32485c041008e1e42481c93f0a1a1daa173c2e710620b7440d48ff964a252a47dc647199e1914542849d104616bc40948f781722cd467e48e3893e12bc6eb48bf993e109244cc06f00ea074a43ec45d12a1217e0bc8866908715c431c47ff8a1a1e5a3e4c2c905b227bc4354771982a21b42da89428e5330543224711914e12cc40b46ed88e22a0a326c82f0966251a1eac4e707aa13aa1fcc8310962128461d43f78966127c257882287eb251c435864d1281054e184815287e7143422e8b411485) (q (ReplayFast.packedGroup 6 0x4cc1e586a089bf25d44d384df04c904ce1e5883703ce2a4c21883cb018e0a34444862110e204cc61a4389893e38ea099c30f0cee066c2a585491596115c547870512ea1c0c09b86cb0e2a1e842978133181e196c00c838909861c9c7354a638a0e37ea1e5c88f14c60f2c0638d7b053a19dc0638df5061e188c3e4891d15221e9c38f8e7b06aa21ac09b8a85105d0f2e447829d018e35ec0f38a931bea0c3c33b8623105e1f2409b835514ca1c5208cc3cb04c903b608c80ec97cb08dc2ea8be506b126666fe89990cb531864ee8884978b2b2442a8a13110d2dde4988a1310c92cb64428b7f110d2b2617d88549347011c4fc465d861e17544d1865c802b00543e74a97833637f252ec13f04620d6252dc4df154528fe2838c0c83cf11d40f38b2c944f127c71c41e788ea079c0a04671833625322adc6470513127c257885883cf11d4338847308c2156c22580c714b604dc0f38839109e211451f830f05122a5a0f3c0c70ab6118423984750ce2296c52e830f1592079c51388ef1bc2251a564c0c708ea1184239855b0ce2296c52e828d08962b2256dc23719b233f2564c30f026e19c473f8a97897e361469c87a7091a1c7c540cba706a92976452862310e1296e40b8e891022209440f830f1cba115a099c23502660d62502ce69142638522adc55b08ea2cb22adc4750282156c5024a3f94ba213a513c30f1bee39e20f3c1e71239281623a86a108ea223e54b8c608ab711d4063888f152a156a447ca5b109d156e23a8473096619c432382f3111e2814311887910e6156c5bb4a0585e6312c1fa8c80911f118423a8e7e853b188c5194015802a0f2c564428d853a224414688ca853b0a1414e88a48ce319dc33888ca8f0b3a3c431473184563402251c0e90945152618785488c3f0c3c184888e8a932e543c240c7818e223468380c71d25057e0af80d688a7276c65541879c8218da063c97f018d03fe2b980fe818f031c59641359c9e0bc42e185af01a3191c24f83d0814b0a940528a270e61031e0638337152e031e0a080d1018e0a946ef40ff848a074a063c0c70c522812063c0d1054a36f473b818701a2031c1c98adb1cfe28fc25f867711121ee443b887b110a21e440a84530a920e1c30f8137198e361c2ed85df0eae196c09a831301fd28fe1c98623121223743f0893b11de20bc51f8bc501222a0273fce831239061e73f82a5006e15bc0c380049cff28844994e77818e2a4a738ce7311091e2e3c588669cab24ac713c6271101341e15480c70c6932ae3148922989b2c9c2984bff893e12bc74b4bed8c4e23325abca9f106d2cce6d1888a962f18a45ab4aed929a11341c38caa9543247c312891694fb0bc442a4a578c5224c2520c62910512726415882d1b22207a068c0c701a2244e15486348f1b08dc5e1478b90c221746c888688acf01f412e422d8c4624a2068c22d01a2290214ac29105b205e44fa8e7a84ef21cc5ed887e845b034431181e597fe2212068c0d116590496626812506aa39c41ad40d181a2050207fc3d512a62722069c22d162d03460f280c70cee034c07f884f18960c24068808d111220bc13b82911cb62472068c0c70a4a222414880d081ff034c0f280c7052a09dc07f4371859e39fa13bc0a51a0e09d207fc62310fe21cc41b854b16ed034e33b80d3011a09dc4278889105e27fc14880fe84ef2a5c52d867701a602340f282771d06113c25f82950a9618b43c6871f06e22a3c09b86231cee0d544fc885506020bc455043718cee152c489862c84ef029413b8dbd14ad034e1b880d3066d155e3128932876b0dfc2b383b481a7031c0f280d306e2247442787e111ba24245468889105e0a445f68e9111de18a474e4371952e296c0f280c701a60dc42278e8286e3152c0f28295018e034c33b862d0f0a1e343c58a8d0e861c7c3af8e8306e212fc7428a7d189a04b4311887b102a3a4409b855715d929f60f28295018e034c2a586770c5a2a3474184bf12271e2c3af8623102a04dc72a8ba681ab0b6471940d3814a0354069806b122507960f28140875712cc5f341e584fa031c33b8a7d03ca312c18483ab018202344178c1d0e2a269c5ed865b166624721d5c27d0a4a031c068c0d1066f3a844a340d198960c2433b833701de307438a89a717b6034448e43378c7a389a0f2ca7d1112213c33b827d0756023441789ff01ff04dc16d8c61111201f45f1886b03ca0bc455082c5066e03fc32343ab94fa22241d580a51d3d3a863138888875729f444480c707563a7e6308a7d123a22243f088dd121209f45f68a8d105e18a44998c9b11de3a462268e909d3b31ac4994b778cee113c5ed8b770c59034605280d087571494068c44707261114214842b090a0eac26b811501a13a6e2df850705e20fdc3254e998a121e0a74bc50707a139d616c8e749d2b17543b340c788ea031c44680c71d27188c4a44cf58a8a33d2739cda9110d031e23a80c69b330b3c16588149acf21fc16d88249a1f366449840c7818e2cb673989288a6b269c5968d85123d031e063814192be232a063c5350896031c444890911ba1f8449d847308c223bc7378387097e0504048843b13261e845ed8c4b178a20bc5468c60978b0e1c25f843b13261e843a187570cee04dc6b3813507aa318c32d8da50bb6343a0a0c4611cde14d449d847311de) (ReplayFast.packedGroup 6 0x372444f41638572058c0d1454b8a9621523c2c031038902d609c8c4900561c6435d86db17e202d23a6c547046e374c0e38199005600c457847318032004c00b8c4d03891c9e09c802d163d1c2e48582e68dc708dc5e046d38c3618742d385f48d8f19bc33a89428d8712ac32146ab910609fc44f46a19af62a5441b468f84663352345c6470c8a1274556465d870e33d201dc7f100760a7c444462d81261a2a310c75f182500ee3f881ad0536221c01d88368bbb349444345cb94da0b8c2a5c9a3102912f625a84bc8a932aec41c452d8d76340a293c5071265137e1158b5489af15b42df8b68898715d45d04207840e14b225ec5bd0c9512c62468a488947026c08c43bb8e3a1d7c38a89a707aa0eec27344a185b60b643c28826893315d42cf40e988c229bc43480e913c2357c6ec44619156011c5af8a6f01d235aa229c9e10c8e35e432243cb8596312c16d87eb05b227943f743bb877612643a6868f0cb6196426185dd0d550eee25e865a802b00544468187802a061a146cc97013e13046a48714830f1fa43148b148197066c6e940c7805e25aa03ac30f12ea269c2938e1e802b00544408015019601d423a82b108a501d611680158196005443a80751692232c4f489ed002a21d403a80cb1692232c4f489cf1182172c1468cba80eb005406580c7079623041dd84750562172c31d818700ea32ea210c2f10c8d0f2e065846107760ac402543bb945e0056065895d00290a362b98794802b0054350888f002b032c0638015051a11d415885cb0c76061c02580751ce10c164e48824851b271400ac6770196031c00a84750562172c31d8187009601d4101830f04fe0c141468c1b0e2a269c6c28677061e09fc60d8715134e18ec48c8bbb12350a3623a82b10c76172c4e4828c860b11d4549428d88ea2a4c41242039142228c44d8d91112901d61588475006e15d458783bd06fa01d2025c18713d6323422389db023e2d1c26b4015802a0f2c13f830f0cee012c311891d077618f4417864d18fd012e13f830f0cee2a4c311828d105d00561e5827f061e18f433b80cb036e112c2308473002a108431189091cde23bc25f8119013e115c744864d0c522a4449987a70f4a0c14323871f0e121c2c378886b05e60d4c52e8e1f086a312c101804b070e0ae436981db0345115e33b827f061e0eea210c63d05920b6c311864d0c8d0f2e0638df480eb108402880751b2e22621e0c54f0b3210045c1438b8a0e2f621abc23315c226b41ab43058b7e38fa162c2f30945049615889da8197032c092888083cf169c1e841258196397c06588c303ce0b140928675037318a40dc8922824b032c4618847018e227409289250a0a32aa092c285061e1f4c46a88f90336350456589270e0225d4379870d0e2a39ec4318e8f0b72209c72782db116625dc09282bb01ba03c46ed825c858b032c116424d861e35020dcc9bf124d04fe31288cc82671e8c365854d0499038e25f844d1ac9032e065887513ce142470b40cb81c6032c5ab412d8c4e20da071c0c7152a032c33b81e7018e04fc0718871061e06e4096830f0cee04ca0dcc0c710e20c3c33b813309be1c52099c88b03762052071c13f0cee031c438830f0266038c096c715134e3652071c677019604fc0638871061e04cc44580ef0e6206e462582d1060a0d4c0968235061e19dc43f87b910f609dc25f86a70f4e266436186e30e121c2c0c98aa305720aec04e80e28373268c42a41338266032c09f888b011a356425084b117b2141c6d1413f8196031c6f9830f018e032c09f8df303ce06e438a838b0cee115a0dcc677183629c209fc0cb018e15241e580cb018e37cc09f838b0e2904fe07786771cf6189c3f2890d123e0b1425f8c4b05ae22e44cc830502a60d4c09687a7032606e409f86fd0e121c2c12e86ab0096322415c82bb00f21b1c37280e381c60f040f042c592160b122a4c30f1be50f2e04681331ab203bc06586290c4e0fe42838934858b19dc73d862710d9032e06380cb058a35ec41b42c5818e032c41c81e7058a211441b8839061e19dc5498811077732b460d42c5861e19dc5498811106e0a3660d84570e29032e0638a95051a079c06380cb0cee21fc438830f152632b41e540cb851a04cc33b81e701960c3c1628c4b15260e2c38a8c1b160a209441684bf16fe26640cd882a858b0c3c33b8a9307161c547348c1b05890e2e314830f0cee25d44d38acb15222cda162c2f1142619dc412882d097e19741c540ed857e03b416240cb851a04cc0f380c71526205c06588a10c522cfa065c2db1136225c44987bd0a4a0e5474888950c52227c1bf856b19360eec0658638889f1c544d38bc6851b031c54a81e7152619dc063828d10e20c3c1e58715172a07921e5c815183a205409b8e6906b20bc4502428d83ce04cc33b80c7051a0c3c22784570e2a306c1e54457861e2992227c30f0cee14940cd8acb0e0a1c0c36587a10cb612e46468385072614bc29e8ba087972a4c1c5cab310550a363148c52837704dc171835482670f2c41b83cb026622220cbc6771cb504ce063828d0a920c3c09983cb0cee18842a589170fae12fc2278a910f4e1e943d0871f0e121bc43c382631596255421a84570c5a065c1c581bb19cd152e063828d061e19dc43f8a910f4e1c245658a0c8a930f2c06388708267))) (q (ReplayFast.packedGroup 6 0x93444247ef88da02b41a4883710e20acc6948d2b13c915261a482870a911b8e1df85cb003211b44df8b95106e221c70a85050cde22143f783010dc51fbe43c855900621eec3378393110a1fbc42a838d102a04bc4cd87150e32269c35d86db180630f425c8455191a21fa3f7c5d50ab219bc2ce89ab0c0212e43bb8c8d12f62bf443f43d3897232320fcc047097e11641c38cc708f20f4c2e683fb03f118863378c0f11f21e9409e86208f5b100c688474586220a4c39b8cb0824b0b7414981248e6b30645e68e848dcb0a4c097808713ea0d52355c9a712ea296a296c52d017916f61158aea8acf08dc5678ae313490b0e597848f0e8907e631786130c3609440fc82c288f313ac3ae83a487a714946c38bc90d6e37521e5c87f10e22204187809b19950f0e2b9863084c711b45bf40a788be029a092c4bf1a1903c622c84551229033e0e181950e6d018e24d8e4a8033018c00c8bfa80c700644998a750033193c1a480190796018c0928063003203c41e98a5f0692193c1e589bf06921a84067864f030e0f2c23c88b9180a277448088d9114224e41c988eb061e08dc56187f90ab21c5438c891912ea1b6c1318265013a027c01481c702f20f0c4334479819e189c5dc43d38f5a033a078c01900c6033c3278349030e0f2c29280f1117225fc3508c0507261fe44df81bd837a20e441f8845109a0c3c2a283870cea3a5438a820116490f0e2df8960837b06f445188ed12360c3c0cd871303c315341c38d44837b19d42ea8237049a151c3c68c4b13ee35b44b0858b0b7a16ac3008bd10f02339437e856681e3006403180cf0c9e0d241e580f110a206f4453824d137e250a0dec64f0692061c15487951a9a126c0c9c4a5020b141c61d40f18032018c31380cf8c9e0d2400a8837079625fc4df88b2818f26fc44340638692193c00c83cb018e018c532884880c7031c00c80cf0c9e0d240c38193126a0f2c03181e1125d018e00c80cf018e193c1a48187032624d44bf889f0d56378c45c84d90796149457c871313c21c04379870d0786312c15d82b91ac21c4c38286990e021bcc0cd88fd10ca2d8c115897903b209740de810501e2018a1e1c8cd12c20bc42d38b630e6a097403e8ce4818f006431480ce805300a406341e1894e1fba0c9c0190c4e033e441895d0c9e0d2400a86251116129c5d3897f10e20f2c41b86a1019e22145968b7f19a221e42a882370cea0c3c3278349002a21ec43b8ac30e2a1c6c1ce89750d8a269c59f86cd111e30044398dfd05760ae432d81930972120c0f084fd09f61b940ab83c307a6107a067c3490c9e00544bf86a1106e21c418784a70796066c126888708121fe443f880710e637f438286cb0ce221e4584857108f2105406783bc900f32fc44747f9939e26cc060c0c1088d1eb6327834915a6061a1e5c47b002900661e587ed003227ec36ac56d0c61146674a871488af2e8c7208cf680330f2c3f687f108da117c40188011b16203428c87f308ae1fac2598629100a006452488088a33117c15385d90f1d0f2e3f886d51b1620345058bff14160f2c4df88090a32200c5088677052208dc2ea878d0fea1eb43c0871f1ae20d6c18081370fd60bcc5a447ad99ae1eb228cc4a70c62146450547ef99a222fa3d6cdf90ff51b563f8829108da117c238880310021fec33b8627101a1b540cb8bdb0fd61e9c38f8b050e76202474787ee8dab0a443fe87f90f5a1fd454687eb05b63a44403862916a10066236880300322842328c647095e127c6af83d0873b16640be87170e321c6c3b286db0d9a145c0e3839d0c11006622f8471100236443fd40178032005c29745e18a56194421a416392ea1b144d38dfd05721964104857d02c6178436a877497c70b241788ba09783223c4404ba59112213c587886a974304bc4cd8c3f06b52e5614d8293106d2e0e2c48b6982de14425afc69d0d6d28c608b8cff146209ea5a4cde5097a2ff41e84b459bca12f45fe8dd682c7058c6fe4b3f92ea2d12162c07d05892cde17982f110251d361f5874c962b19dc58a405988b201624bbc27f12ed2cc63368de0961f0a445874af185262bc21b8c34906e11d3614d874c962b114469f43578d020d5a02cc68100b10c7618e8ba4904727dc41140e985e603a24ccc3191331012e22f804a961f0b645f1405b8456016a578c2db1c0511861798460837719f40dd40cb850a032a0cbc309032d2b361488e7495670a4473d4a958d02390a0f8c68103e10b3e1678e1c91570bec455454998be15221b8c0ef06e12a463368a9095270d2473047718a261dc2367c3971c1d19762d886ce88132b3464543d78d4a1d042ea865d0c02181c1eb8408927f162c30048af854a22bc49f40638026018a547c675040129c62dc8e4e94cb0ac431a4a5d85621fc224cc4770931281625688fb102220d454182331c0523ee1788e4f11f616bc323849d181927ae497878d126127964438af9110927864028931125e2b4c57c889e938b221c3c689ad98b618c2411c2c9095a208a485c82d0f1a20aa47dc4ab19f523363228647199e169c24e83d091730b2416d82d911f522ce4598870904719143238ccf0b56127441182df1bb122ce23d8c61049a221a256c4ad1515223e42a8e4f05e2170c2d78647093a2f62126c67504991e8e23b8c8b16611e1e6e4887e8347) (q (ReplayFast.packedGroup 6 0x2b42fb834f05a209d46b44193854e34540c9893884eb0a9c68a8275022e0b04178852f8f16218a168c23306b6002438c86bb05a10d3e4128817104e34544e442d1810e2bc405f80b9030a05dc01688d711fa1cdc48b427390e20a9c4b88aef1ce209ca02dc0ad00b6193c1a4845f1682273c31882b3014e14cc1c940f78d9e08dc0188bd306b62bac38c81810f3e1aec49180871b05016e07b82d10cee016c1eb88e680b703dc168834f0cea19dc16183010a5e016c2de80e90062155c2c18455010e1bd40c08b6305e22dda02dc0f705a219dc33a852f069e194c161830f169a2a3429a80311b4e115437a808700b6205a29ac3d7108d016e0188da708aa1cd437a808710522084413882d00b6098c415452f861e21c441b888310f61ee443f8881110e016c131888481ef0b0c1878301015a0d2c1a680f710f2225416d8257103d03de056846101ee22e4297853501d114be16d82c91ace160c4098811097e284c02c882c81ef02b423082c910e220dc441887f10aa095c018855508aa284c1608815110e045c13d8191038a1b7c35f875f017e03dc5708bc088c30b6416f887104ae2052168c2c3061e0c0405682d108c220fc43c88e9112a21740c0825705e2284c40f88ed046e2bc2230c4610a5d14d612b889d1072226c25f805888c311843148849122e219425f82f100b22dda230c629124614d4432425788c2095a2dec84711f620d22c1c3d7104d155e43089150a6b0bc464e452f815a21c441b888310aa29f4018855508c2284c1608815110e385408b899b120e09ea168c30f05a21126522889e85a307b418080ad05a220fc43c822b16c6095c578881e85a307b41618301015a095c22482d1027a1032224c629169a2124414822b15e1103641b88830aaa00c4067425789660bcc537864b057e045c2c1825704f50f5e2368b4085a320dc44188810aaa00c406784ad025e2052161c0ad04fa0a4c01d827399722202126c4491342122a11ac5d5053100360068bfb001a04962ab8946819f05f42de405b86220c4c180838708aa00c42aa829b00b61adc36b872b07460e941ba80cf046a04e461e40cf8d4a1d04206405b86020e1c3a1897b129a14ac0c8865512da09ea006c019077e003402d80cf026623c449584590692247c09288a71b720b42092c7e7015a0a9c0924193870e12fc22c8677027a0c0413982750322024421d874b0e8e1d0c34d86cb0eae02f4275839f0a5d033e00683bf10a2033c099c45f1ca1033e00c800d00b60efc4958bb9123e12fc47880310536116433b813d0fca237c48683870a9a36446e48479198e250c45383fb07fa100c2e685db0bbe159444581330a6a1adc36b87151b0602f46bf8c3904b6033a099c29b027a0c04688847f165e19743a586170d361b8410f8c3c80b70efc00c80ad08da016c2b6859f02662f543fc4133801a0efc02d8019123e141449e88f108aa0e1c1a4846d0ada167c6dc88a7061e026c5c5826480b70034428800d08da0efc00c89bf128604cc625805b17aa131c0c987ee80b723c402d891e82670a6c618878d1771016e23689bf12861b1c14d84d9111604cc5dc8559046e0d241c385d51d2a016c38a886d0e160d4a099c4551286156411b86c700620a6c3f288df121a0c4c1888505127a17545da8be10266328c0b0817f1bb61cdc04082990d6e02ea099c6d70db625ec3bc83d6801b0efc00c80ad049a0034161813306920b0c55d80f11c4e189c438887f05a30c3c25142c3815a0a9c4e781f99b7a04962ec8004801b09341df8019024a0032099cbd51a6d00367288505025a189c00640f181e20b0c473400d8536220409e82c30c4207e443f8d8510ee21e444287a70f4a00c41c3854d02661a6c3778b15074638040cc81951ade003439b42c381e2114447241f986220c4c440813d053619bc310887f097e1cd443b8879110a00c41614125849a0efc00c845f03f2312c18482d1024a20da168c29b05a20c243138e271a1a12fc43f41f98c4e117c0fc8505089602b43d6899503f21eb422f85490f7a223c6c287a70e122c0c438488f88be3a623dec8e7122a22746e489248f5b112c22f86210cde0c3c18983111072225444987bd11362274018813d16b60b0e25f83870a9a0b0c23c8cc707fa100c6a941f98c4e07e2092c847024a21120fcc50508be19bc3d6888f172a22043dd88791ce220dc43f8885027a00c42a684bf1a1a0b240fc8a6c911f1eb422f844b17a6205433782e3111e0d5438a87170e321c744c186bb0ebe3064440866f134e196432d82e3092e39b4548863f09da2464472857b1b4a2eba447c3490536395c41f8b31108d1eb6225845f0c4219bc440813d0f7221dc43c883710fe2214018854d097e0e1c66382c308f2176c1fe87ac900f361c35b47f988da33da126c62704991fbe26385071c49187e2e5884b0ab223aa2e5c5450a8e20fa126c46d077e00641a4824d0ada167c55d85cb1896319c30f88710a0a11b433783930fde25d438187150f422fe41aa865b102a048c25c8d208fdf2a8c5818091088e21fa2e5c5cb141a11b42b6859f10e20d2455d80c70a970c3c3378bbb0f4e1c7c55b8355046604bc2a546e388da26fa126c24d18960b4423683bf003226fc5ca8837110e1e34506424d88da0efc00c80ad06921b8c3f78e6510e20acc6948d2b110e) (ReplayFast.packedGroup 6 0x1f45728e0c81ef2f4c14d823706b21c743af80f708b2159c67e838507a503de14d8881104e0b6c07b41b1831a00342328b40831b01640068019031a06f462581b1107e211422a81e70dc6211c09e8677097e12c469c41e7836206f442681e708da27745ca883b109625845e185bf187d06c613a81b10b620b165ff8642836303c414d8311058606c443c88e511ce0fd458242c3910e246c49382cb069906c614d82c305962c140d8878d0e2a269c6c28b3a837b06f44228b95058a079c52484af093e28fa0f3c64f03cd0b1641f84ad193a11b4253881113ba2924425884d070e172c33a851917c5079e2828dfe837b06f4162887911ca239c33b84bf07b623b44dd8a8d13ee0b2440f81e710b90f6e33b813d05362f944c742c5837a03c414d8031058a26ec5248a8d13ee0b242468bd3077619dc440882707b6218a1ddcbd306aa1c6438e86bb0ebe02fc1dd8087104a267441343bb90fe267444042c5837a03c418882c5110e246c493813d097e0eec0bc88691b3e2bca1ddc9050fba236c289863d077621a41788728877704f414d82d9159a265c372840307750b160de831101e20a6c161840d024604f45e984b305e612f45798bfd10c60f441628294881b0c4411b8559006203c414d8ae706b205e438c86bb017e14140438e9b0a5d080e101889c836308dc2ac80310536234c3e78915027a10042b3868515ca2b9c1e6800f010205cc2ea81b0837b12b423684a712c2208c4fb89dd149206f443c88ed103e217433a81e6837b0a6c289863d006206f433a88871236309c3b88455025e0f6e04381790de906f62c585130c7a06f44438c270ee2079e0bc86e4837b0a6c2ac823706a61c6438d86db0d9a328c30085d510be22120c6c059001a00640c68c4b1c162e540c681bd108a20ec0f38847069b353c5ed41e789b214d20dec34d037a079c131c6771c19079e2fb81e7027a38320f3cb9503ce054c38a89a70c52245c5ed892283cf2e5443f8881032e155c166840c837b0d345ca818d07b611b425381bd024631dc63c41bd84c613dc22a8031037a18a4497854d070e079c03e80bf0d6e1d0c4bd85e083cf11b42178ce514a2079c4b041bd894e0d244418ba70c8e06f45648d6105f90f6e018834d0bee2e5423684a709ee11541ed8123025e13f425c865b0f4e1c7c39d8557148218a44328c1517cd155e5e2881487b7129c1ed8a80869b2e540c6834d01e20c4412d8557108a211c41d8583880212fc4cb4557862213dc01882c3046e2c1438a8719134e1b6c5ed8b2112450d36168803109ee11541a6867504b50d365ca825b094e11b411b834d024613f425c865b0f4e1c7c299cba706a513de48b84a18c5221fa230c69d11390fde41288171b9220aa1edc4a708da1c5438c89a70d76196c05f84b900fa13ec217840f07050d36253846d06b21c5438c89a70d76196c05f84b900fa13f427d842f07b601cc20f41bd845632a45aa418d87ae2a340c6883f10f223a4473881f030219dc182418d87ae06f45468bd301e22e540c68677108e22044918827094200c40c0834b810e1bd20c6c3d7037a2a345e98b95031a285c546834b0c8a191c50985a716c60c141fb434b80620b24178835516c61c6437286db1052137c59b418d831a333c32286470b4e366a0dec3d701e22a3418881bd107e21e4474881f03020c12188c6770cea249a0dec1bd0b5a221c416830585b61b9212dca57110d06f60de825b05a327f4424425b8d9e2e5412d84b30c96162c16182d1027a32aa168c031046e0d6457387190302333427b8922858721fc44084bf027a2b6a12dc031046e1b3c5ca8bd306b22b9c38c871d0d761d7c05f827304b603da139c87f1b2622020decb9505920bcc5e9818d01ee285a0c6c2c9172a103453e405b8c8e169c5134059801a00641808309061e312c161805b00b204cc1398d19112a063444e81bd14c6292212bc6fd04b906f62828202831b129c45c84ad12c214144fb8a49102e162c4508857114604bc2a285d50cea08cc650860080b3006400683091896016c0998058816b0e4c69b4059803200341848c4b00b60c3c056834905a202d441c889511360acc0c6889d097e01644da88a2831b0d2400c80ad001a0c2462580b505660c3c02d82d1058611b445c8d2913ba06f445040b58602016c16882c3015a095c13a80b50aca26fc2d88a4913ee108c0c640b597a603c432785051bfe02d4476891b127220b44938031097e0e1c0438807017d02d63278dff17a603c418883010cea08dc30f830511c22344472881f05b6021c578899b001202d40b987190e6e1aec05c4305846e19d40788031182e0d2c182808715c90d2e11b867517a6245446a8827124a0b6c0438af10baa2ed400481730e890b4613a888105a22924257849f07150b462828e7084eb11b42538d4d0c6103a60438b0e80b702b4327805b01d2117c5a0804b80960a9c67b8b970725064e119818515e103a602d830f060209cc4b4830f00b60b0c07486770cea0f5c0c9889c81d3016c1878301015a09cc13a82c906960d3423082db117203c416884b304ae03a4325889f11362274200858b0a9e12fc65384ea85a3204c509834e84eb0c04187863d015a09d412b8b6f0f1109d6180830f00b609cc161831107ae09d46b481939a4a0c3c451891b0326249a13acbd301e2))))) (q (q (q (ReplayFast.packedGroup 6 0xc041848c4b00b228c4160411782c60034691801900b202b41ca80d3022e0b440b5c3111c1a096c00c8237134a1c544d38d851776246208bc019015a0c041848c4b0582045c0b5423588a2128a074c847108a03a441c40d388e2034a0cbcb83057d058e08c8059193904660b1800d0232222c5d98dd082c7003408c8bb31b45054e28780048233054c4458019015a003408c8dd082a70064056800d1b460466238856b06fe065c60540e981361144187811881a715ac1bf8c0a80b3003406984c3001a034c5d9800d02c6034c02c84671a46054c33b801900760b240748c4b0612096c61c8715134e302411a865b097211041c7818c846b0fcc44240e98cee006409e803b001a0bc417983f30a8608d40748835102221240c9884c846b19dc164888314fa22144438c9f192217543474153801a034c5d9826281a7003406980f788e2054a069c00d08e22b5c00684710c62034c0068263046a058c2b88a170cee006409e82c901d2312c00984f681d30bc41798a8301ee21a4074882c81a7003423882630cee006409e823502c60b2441b887f1106004c22884bf18960bcc53e881504560d6c38a87190e361c744d386db0d9a1d7c4a983d50c6208ac0be84bf10ee1ee443d8677072e14f42b88c5b01a6221c5558c011a21098e02c8e0c846b2e5400c41978a0a0e520b1c00d077e029e2b58a4e80b30034602800d08ee054c053800d00b2006405687a314ad029e0068c05001a11dc05381538aea18c2053c00d08ee029c57b801900b20a4c16481531896058c17d8a170cea17dc149823713d60604578890a82c7058c0c6c629125d054e33a829305920bc41798a05150603de11b8af11481029e006847701ee063405381531285029e33a818d001a01640cb80f70a0a24f424c88a7061e0b2400c80a7106204bc5df8d74832f006402c800d015a1e8c0cb81b18c4e250a0cbc00d01ee15ac00c80ad0f461b1c02c818d10a2029c11b800d06fe0b2400c88310a0a266c578893d0e3605c42ea85470d9a24fc291418d8c4e016207bcb1700b3003402c8a4b110d016600680f719a222146028883094e11dc00c80ad0bee19d42ea853f031a0164659849910fe21c418781b10d3a312c3bb868f14f9063633a85f7059200341cb8019172a20dc4e28c4b05e20bcc53e88150d1e32445d041638f1a30fc5e140f7801a11dc59980f7110e054e20a8409076903de1648b33111619bc0068019069217dc07b8cb3093221c41878505110a38242a587a705fe1c244ef8b9a81ef0034599856b09b2029c2fb8e15106e00341bf888b0cde1ee41648019102a266c38a89a70a0a221470483130e361b3438c86db0cde17542a386010c0e162c2cd852302e21d32053c4a91bf101d6312886480971a2c4a0400d801a2fec0068a7680270c241a6400d803202b400680a70026016422f864f0095016622f8b07054e115a009c0a700b2003400c816304c603c401d80131896054c4dd85051a4a0b241e580f711ca245433b807481ef26ec164834d113a026c52480f70966209a03ac8f511a61f3c48a889b123204f461c89770e2a1c640cf81a112ea269c03a86bb0e5a2a8c32c865b1afe176c2948baf144600b41d24153802600ec0788311058609dc165815307ae06342c18196840710044cb4197913a2c0c38187a118122cea0c6c2cb0a0a06320a9c2cb062203c42b6825f0a0a167c0c6831b0a5e135c21189ef05f62f4c1a78153032e08d438a418d922a246461c879d1811004e0788d19040626ec2828a49151a0b2424684af093e0d640c68bd3007603c41eb8d7507761c5438e80130ebe09cc4ce846084e7234c48a889b12320f4427384ed12ee15e40d08bae8407346401d80f104e609d41ed850504ea0c4407882030636128c04d886301ee3a6a13ac3110712141413a438989ae0e24579427380760c441eb80f110fe221c4408871027a1a743ab827286372a3c38a871d134e1d7c11a813d097e2aac67e88ea846b239c11a892484eb0d244728915123624643b4813d080215142ea83cc84c7029c0b181e78ada330a0b1c0a7036e0164006801903ce09d4625840d085e098c2fb803b01e20f5c22482cb07ea03bc655813d18721c5438c89750d8a269c73686bb188a0aec5e3831b0cb635fc241897702c62a8c0cf862c889321fc4408c5d10e110be01d80f1036e0c44161827705960fd40778cab027a30e4368844e881b00ec1c880ad054e17644b88311058609dc165879718721c544d38c0917b6196448c85cd1b1109de0788879110204f413b89d704e509d607882751a4a2a341fa8358831b19dc48a889d031a209a1fac03b089213dc04d84a301ee209a1acc03b102a0f2c16f82c91426215213ac03b01e209d468a83d706b2246c1edc9270946228a1ebc3d711290d6668a850d062200ec27b8797027a12fc67e8757134e1a745e34275807603c4687827504060f5c1ac891b0946249a1ebc0f111ca128c4734359807603c4250809b094624941328c7b1a0909d605682a703f100ee0568349052600ec6d741e787ae00320dec5630c6106c60d88b0309ed06c64ba87030e2a1e84704865b190a054a0c6c09b01ef04bc04389ca814f063409982d1031a0064056864f069203dc0d8845f139e2dfc1598393014d03de00c818d00b200340d8831104b6382c22f80f714ce) (q (ReplayFast.packedGroup 6 0x26f20c6c007040212cc5468c4b031a135c50b84b309a20d5c09e82c309ee2c341198a5685870c0c1ab813d09b212cc26886431a460b0c2d380f107a2369c205807d16850d5e2598349015a18a41ab892289af12cc0c683030c860d2441b8481110204f4268887f013611445818b0d0e0e08cc35f88870172348c16185a700fa2d0c1e844d188be130c45f4481815a0d5e236831b117d06363218349015a386c52485ab07a20d5c0c6813d09020acc42689cf04662c344224481827a386c32185ab07a237e452483030b1615b4318844b08be120420584a180fa1474560448191ca246c20082330d022bd466d418d8c8606342b68521108e11b4212418d860618c4661844b08be245404d8b030e021c1c38686f10576063421b43578a2620dc615856d046618c4661845f11022e3c43f42038b1633b2100c00710d6080416c888884031284494813d01de18f432688a50c9e2224314893309a229244a08681040225dc049809b012e2474101819f1755080e1198681027a23743f0843110fa23bc22c8357040600242408d1289a30c041818c4b05e62d12250c0ef0c7a19344528349137a2a344b083590592312c444891d06062c0c380870d0c520aec49980d91322132458940079bde001c25a886c800f128419b8a6d000e222c6038dd0897b0c046918b910cca23c425c85e708760e1c49e4007800e368c33e813d06aa1c5c4c1871512ea189c1328b03106e024443f845f0786111c44385050b3a0e4c31f848d10f908c634e887e800f04b46d183010cfa15b465a84b1013611443138007073e221c64f859d04661c5438d863f0e861b34118439f88a2026c180813d1a462e443328879097217342f38437110a1d2c3a18c730d361d5c05e839f09d5001e04d830d061626e40034231886e12e426d8b6a800f114433e813d0f261e6c3cc87430e3e1a6c3af843b1aae02e405e8c1309d608c40038399006512c6313887e89430d240568337094212c4251c92b0946222a25ac62710a912c671384ad998615b46d1420193820802251ccc30ada3742250cd33108d12662b68d6888c339545368349015a330c236831b0a7a158c2b68e4119ee118442e886710c2026c4e1848386022e44332846389721734639446184660d6c38a871b12ea1b3459984610b9a199418086291606245a230c2330d1e36cc3004449913a11244514457889e115c6618e5e88af15cc0d8444f9102221c224c46d078510f6048809b123a116c507416782ce011402e40e789a2039a02cc33900b110be2178e7d10a910be16f82d91029108e2c28662881b183c27d440b8136272a204c56d140d0a7e720844682d70a7c149816a87eb32441a943899b9221e21a7c161038a066439b426b8abe0e245bf834f0bce18cc21e826b0cd10f5e3238643155a133c2458667057a2a9a1acc3d70c85053e54c84cb0cc608740a783f507760d0c1ac811d0cfd0fd613b84cb18a22a641e8849d09160af432343f385e60a1e19c828687b700845a543d79532132c1eb81130cc608741a143d79532132c62089630cc613fc30683ca841b076410643d58c0a173466d424d899e09321e5c3df083d0efe2c083d08777044c1a143b58972080e3408202871f134433343898abe39221acc4150996118a1a7cb7f0abe179c6e2853a869b2c1c6aa82b2863711dc31886350aea0aca189c71506a10c465ce83a2861f170c32143098b6e0f42168ccfd005a0b420b5c16b1111012e025892885ff181c5b684ea85a31cf426242c38b6e12d432142c18afe2f62143c6650c8e2dd466786450afe0f4210bc587042e17c213bc5b70d8509d6305864284e731a427341978aa205f40df416b815a02cc5ca4163854e36d208cc29b1c61018e16080598cce00ee24489d280330a7c14385491149004e28783d0801b046402c8163032e01640b18119001a05ac43588890f920064031803b12520bc462580131b8624720b5c0590232058c0cb8059001a04640b18dc300b2222416c8019001a04640b18063007607b44948677027a0dfc48487e1072e247422884bf0026312c179882f010e2e942b78263128216c4291817115e20974372823104461bec18986a50ebe05aa131c08705b204f41bf8c9f0e321c7435d875f0a0a02fc27583951b59065e4b786470231063606c84b9162505ae3a08451097e13ac1ea840a82a7054c471416380b229da092c08f19c9046602c8bfb0231018e235850700c6254208cc0590249045e312888a80b3003407b805881db189c44340e9926a189c441405981d2003408c8bb708e2058c02c801907e605ac423884b109a04f45ca88371ca20c440068019015a045c0768c4b1d162eea0b5c0e9001a11c4728801902c6003408c80e9176e0c442388059015a045c70680ed1896096c11b89a50e2a269c604818d1c1103b66db80ed0966381432580050b02011c2e340ed82d614440b7808f19ca03b20b5c3cf0b1203b208bc3010612065c62540e9801a11c400c80ad0692045c1598bbd001a11c41a48019015a045c159884302c62e54074839501a605ac327830f148a378a08bc11704c62d744fe8263822e14140068d2304b60064139826302c600346918311046e269438a89a704ea361448b427584c6058c0068d23062209cc00c8237134a1c544d38d85094109ce08b81630ffd098e00c8117015a) (ReplayFast.packedGroup 6 0x15e42c88ded040225942b789b704c5053e0a7896505fa199c3328a470bca238c3218a49155a12245b487b280b32224417886b05be0d2425389610c8e162c4b282fd0b822ab44c88941126608cc0c2825d0df21bac0f981d700b21eca06cc007066e20bc097886b05be02b406c894104662224080808712521a0464f81930e321c6c38e89330d761b343af85051276054c22e88ef0a8a02d20a9c4a311de25bc4a840d98fc6054c1eb404b800e0d24056804b109e20e4408812f01b221141598837048a18d206cc349015a0acc4e740b58d02100422c8b6519b5024e04d87430d3a26e421d406588be2dfc05a404b800e0e7c02580d900ca10bc049885710e2073c236889d0d02064c44f85071bf60f520e7c4990c61024e0ee812f0126218442a8087021e112c22a86310aea2172049c12f0c9e08cc04981cf089611c40f38681193e0b4438e88790ebe10045708cfd19b6123425c85cd0c862e4410141cf8c6215d40e741e7825e112c2368881010e043a0e7c233025e18c40de853d0ada073c043810f08aa25a20e7c879110a120c1188312812721fc3e788f511a6021c0e786810126064c47280a7122d073e48a81e71b4d043e04d81ee81e71a041e0406581b2012c00380ad1042204c40b8457046604f4340819d104a026c228842f102a327c58f89c300121c74185830d17221d7c25c8cfd00ca00ca06cc39f0096001c06c80f310aa215c43483c30896117c168886081e703cc45188710ae60f0c1678d6881e707740d383550c62112c079888705a2246a079c2df06aa18c4238839108960adc097864f09ee026c16887b910f621dc43c888306b21adc37387151b9602f4042807f004600b41f98351043e088c07988850bce14ec3318191097233cc13440f380fe021404d8541070e349c0c8819f039e1a4c34681710eea1a44260843b18e61d2c2f1810f0b2615f407981f487e721dc43d87b906020c2c1868b91148e1a9c25c88850d12067c576435990f2026c3a1823106022e4452384b91a9622121aac4d90ae615d4443891b01e20b4215bc56d0c62112c15b82cf110e0b46043809b025e07ba167ce1b0b6229246718b58856f386c48d85b119c63a5a0d3c12f089e021c15b81a7198632aa15bc56d0c62330c238818d11ce141404d8cb112490916043809b089607be20580b917221adc25c899e83bb02b40cec45f0c62390469b40d9905a20545208a2b1491012e1cf80070c9e1f8448488dd10d6229441782df009603644948681193e1c6435d8889010e064c6e58933123a024c6e188ee81270b7c64f87190d76372c38e875f0e361a04097845915c21254248868108b233f411980bf0172304416880270126131418587510e9e1a34390819d03ba174c35640d9846603644448a33094e191c4b089910f9a0af42e040d9894e22941a48c4b06b20b3c48e404b905e04bc16f88a51282012c444808703de036448e809b08a2102c6e583010d72291c379893b0c520974658893302e2296447741ef8ad228ca0a7cd5f1bd903e64b78a4881b31f8c1eb849f11c62ab42f28c510c2a134c122404b928204bc45288dd0fc218f432783491252012c21e8961094e053c556891d0992122c06c80f918960af44448a470cd2021c49d860d196213ec23588ee81f304bc16f82cf0606099438089750d921c3438a82b706aa076c0f7868301f21ea40428d30873f001c19b839f0bee118426c813d0d020fcc231886d114e0b7c1198c9f0e321c7435d875f1116064c0438af1126a372c0b8856d123e117c25188f110fa0dfc4e3852307ce1722251c45911ed118e1718497096a167464f89851b990fce1f9883088c3115c251867b08c2215c44e8cc30ada227c0c9887088c319ec097846088af209c661856d0893290440a439f866e001c22b813d073e229c41889430786222c225845f010e247c205809b1b962f3425e439f866e115c2248dbb1b46311c171867d027a26fc22f84b10c4e0e7c1aa82310e29112600383f38c4e20520d3c449015a15cc2ba8e410ac623b469b81a71236113c04d80871961063622f891480eb19942318666800f001c534807507e6398c0c68835106e12cc50b83578c86162c524884d046637e441f84d7108e04f43408c9f080211641ab871a89af11b459c8cc2831b0fcc73182a71a32349466f86350c66112c29e8575031a21a4433885d096632e44e7864310c621842c5868108020e1c6e085cd076b199433183010769063631985750a7a337c2598cb90c86162c12d82331c1a1a0464f84d70e361b34304840112d101d60c6886d015a001c534883500ea0a9c2b68d5b0bb227ca0c6cb5714d2001c153818d1a3225c42d089430b3224d20c6c00714d20a9c4b889ed09b635dc5368cdf0319143643c888711060f0664f8c910781136e0038a691a320a9c65c8e10831b135c0d88233193e1c6c366862711e2063449e44d790f2221c44284d1880208cc64f85451925080648e88dd121223bc200802d0a0a181439b85d71275063620085450c11001e0038201031a215c41a885509662a3453d864318960c0c50e863d0ada1dc43188cc308be218c43082c3827a1a04591418d800e080431e80ef0586063441c871110e235a41eac6430b1629242b688a30c62330c119844b08e222746218895027a1a0438d840106af1b341ea42c38592))) (q (ReplayFast.packedGroup 6 0x18a45a7409d8336151c1c3809f013a14c46ed876f0d221b84017c02f04720712118c6311c36156c1188ce310b108c62908641084908a618c86aa837f05e40df42238336151c63e85310ede1c243708267037e027c190421782621392101c30104c908062f38db083cf21d40f38bec83eb00b409d80bc83cf079c43a41f1810e372a06dc4c101b610ec4c986a883df15344a68b270385079e4648e1703c7159416789be83bb02cc6be41d78a9a1e12036c06d00a2106421f41cf81361d0c34e87671c8e10ea0dec74308aa026c34e8653087505de0bc817683771de405ac13d0169069e15f82170cc9067620c861a832f12fc21d419383a2074c125818e831b2ae466085c08317014455f406180c206720c2c13705be0d6a0bbc0310de905be144864282a7216c60f8be8829f117c1c8412d878e0f3c2e3411b88be1092087c22f032d042e4bd8aa482130c0c56541078c4a1dea079c10b04c903660c081c68173041c084409387e21dcc2f1404787a20f84215403b82de00ec1634033808e001c0198837142e16fc70d8ce3147d011e06c8033000e0d245428047012602e41538d191a2a32e44f68633139e2f4c078853d01e60b546d38cab1482021c087848d0c5224bc4748387076a2b842e687670ead043e32186291a320a9c2fb892f11d232c41da809117ae014402b833f1c5103ce17882868173001c06c8033008e024c5428349015a067409a8c4b05aa02e4087811b0c86338c25783d10a0e03ca08dc04701b200cc0038a85012602b40ce8349026a0b5405c810f189616fc079cda701e611441688d68821f22740a9811a81e72f4c41388170d02026c07940b988da258418d85bf1681024e542809318961ee443b881506e204bc05c82a71a32345465c89ed0c66273c4418885110221e4078853d10fe0e1c34083b5080217346e08cdd0a56165c2c6822904761db425d8a3881732a1440a8349015a0674438887f06062c0c4ba871515be1a0444084a712c216fc240409385e2393c6678d9d0c8d011e019800701b2011c0498d191a4a295a049ca85015a067404988a3105a246c0d3812f010e114408740938b7215cc125864319c618542578e20810b0bc47278647093e30ba023c0d90bba001c06c803303da02b4438819d0aae113c44383550b72092c529864319c618541ee85e517b100ce5ab80d9015a00cc02382a7010a17640494085808e018406c404780660d24042804718960b5c05c81771be60c0c313894312560b0c48f40b980660364236812c808f02140198047029e05dc6f980b90a0a2c5a0bbc0d9029e11b40038177162e00ca0bbc24b0ae6062c2da85050a1218741d7806f00a206d420440b981b211c423681531aee02e20a9c46d104e079c0c6414f80660364096c6d5162d046e4138087025902e60788bd306920b9c08d80870112020440e87b1104220944168e87103e20ac04d828d0a8a349c05c8aa8825b2f4c44e89150c62043c2ba80f08237189c48f88f1127a026c65840b984761c9a023c0070066011c049c6270f2102160ee80d8806703640568033054e01842ec89f880c30a9c4e7403381b200cc62581dd11162a4c08d403380c201f406c800710e2222c0ee887f134620540428033060212b40498880806721fc43880d9069204b4440803301272c2c0dd4033892e21fc228867d025e0364185803308e221e405c88870cce291c25c888509ce0e1c049875680670c3418584510cfa0b8c097809b10f603641e18887017221e4019859518d6220a019c4970eb23734203879b0066354205cc2e3092e114433e812f10ee1ee46e38ae10b3616542c7876311061c7c282835b03e222142fc85fd097631ca030c88b00c20c0406c80ad10e2067443f80b9095a220205cc09b027a02e2030c0d900c2312c63381dd023712b4438888110fe0c0c09e867d1645018606c800703da0d2443887b910f621dc08d887f1346205409782e3025a220433e84511b96125c35b86b90d761d0c36489830e321d6c4aa80fd0c7e06ec1ad895300c20c2c3aa823c825b21c40568cc308da0c6c0de853d10f201d4442411b8692117c1e180ad0f760d3408d8d5908560f844d189c7096e133c3358487191a0b1c29c81e30be1046e05689a3011d03ce18189c2817311445af80b881b3001c19b88890c5224cc02cc5bf0589012e1bb802706210026392837a800f0024025800700b203640798851106e285c41a881105be0d241ab8e1b094e127c60685ab0c8a259417e86650cce161c26a811b0f6503ce09680d980b200240258007054e34546928d19197227b431980f10a7a036421780f310262184433886510c6217442a8681070e100404383b50b9a3704675852b0a2a095c3b740f397a608cc0798e0d0d02327c286871b03261b3405a88e881e720a441380f3103d036615380ad0bb2349450040598012012c00380ad139e117c1538631102220d421788370a7a04bc02c88510202211c06c884d04661a0464f81930e3621243668ad7016a20fa06cc9cf054e117c691826b137e0e4c45f8447095e127c1368b7318190166004804b139e0a9c09640098096001c42780d9066e2474417812f10d60b7c46e89090fc20d24444808700b224a4228814f128208cc3408c9f15e2064c00487190e361c740bb89330d761b343af80b9017e254c24a80950e72) (q (ReplayFast.packedGroup 6 0xc04181830b0cca173404e82228783000c16e89bf077f0c843bd42dd85c61f8a0c9c1930fbd0636292818c8403149416e404f8a4a013a036c52500d901ae100806a834f14940d3426584ca01aa1dcc52517ad0ed629283f68767149436943af95ee01aa1cfcd2f00d50e56558806a87272e6403541af835e01aa1becb6700d50dee59a806a86ef14942a14371955e01aa1b6c525186d0d9e69d806a86cb33440354359948e01aa1abccdf00d50d566ae806a869b2dfc035434b93ba01aa0d5c1ab00d50d1e2f7806a865f17ac03543298a4a15da192c53700d50c6e2ae806a8627158c03541b38a4a06ca17fc5250be106d629281b4858f14ec035427f8bce01aa124c5250a2107fe285806a83d314941ca41d38a4a0e4a02ac55f00d5014e4d8806a802b005417187e308da0ca4026c3e307ce109200ac32907be0f8c1e483c705c61f8c125805500a6008400d80030f2e005402687c7076e0ee422584670aea15c42b0856b0fa213543da87df00d617c43ec809b033633c4197404d802a000c3cb832907c60f9c1e483c705c61f8c02a805302361f4426a804d0fbe07a40e985c303fe1ed41568cdf06aa0d1a0ffc7b70fbe07a404687d90496026c22c828b006208bc5aa86d70dbe1eec4ba86bf058d07a6056824b04be000c4f38657031e08dc01882ef05fd074e3f3801505c61f8c19483e707c6046c3e8808d0695057e17187e3049637243da82ad0699023617187e3049614140358dc90f6a15b400f404d84960b8c3f1804d00aa014c19483e707c6046c3e88015015a000c3cb83c9078e097c01081930b6e16ec3da87e7064a07a414587db1a861fa4006866d046a31743e1830119321f0200ac7af02be1ed4001879706520f7c1f183e70b160b8c3f1824b003611d408d842703fe02343e3877d0f760bbc140831b13ce005413f87df080208dc3408c9304c5057e17187e3056211d418982e30fc6014c026801b003a11d4539815e83a30b8c1f487e2831f000c171800d0ed61f8c125825f0a9200ca00fc01f00360b8c3f182ad03a609240e880031a2e063a1aac5f10cc50d3617187e31a2e0d2e31287d8868f1f7c17187e300aa008400f87e90be6364468587da868b0b8c3f1846d066f0ab431a432f8cc61daa17fc4550496026c171800d00061dac3408401027a02f429686bd0d760c04366875b05fd0ca63dd83270c4e1f9a193c4af0c85095e17187e30496008400e825713ba01ac6e4832886370b8c3f1847506270b8c54e87e283270b8c00183130326279c00687e885df15342aa827684ff0b8c3f1827f1a461f1a13fc00300420b8c3f1824b04be064c6a1806b0f6a0bbc1e3827f0fb226fc18d824b0006279c14282e30fc6014c23487d109aa0e1c5c88cc918f909fe00189e7078e092c14282e30fc6014c010801d064a11d422387d109aa09fa192c2e30fc6092c12f802100061e3c69b8dc90fa10c6e3c78dc91bd21f4213fcb911c69064e17187e30496007c00d8003036e15cc3dd831313ce09fc01987af056226d40c9431385c61f8c2b9801f00360ab44f142ef85c61f8c17789bf04ad0c46156863a85df0b8c23687e285cf0b8c1ed87e285bf00c45bc42c784961f143e58031058d09de3ed85050fb1092e18882e7056a1efc02a8053003e0074125864f0635092e171831300061dac4f382e7056a1efc3f187bb10360b7c13e82a9054e09dc3cb824b00061e3c3da81e3014e1f7c3e382370ab202d46488c4284ef000c3b5846d12c2330c13b86290fb2277470985ab031a1d2216fc7e305be32e43ea42df80061eec4f382df0fc61efc3da8d1904950b7e19287df09b21efc00e801f04e20c043f183130c6614f417382b50006206c3dd82df052235c411b871b0d9a18a43ec856b0f8e100405a8a950c121ebc2e6858b05de198c51e8dbe864b1f8c3dd89b504950b7e18982e30fc60c943ea84a70f76190c31484d70fb109de253864308da09dc16f85a70e910c9600182e30fc60c4c18889e70d021f7c0f18256864318a43dd431b868a09ea189c30d0fcd0c463dd87bf003e00743118bf70fc50c3631387ba85cf1efc02a8053009a1f0400e801f1c6e1fa4001827b064a279c00682e38c461eea16fc49b15721324206418d879e0632120c2411a350b7610e85f485af0bdc6e742d5970a2b3a144c6811c8a2b82131c237051108fe151823e843308dc6214113846e310c5688d8281ff0bb4323406b910a18a462b404f84aa15cc15686391bce0d940278113129e0c9c02e8219043a03fc30d83b304c5013e028804f00d6365c07f42d1929e358a167c56517dd0b1e0958deb0176099c044808112d50b1625985b105f21922161c2af0f290afe22c803106950ade5b983d0851b0db41b3832f00810a2609b82db06b50a1e1bf84b31b0109ae059803284d304c41a540cd8882131c26781868183033406042658abe179c55742639be213cc30d836b068e107212bc7bb049718a43ec42458f861eec16e87e681d711ac253842901d6129c4b0846b084a0df41df4013884a0df400940eb894e11ac4a883cf078e09144b086470b8e0bc45428b1b099231d4589808f029203aa122c96104ee169c1e8846b094e105427d8a4909922c6a11eca49163508ee2d181f707b2145a11cc0ad006624844a4806110a5027e23888bb03ce117c4608d91118e) (ReplayFast.packedGroup 6 0x24240df814f0ead07de0e98d36837f06fc486414f92f61d0c1f783ed029e10d429e8cb511e906fe6098623121218a447e81bf104204dc09888bd15f61ff20dfc3ef07d6138c2468c130c4624241f883ed14fe22f409e8a490c861ff469689050b160a1c2e58dc0830f25ec0a7c3ed07e214aa099c365029e18c204fc623013e04cc0068902827f0ff424984ec8267188c04f800d030e001c4078aff026623cc3148937027e3a3400681bf106608b44a281f710de16fc6718643095e286a116ca49095e127c50d41f7810e04f400689490d02327c587871910a608e435d8d1903e222a20dfca85096621bc5248643128a162c34084d0827f0b2416d88ff137a20ca099c00d129211c456b8b18813f188c465809f118a029c62c88bb03ce233c0038d910266230204fc13f0c46232c00388cf013e06e61188e16834f0dec1b3418f870a33da061c1430352030c512413992b6063a09ac339034d04a636e825c823b0cc455e88ae800f389c0038880822306dc1354007800e08b2078c05d071e007206cc6650cc61854726812100ea083c0468342815302a408e811106d1021604e836a80c708bc0df405988fa0eba003c62b1256001c00688c300b2289c530886319562bec40183c5108e029c03188e7006205e453f8a49104e249c043822f0ab22fac00d4063852e200c4bf8281113901662838caa807f0ab41ab40079256001c31480591245001e496892b037204d40318c4b100618ac43180851186001c09484b901b205e411582d30fa6235447c88e70c52248c0f18e1b124e2eb412386d70db2209c3a186e90de612cc12e864300fa0224040858b0b5635640fb8e1907a2245407881d903b6077c23f84370e7200fc39b4129925a24ac0dc88030cc6199c10e8129010e209c25986430c52248c0f183b918b104a6495892d0cce0c04331821d10c606e409a862b1006018c62580851186001c0bc822b05a61f4c47c829504ba1be437b86990dd61c641a8813917a604a425986430b1638640ec86950f561a0c2fb8bad07720d944734085810a04d640182970166211a042ccab100629fc413808703c6249c1e28847014e05e4117801b197a239a031c92d151a021419582ed00c50216496813510c62a3441381b9100618ac46181dd010a001c123c293010e05e400d86f90d32328c47380d988e2092a042c92d0372200c315829300662a344138087124e021412381e310c6239c491822b003600c42aa86f90d3203620dcc92d15f611d44ae897f118635ec423889d04a2218c0dc81790c6214f412d83010cca173431489230636066c6e9827792ce1b5a12dc17904b6095e0cd8acb13aa374a128c4750372094423a863112ba095c12dc34b1955095e2fb805906510946440847504972b5c65542479a46249a122cad50eba2b3a11fc45f0446276c12d4223836e18ac13e82ad05622324404800d006625120e7c33708ea20240e7856d04b5075e0168b10839f0ab404881cf1236026c5f788a2839f117c14f8d5a81db073c0768942839f22dc4648581039e03fa0e8c94115f620220e7c4af093e30b2001c0030519064e001823e809f000c027418f80060b420b3c00302cd057e001838c828f000c1ca41438006051a083c0031a790106001804081a7000c0a1409d80060cb2038c00300e10236001898a80eb000c19e405d8006253a017c00304a1009e00182468043000c487401f800625ca00ec00300b9006e1728e32802b021c657400580060012008c5e9066619a2001c01105ba000c00f809d0f2e064c00a85750ea6006c125825f004200746c880d2803b005416e8003002206dc00f878f031e279c04e87970aea1d4c22c81930802006c29e824b0ed602cc00e87830136349c1c3815f00ea32dc0d0819f039e1e44180832b0d6e1cac53f8c4b1a121df401381311b96036c03f872e803f0b7423a801114ca0b7200ac01105ba331400881b70006005200dc011036e000c16e8313003e00564f381d1031e1e3a008c00305ba27e4008875308e22b5c314877a8023000c16e801114020c343c881e304450046001801d0f060b7404e8797002a1e4433c801113ce2bec3c7808d020d0056001801b13ce0e5c00e87830ec20b7400a824b15f629fc3c7808d1b920e0c0ff8749011e2b0200dc003013a1e5c200802f0ec20bbc171824b050a003411b801b0d021dac66d85cd152a0f343bf8b910ebe29e200ec2dd0042007422f8446805f000c04e87970042007422582568023000c04e879708021d8417782dd0496008400e8285046e091400d835b0e321c6c36d86cd152a18242bd859504ee066c0eb8227005e1e3c008847504af113422387828023006c122835b0e3a1d7c001809d0f2e0b7401087c500220a242498cfd0972323425d87828037000c04e879705ba006c00e8123026e04f43be878f08ea2a22122c3490c7a091204ec2dd08da0b74001809d036e095c4f3818f12ba1e3a12bc3450139034e69b8782813b000c16e801d0036027451b878f0ec2034c12b87528447088c3bd40d380060efc16e801d0036027451b802101a5088e31489f8813b000c16e82e313ce00343b0809d0ea62b5c3bd862501d61e4204ec00313ce0f04500832104ee27e4125819b00060b8c006876b05ce1e0c1c382ef050a351c637824b070e0b8c00680030ed60a143e287cb0022)))) (q (q (ReplayFast.packedGroup 6 0x1fc46d180a708be1e1c43c41cd8b16166432281c985ee035a0dcc09f0c69054e462893514fe20a20a8c20b040d052e2f2814b18a105160a28150828305044de82f912bd05060a98a6b02a6050453f88bb08e206e20a9ca7f10e9050606b8053937a014c17c88750282027c0dc414185f20502029c2f910ea072451787f710ea079c31488c502a608c422f805311820e1c1e48d17107907265178475037106be3318665066a0c2a0d4c49716010696135807482971994090830a802300440a582ee81af007c06b4169939e117c1518cf682670e4c02a8133034d055e6e48c5882ab2df468f8632828f1a04131411d855e26d206bc8650c522152061c49f0849029602783ae814710c46c881ae813b052c1b54085879e0bfa020c61b0c3a15fc100403784960b4c17740358202244a002c66103f9000e0028169006a000c0d280a50f0500d601a82a50186027406b8037030d00d600180c3054a00d40e48084806f00dc00180410239027600181a90145010600181a501860a94501836b013a00d40ea85691401000e0618003054a055c020835f04f104764bf81a50239028e051826f157a007208eca2913fd00de57d80c3054a04740ab836b034a02747338036823b030c001825306be22ba061c243018500de0a3811d129236444778037054a05541298abd039a09bc23980d6853f12141854157854a07340618035010901b614f806c8293055c0a4801c86f307b417e436f8cc6199c0468075043a0eea135c15704d6001a081c26b05b9039608180e5004d090e121814284c306441308ce1058d016e176880900b638b2166c94b072e144c050424d8536116401882370802153c3c087790efe1c7c34d86e10e5a1d7c4d2835b1b0602f40c18acf09d602e462780f5086601e2050c09f0499022e33c8b3c80f301e405086b50d66022a11ec4b3047909360a788be8477053c32141df96a60932075c24701d611020edc25b0cc507662f28c5104a20ef20a8c151003905b60df86428127077c04940e182da06ca012c29b0aa205f416682330b321a0409e8c43019e1c5438b871b055600ac01286c50dd21d9436681f30476145c34781db03be07641b783790b9a1c8c332838f07060c0407082ba8783037406f83c0877b00bc30c414b8296056c00e425d83fe171a036c247088100e612e83bd00da00e21f0c0eb0c610f6e5b8830c83270bd40c943d998461b5a1ebc2470ccd0f5602780eb0721004e0098004879305e414b822f07910cf6043833c87932eb43998ace869f1a0459e42a784960f420b7c09f0c61054e13e887503ce05bc2df82310896027c23a845f08e21fdc46088bb0802054c41e82a71122026c62c85451b22233c1a7870709062c0a1a7c3871711054e0a980310dbe1bbc6848c58802b00541a743c1802a1ce2014c01500510efe00a89a8873b005439b4395802a1aba18ac01506290e3e00a8686871b005439f4383802a1a921bdc0150d210c8e00a832286cf0c640cd828b17250d166fe826711621fd219ec297045e05e465e801a866f08b416e4287850e0172039c2e700e60b8a196c24718a10cae0df82de8643040431a4015828e005443d42df85a60f42093c14f0c8d036e09380da857f0a5c15f4153852e054a155c54f0739095e14282568523153416f42638522098a10cc29b0431030e15580c283af11640eb42e1852e1b020f8c28303e107d622c81f482330b8408c42a185462df2088c0ad0221000e150800286270a0c581415d89b20572186c4d908390c2e26c84d4800f140400342ef89fe001a173c4fd000d0b8e27d800685bb140c003415782ae001a0adc15b000d05160a2800682930524003414b8296001a169c49d000d0b4624d8006853f116c003429589ea001a146c411000d0a1e20d800684d7105c003425d882a001a12dc4f1000d094626680068497132400342478996001a11cc40f000d08b62528006837f12ac00341bd8952001a0a6c14d000d05460a88006831b13bc003418788de001a0a7c4a7000d040623d800681d71194003409f88da001a027c477000d005611c80150c46242402787fd052e0a0c4208d19112d013e00a86231212013c420828112fe225a027c6231212005413e856d0f29005631386231212243400a844b009e074c470809f0ffa116422a800711ea2c1c080891119ee003415188bc813f027c4868623121225f43118909055e22f40068246813f013c47081d3002a112c311890907e20fb4003844d11ea273c4bf84470562225c31880911082066c29e853118f6099a027c0150896188c0758908802b24340a78015009e188c484809f11c211c4075cad70471027e07580070c4624240c387fd15f622f4340890503c608e2027c62312122444420895d0ffa00cc45e83c504710056486814f01d6001c311890907da193c339809f120a063423a847108be1ff447088f5030e2104692804f112e0be404d81bd10421adc00a418787da0fac018854d074a061c395418d8c46242431489bf11f903ae311890907de0fc423684a701d6003445e80ff1bba22b444b83190cbe1e9c3848713037d03ae236891101d606345a0414f8c462424486814f000e08b4123c911031a08e631488fc831b129c3718e1b103206341e8422d894e242423683ef001a22f407f8ddd115a225c4cc819b037f0cdc420414f8c46) (q (ReplayFast.packedGroup 6 0xe9c07a800f00f101d6011862b10ea04440048883011e008c02fc8830c4a0122004c009137e368400489bf004a02843f8400988e221e400489b5110611d43f8809f1b4601d2004c009002b11d43f8400981fa21d422f887f0c5e09f4225862b015a024c01982b30142027c23881330cfa04f443c854d070e00c408780150b9a017c00480bd0ece1ada02fc031027a19f402f400990ea19f409e862b0066024c099854d070e00c408780150b9a21dc08187b90012023425c81190c3a0fec67483a4823300bc1a08666811b00c41c3854d027a2f7c23c869b0dc20fec6c1861d0016087c0e340158c2639341fd808d0e1e11e2004c031070e153409e867d02320654295876f0eda1b84377875f038600541d1813f02ea002208cc39d012a0664626410f90ee040c2da8da2813302f46c686b6812b0254346801480bf017c201808d136e11e200ac09906f6089400a410380620e1c2a6813d0cfa18f406b8a6d023208ac38c8b1f15d61b6c396817b03ae005207ec45f054621c415787f1130e20dc43f8471071204ca07dc2a310e2008c1cb87f103a63724075887e81bf092c1688073011a199a050c88b0142144c06f809f1a4608ec5a385a71d01037e03a80cf90f211c401140a183c6220a03ac09300ea20da049c62b130e044443a4075815a222c1cb8513036e04cc0e9807510ea024c05080c5895e2caa049c1b702660e5c5a38ce308be21fc6e488711a3a2fba03ac1b702660e5c0e980310aaa116405685f71116193c28987b9027a05ac03a80a1168e127c671845f0c8e162c2dc887f0592035c6e483870456137c0be86d70db21b7c36d8add03de25ec37486ef0e3202640cc852b03e6075c1a88093064502865ec85e50296199422f89cf17e60192047c8370aaa05ac09e88871c2a1a0412680b480eb333c25782c90c8616dc2e1888701ae1a0406740498a26222c1cb80a08087087c117836905d2035a012c913004a010c0248b33111a18c4332860b0bca031432140438c56010c0118883110e153c0128871015a0e5c3188635055e297443a83291c2a2ccc446837d015a18d452e8837055e21d413e80230cca17341a3866700ea2a543c0871f011e03165ba84af17b1023e340864701be0b24181835b189604dc545881480eb0524128824b003a2f6414681bf05b90096056888300460e5c1808da31116012444686310c6a14f413e82af14ba21d441b8025110e0ca470a808f03da03140a786430c8e01d44b182fd029a0f2c16e407583da0cec03a814905ba0a3412e40c583da1a0406f82ab06a612cc217408f910e21d431a827d0602008c1cb808f0802037c24680c5199e07fc5a38bd881bf1a0432186470b160b241fa834e818b1a041648ac906a6205438e81370ebe13a461083cc811f035c0118397011e258c0ff80c5037e0c3a062c41f17b2092c16982e2811f29f40ff8ccf0c8e0b4c5ec4025815a18d452e8837055e21d413e830110e2008c1cb834d011e05f406b8ba914e216e41648ac910e6258c3218815021200943828975026e1b2c38a835112b2087c2e683db0c31023e01183010c6a09f41578875015a297441b834d1c6a21fc1cb81d3011e2b14563822b01ae2ea453885b9159221cc3218815021212340128c6d0e0e04dc1cd83990ebe0f4c272408f872e074c36b8975145a38ba024c62b0087003454e8874804b009430781da804b00940218251090a19840178b7117b1010e1cb81d30602001c06284431c6a21fa012c5a903b1008e4d6887915ae2ccc0ac88750c5600344468049084601242bc815910ea18ac006802312261fc443c8ad7110618d413e8631111a082c41b8a87110e151c43b87b9011e0c0419f808d06720d04136805f10e6010c32186470b5e035c4b28025028a040a021c4b90c56056443a800d10f222341058a871c2a221c41b88770f7212340a784b30d0204f414f8025102a36641a984470e2e1c6438e83a90d921b6c3af842b030613a403e83ff01f603f406f80430d460e32047c0490c56056443a800d194a2232024c62b02b221d40068023122621e44468a87011e0bfc02b8b81043a199c0878e2b00922f62087c4cf015609ea047c62b02b221d4006802312261fc443c8ad7110622345438887041620dc43b87b91b62198c439810f17b2092c2428ce5004a191c564808e821f2944024c4af0849008e43c815910ea18ac006888d041620dc54388870a8e385443886a10462222c56b8883021e21cc57483030212008c12b8c6d0e0a25d40b8817d070a1b2c38a80d712b21734332866312c6048400e820f042a069461286450c8607ec16482fb00920d4c1db868104b5069612584850d0214ca087c8790c56056443a800d111a2a1c443823111162b5c441820b0c6a0acc438883703361a842a38e1504a6081c2e6820112b21a043b781a504961b8408780d714fa393c66782c0840f1994331830118e2035c53e8e4f0842333c2d7820684a7162c2cc82439c9e035a118c62518a9082e31585750222297431b4207890a2f620d2c1a50ccd08064e6895882b321e4543887902b22b5c44141598c6a0ab441b8887135a151c641887103360abc3f8827d0c4a222c0ac888d0402035c1ec810e84030bdc16b8ccf0c8e0db45ec4159833605643b787090dc22a5c0878c4b01ae29f407f82d703fb333c6cd41d5906e) (ReplayFast.packedGroup 6 0x3443a80cf002a1fc40058887005a15cc41b8dc910e2009444187470d9625341c385410a5617341518bf50062116435883a507f60e8c1b989930f421d2c34d8619007a02dc03e86251116169c2db8ac117b100f609184e11c460daa016c009111a18ac0068875005a0b0c3f8402d8016221c3158009111a003443a8bef10e2033c01683e110fe372441b809f062100b6056800b110e18ac004888d001a21d45f780cf072e00b4032887e805b002c443862b00122234006887517de21c40128883019e15041cb84bf1b92026c639883715da173415682550322186c6f8889906190096004888d0016221c315800d10ea261c004888d0c56003443a800b110e009408e87f0804b009403a862b0012223400688750016221c167883710e2055c06740258016031a011c09f137d002e0118c59019e002c02f40238016033c02f80150fe2033c1cb81d30c560024446800d10ea002c04f8c8310e22c7441b8dc902d221fa00ac009111a18ac0068afb10e9002e3158009111a003443a800b002a008c4384015802a21fc004888d035a19cc04d8c5d004a312a011c009111a18ac006801510fe033c05688750546028c4fc401580122234011801510e6117c21881ad019e1164339862b001a21d44e78c83055a21c441b8031062e00b4114831d03ea04ac39582d48047117c004888d035a033c22c867308020e5c315800d10ea21dc3dc8091088a111c25c838503a6320c318803f069621c429e88371106025c0188acf08f21cac3968131027608a43ad88151896359454683bf1115005622f8009111a06b406784590c56003443a89cf19060ab44388837006200b405e80bb024604c403e881514ce222c011872b12ea00546d0402d88be02b435e86b1031e2b3a012c009111a033c22c839710fe36a425f8c5911062f3c067862b001222340068875007e20dc0188459017a04c440a8a8d022d008e004888d0ce6033c22c80ad04be18ac006887510ee1ee40118acf106e0ab4012839f08be21fc11a84bf032e0c7c0428743132604ec3ab87a101c6318c249848f0ba100962fb80cf072e002444681f71ce5008e2fb80ad04be033c1cb8009111a0e140f28d371ce50056318853d0c560024446800d10ea0c6c4df8e2f0336221c180810b00861b5c0e2400f99663252004c0090fe2003c0048014801f2864012400b95f61fc2004c0ad0016003c016887f0012320c69b4009801e008c005803d0c6a0ab441b86310012221c1cb81d306960c9422c8385159e1cb43ad83970802198c25c8b3314fe22fc40a848d042d00f6005802d10fe091c333805d001e056c003807307ba0cc433180ad0c6218d4156883701f60c9419781df17b100b600780230016320c31a8871055a20dc6e4834b1b42003c0058023190621c431a82ad106e37241a5888308620e5c4458049168e06bc1978e3d17b1003e04f800f08e221e2010c11f1475003e00580ad0012221c007802111060f1441b822f01ae2854445802d102a064c43881d5004230d2016c009110e0084441800b001e0f1441b822f01ae285444586790262125c122807918b10086007821f001600244438401072e112c05685130a9e00b401f8837045e035c01085cd068e0cbc01e8815008a222c17b81fd0c8d011633c859503522f2c2ff403d94fe0bd4069836916c2017419a803d02ce011403b85c4804300b422f8009110e003c005803f106e08bc06b8031043e0e5c225887f07220dc43178a3510e2325404d866506020ccc010881502622ca2016c009110e153c289800f043e002c1cb844b08be21fc1c3802d0e0e1db429585cd0bf6022c41b83290ce22fbc438408b90fe002c0568009110e0ab40598a3510e2026c045812304060daa045c09b010a12e41018668810b1a5c67e4061822a0daa016c87f070e002c00488870dde2b3c41b82ad1a6a21c40b1869f0542323c51a80850615003e0058009110e1004225800f106e0f1401f88830a7e022c00583c5110600fc00488870a7e100405688770f721ddc3bc874312f61cb4030887f1a120e1c4a6802d0742173c295820906ea12ec0c4400f8012221c200844b0062003c3bc808d0e5a342403a400f801e220c00488870ab2002c200808b8116222c22f808e81171654045408f839a180c2e681af078e0f3c24f8ce314c2171a046c00f11060024443855900161e04370845f011a222c047849f095e06bc1978bd8811f00c40db86430c8e0bdc06b812d02fa2d540e0827d192a0644198869f04e2047c185408d9b42003e62c8009110e003c3bc872d159e01e61c3807588be21fa007c00b0012221c22f887f001e222c33c807519ad003e22f887f0012221c2ac84010016003c30180758b9a28d40ab8870801f386c2c58ce30715002e00488870c5621d4088816b106e3854005844b08be027c238887f10f215640188401011e220c62c8d090e5a06ea005c023072e002443a862b0222385441b80ad110e18c431a82b304be01d418d81d3001e03ac43f888704be003c0b588770f72037c03c808d111619ec005812f102a06f46a6408d97ba08ea005c38708aa00c42ac809915d60d6c38c86bb0db61cb405f81611a12002c202809480f30b2409381351525003e018855902d61164200813d0d0202d43c087790efe1c7c34d86e10e5a1d7c10c89a51b0602e405e8ca31a12))) (q (ReplayFast.packedGroup 6 0xd0a026c04d0066282a026c629004302a44744007804217dc00281e7001206e413e804d036e001c159807f03a601c418083391896027c4df816f0a7a043440288e900da00c448b838708aa024c0558b16815f06f40a282dc815701ec11d4093859605e411581c70dae1b6436d87430de61c6406a8351015e10e203fc04d036e06e402a834d07aa069a038c005000e06e402686670cca17a412883d7036e0acc05580e104f500ee01d8248800f001c5b981010cca199c2f4824b02920f4411c8336800f013400485f7000a079c0dc82a9020226fc1a680930602074c03880070c520cb42a68917113e0e1c0cd8d450e2501c618080cd01e1001e003823907a1001e0498101069a26fc0dc82a9009a00242fb800503ce001c091814900e2087419d861918960f44314807f13b2227a003c301000e091c078c629122e31bc44f4093820226fc4b48008809b06e413e85f7000a079c315803301260ac40808631009a2dcc332866701e217a41258149066e303204ec0c905b9013604e80f1009a198c00385e9029101361258661181a08b402682dd00e21862078c60f0472198c1258c0c813b143c3b040938fda017604f83c2804f15942b988488043013c54340059a46009c002825912b603c42f2809d07a200841b18009199e0472010c027021e001604e80051a462622002cd23004e09fc2e6809d00ba26d401080fd11ca03ec44a819b12b21dbc00287090ff60a2c5bd4005804e0274002809281f70cc404980fa81fb027408580fd11290176013827f03a60abc0b4802704fe02741518895033600242e688e500ba1c1436589590042078c08e405d84fa0abc5bd87fa804f199402e8335004e04542b8819c822b00243328335004e027408b835d022a26ec08ec62711e104563328335004e04540044117936a045631480208153245c0d18804813b00241cb8629022a0a8c157809d0042159408b8c59015216cc30e841307ba190c09c8118815304742f283d1072e0454151809d0c52008462c8117055e047c054866716ea133c321811881530a8c62c81d3055e0d744dd8119015233e208fc117072e0454151809d0c52008462c81d3055e16c40b48118823b0e5c08a82a3013a18a40108c59022e159415786150b62169433183d1099e046631380ec822f18a404e8021022a0ab40f18a9e813b045415682af054618a41cb8361004e045c00f809d1091045e132827f1ca60e4208ac629136a008412c805d0cca043e308863282172b64085410d8c520022085c25f1bd100864c38849021a2bec6d1893506b20084085809d913e043c402402192b60a8c6418bef00420272086c10d130e2122086cafb0662043444f410f9b9237a448b409392b6024a086c1b704be20146f4891702663724085cd2311d1024e157809282070f3c0a540fd8546263431a40fb854628ec6d58154808301041b540f5816a0f42076c8a701da2032079c81f076a1faa076c91f1b9223c2075c28b01362e3206bca1501ad03960f6812c81c707b40a040db877a035a069ccfb01ad033e16b80d6818f090406b40bf9412035a05ec8ab01ad02ee50980d681730eac06b40b79762035a017c02f01ad02d62d780d6816707b42e340a385f6035a050c1fb01ad02662e180d680ff16ec06b407b8b72035a025c5bf01ad012617880d6805700ac619403f92f60814110819902a20832001c003119218ac02481111012088c4be40038006312c443834901da38b40d84003847e088c01f88a3000607e201fc23f1236073c11188db0fba026441680a1128a0f140dc89ed0c6618d44ae803f016624c4476853d089620241c38d27026232dc0d0819f0096028c34680dd00fe01ec3a5895681470c5406d837a81430264416862b0632074411f891b0446221c18986ff03e206e204cc8870c4e29fc4a14097821a03ca033c4070c0e019c274409594e2035a049c14306d5023e25c8a4280431a7c51a898d00420a7c13a408d8fe227c4505408b80a2015c0ae407385ce01cc1b74085829e027c11d863113f6386c40c852101860f4203cc32b0c8501de1e881bf165501d62da80d680df189c005405f82be035a024c945001a079a022c937001a2312021c629001500f658b800a805b0c3444c805100de05940da401588b20a6c09e8014804b00cc3f64015846e0a22005c0cf0c560024446800d10ea002c4438015007e20dc1c982af0fe200c402a8bef10e209f41a6844b013e117c0ff887f097e026c01281ed179e02ec05e807d024604c440a81411cb2222c336823518ba0c0462582eb01ca0da2012c00b110e18ac004888d001a21d400a805517de21c41c982af0fe20d3422f887f0136027c25f80cf007e20dc018827d0896035c01280bd0d6e25d43a189a715462c0c6258a7104ce222c13085cd09f1009606b800b110e00541a6845f10fe027c3158009111a003443a8393055e1fc402a8bef10e209f40918131102a093c1808234802b002c44380cf072e18ac004888d001a21d40168573106e00543f88025013e320c43880650f0d0096067800b110e0054004888d072e18ac0068875004a21fc01e82a300c900f66c78025802a1fc406784590012223425f8189002a033c00588870c560024446800d10ea1fc40168573106e372443882a3004a220c3a386cb129a064401e821b004d00f6004888d0c56) (q (ReplayFast.packedGroup 6 0x2d41214045895e034a021c0b9017a03d2020c2cb18960b6c00382d900bd00fe3148933132208ea015c7430a8e00fc6e981c700560654058868d086e13041bd403d810e014c003401b810e006a01bc187006d00ee703800511de15544994039867e17b201bc2d1085100be01b82d3000a292453b803705a629245144011800a00dc1698a4900220074514802e806f00e403b400b8c52002a008c039007616dc153803d006e00441438666807b00ec2db803905bd00ee01c8078806f00ec0b68036807716dc01bc03700720f4412582d300e500de01c803704960c2401b818d0c8500de01b82950cc6183432140378cce00e4038803b00a200e42db807b07a200dc0a2803d024e0af4589403d86f2049a01dc03906560dbc17740398b4e08ea005c00b111100be00688ca805b33bc0034029833609dc031402782f2100424684b3000e061409b80090e2a1c6438e8aeb010625d436d875f00c613a404b8028804b18c429080c280430b640104023951a001a010c2e501c6001a00ecd730425002609b8b0e800f2ad422440058c5617dc00381e7001a001400586270c52252c0f18044800f01bc005801d01de0d24003862902a5001e01380070012029c00e82c500420a8c03780ed18b1007601080070546002401180a7004e00740798c58803b008c0038009014e008400582a3003a00943f988950c4e006406b88a6804b008c01380070012029c010800b0546007413e8025005e00b4472801901ae0462017cc590045009601380070012029c010800b054609f400285f7101e316440087fb033607841a2805b0231008e0118d23004900b604d81f10dfe2e1a012c009000e0a8c010800b003a00943f988950c4e006445380b7019e37ea012c009000e0a8c6f48021001600740028043100a24dc48b88e9010e189c2288031003203ac0128934804729040054021800e0ab400e8005004600842b2806f10a216c44dd864306c6187430a83dd03160c32013c45f137d009604a8c4a8047029c010c007055a00ba00ec0230042007405f803c8043002c002862b0bee079c006802316310076002862b0bee008c012801d03ce011400682cd1a4623ca00ec05d004e00842b8801d176e07a2010c00b004625a401680070546002401080651135008601c802d004e0174011800700162d34010827d001200140cd82910dae25d401d8aa112420d140a780fe8077001c0e982a3001234da01cc05d004600be50b800a805b0174011800b142e009c011800b12d210c4003800b0546002431480a8804f027c1a640258046368a00ec009000a0072010c009010a01bc406401d809e00e2003c01d0c4a0e4c01085f7000e079c1678da30039008601080270c6500864e78021001226d4054402187ca260400ec635013e010c00e89b5126900762fb800703ce273c021839300120074012802d0c72210c6418565004100b62388043003a00942fb800703ce00244da880502a623a405f800b003305e400c4025936a212200ec5f7000e079c1c98009000a15cc18882551a4a11c453f80c5005a010404583b2803304c417282be800f0014315800d000e25c44294007800a18ac1a4801f008a1894002862b001a00241f288f30692007c022880f0062252c166845900160014315800d047a20cc004880f0536060400382688013007c57d80050c56010c022400785920072002c01908ea0d34318810d004e26fc4bf889f0336348c47481d312fa09f40028acb03c2009448b4005803211d41a68631021a009c4df897f113e066c0048d2311d2074c29e897d000e00141808b9116e6199425c85cd005e245c22683870a621db43788188805f11d406080cd008e3562012c0c113a1007616c80ba8033348c002804d003a37a41c880550012007401d8de90032009200ec03b00120074012c6271019007669285f7000a079c315800903ba00940268c4b0076007431385f7000a079c69281330c5208ac0bc8007027a30c469188f1126a1164018854d137e2bac0e3845f0dae1b7c48f87430dde0e1c1d284dd0311007669285f7000a079c315800903ba0094099804d0076348c003806b137e159403a844b08be189c478891f006200746c186b70d7a25ec3588c64803b001c4df845f0206159403a80c700fa021c41883f9085a0e040738509005e007428f81eb0c3a01a4050406b801200ec58b404d8076013458b8008809b013469289bf08be0ce403586671b6217a428481b3190e38da026c03b009a362c406404d9bd217dc00281e70c56044409980198bee00140f3803b1a4600643158111004a03b431380088077078c0048a0b0bee00140f3804d189601b40f18d2300fe2d1c22f83cf0ca200241648095000e18ac09e8111026605ac5a6803301260ce401d8666812703cc15f896880ff01fc184807080ff013462580070bca052c6d88de880db0bcc229404d809a01b46918d250266074c0f189cf08be111c5a388bf04da12bc15b406d809a34942fb800503ce18ac046816b004a00240f18d23000e040c038896908b217dc00281e700f608ac09981e31a4625a42a681790062071c3708629122e0e1c03683010cca17345ef407199c60c9c1e8406d80f625a4314854d0062245c1c38092809b0ad469185f7000a079c31581e31bd20e440048211009a015613f805506b20d5409982c70356) (ReplayFast.packedGroup 6 0xf80011452002a000c0e91442000c462888300022014499800504fa25f2002c003118a0024499800512621a04003823311060004402897f12ba227c424800d030a2acc01183031169003600188c51266220c000880508ea18c429e800712ba2d34424897f113e002400289310d0208cc02088d70e321c6c36d86cd01960164474802715360d3a004ca2900062314003802f1262220c000880512660024190803510922d3444f8101001a00bc0a7823b001e02cc2bf80290602095c0ff400f87c60f7c04e8426800f28a40038003118a00344418001100a24cc0028931001e04dc340897f08ea257444f8631109214f40a382370e2a1c6c38e89750d9a1d7c01f88b5002601644748401069e335c2c585cd0c86023c00e400f9106000c4628001100a24cc0808321001a053c11d80b501320f4401b801701920b9a003c0070059000e5108011001e24cc00282ad00060d5c02380e50032273c48b8015113e320c23888e91b2200ac021830b00ae0ee200ac88300420bb445a8019002a20140188131010e004449982ad139e245c228804706ae0a0c04d840b19620c6400d88e88043006400a8805002224cc156800f000a011c0728647199e123401983d1004a011200cc01112660ab40dc4015802224cc1a48038802328a442488830096201414b8047169a00841a48933000a24c41178011113e320c23888e9175a00f40944011809a21240238933009620140088019002a00c2008c00510920ddc1b2801080332124402803b002b00144988883052e005400c86f911d21a640248364809b24cc026889f013e320a026c849008e24cc0028931045e012c4028883169a053c09380ff006222d419e88e9014a006c1bb8366809728a457d8932808f072402340498336018a010c88300420b24023c00f019e0264068400f945224cc57d8805126638b445a80710c8612343228031019e0014498823b004a23a423883651906227c007801b0ce60c5c62e88490986245a00dc4711906227c1b280051262220c318863501ee14f41ae88490052173400d40258262220c04380051262033c1e7833d0802116442482ad06ae273c48b8d910c6600946588283113e010c01585cd09720a643ab84e4804b245c048809b113e009401582710616072c030404593da23a2016c6450c8e333c05a802c80870094014400d9452003201fc049008a090c66980f480570094015403b8066191a01cc62b13d225f2003c0a3000d00ce259800680630be4003401d8cc60072015c667003900a6332801c804b0cc400e401b850200a200ac2970035003e007828e80270a1408440118aa600ea001c0050005002615883208003007c3118013001200541a4801104760004072803e802700941a4801500120044311800d003a08ec00080e5052600cc0a78179013e18a401586f90d32328c00988e880570d2405686230526003400e8033036e002400a81b90566027c318801104760004072814f01aa006c03e8007084e29441e8803900620ec40574025802a00241a4801114ad0026311804314660024021800514ad0026021813d0c46003400e801500020a4c0198025159a1c6436d8715045605e40208a4d0102022403e80090966328c0238a8b1ab2312c31487d711ae23a448b836508a200aa023c29d00870054311800d003a00242598293006600041158179008204f40128a4d00fa287a012c015001212cc09e86230526003400e8033000201043408643008629246148941014e0094476844b094205da021c6230d02011a004c6230526003400e8033002a000400380870012006434080430096029c07c89408097188c023ca57000a28ca021c8ef000a23b2018c32903fd00563138b170c46251c0028943001a0a4c00e8033008200541b9837f11e2010c0188559043211642008b9e8087027c28d8630802b010c3118947002a029c4784015891a188c4a3800512860034149801d0066010400a822d05a20412021c623128e00144a18293001a00740198041008601f42128df9013e044c47840438236247c00289430dda109c478844b013e10040188c5904322b8c684401784960072000c0ad0c46000467180170526003400e8033036e000402386290096003400e8349182a24cc3408042808f012c00b8293001a007401981b70002127c02083490c52191c60a89330146001c4cd87190d76010c17088e908e20492021c09f0372037c15940178002127c321804b1415000600083d101320c9a000c0470086001c1a480b50c46312c006801d047604dc00086810c86123400b82930066013c314804c809f00142f28051009e19944778c5105c2116425c81210d76036c3ad83fb09c90146218814a809f1794002891d08ba199462880d90242036c1d68419020e33da00bc80b000a2022000c007011a18a400080050a4d000605a823b0c52000452a804e8003003400e8293006615e40208305183605cc0bf87150e361b144bd86cd05720aec06e804d03fe151c00b805100020f041ff822680a3141c46b404f801a00741498033026e0104180830706fa199c33284b90b9a0144026804f043211444d7405185c21164139404f801a007414980330082013411b82190a8e1cc438a871b0e3a25ec366875f00ce0e52026c5071261011e024804507a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h66 h73 h90 h106 h113 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2028,Z2881⟩,⟨⟨Z443,(R Z4027 u90 90),Z443,Z443⟩,Z1396,(R u37 Z2278 37),Z3284⟩,⟨⟨Z690,Z4122,Z690,Z690⟩,Z1553,(R Z2486 u128 128),Z3574⟩,⟨Z879,(R u106 Z1755 106),(R u113 (R u101 Z2732 101) 113),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1183,Z2061,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,Z1425,(R u106 Z2362 106),Z3372⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1577,Z2579,Z3620⟩,⟨Z935,Z1839,Z2771,Z3883⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3988,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1212,(R (R Z2217 u105 105) u123 123),Z3204⟩,⟨⟨Z575,Z4071,Z575,Z575⟩,(R (R Z1496 u89 89) u125 125),Z2389,Z3439⟩,⟨⟨Z780,Z4162,Z780,Z780⟩,Z1598,Z2650,Z3689⟩,⟨Z993,(R u37 Z1885 37),Z2798,Z3908⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4009,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1358,(R u106 Z2253 106),Z3257⟩,⟨⟨Z612,Z4103,Z612,Z612⟩,Z1515,Z2455,Z3515⟩,⟨(R u1 Z814 1),Z1637,Z2681,Z3763⟩,⟨(R Z1046 u5 5),(R u101 Z1936 101),Z2829,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),Z2033,Z2885⟩,⟨⟨Z454,(R Z4031 u90 90),Z454,Z454⟩,Z1401,(R u101 Z2317 101),Z3319⟩,⟨⟨(R u7 Z722 7),Z4126,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1557,(R u121 (R u113 Z2523 113) 121),Z3579⟩,⟨Z897,Z1787,(R u113 (R u101 Z2745 101) 113),Z3861⟩⟩,⟨⟨⟨Z157,Z3974,Z157,Z157⟩,Z1191,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z540 u73 73),Z4049,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1430,(R u106 Z2368 106),Z3385⟩,⟨⟨Z764,Z4150,Z764,Z764⟩,Z1582,Z2613,Z3651⟩,⟨Z948,Z1847,Z2783,Z3889⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3993,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1219,(R (R Z2222 u105 105) u123 123),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z584,Z4075,Z584,Z584⟩,Z1500,Z2411,Z3452⟩,⟨⟨Z791,Z4166,Z791,Z791⟩,Z1606,Z2655,Z3722⟩,⟨Z1002,(R u101 Z1892 101),Z2803,Z3918⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4013,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1366 u59 59),Z2259,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z635,Z4108,Z635,Z635⟩,Z1528,Z2459,Z3528⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1656 u128 128),Z2686,Z3787⟩,⟨(R Z1072 u69 69),Z1958,Z2841,Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u71 Z1165 71),Z2052,Z2892⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,Z1405,Z2333,Z3325⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1562,(R u113 (R Z2537 u97 97) 113),Z3610⟩,⟨Z917,(R Z1813 u97 97),Z2757,Z3868⟩⟩,⟨⟨⟨Z161,Z3978,Z161,Z161⟩,Z1196,Z2170,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z548,Z4057,Z548,Z548⟩,Z1440,(R u106 Z2373 106),Z3410⟩,⟨⟨Z771,Z4154,Z771,Z771⟩,Z1586,(R Z2619 u59 59),Z3658⟩,⟨Z964,Z1856,Z2790,Z3897⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3997,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1224,Z2230,Z3219⟩,⟨⟨Z594,Z4079,Z594,Z594⟩,Z1504,Z2424,Z3503⟩,⟨Z799,Z1627,Z2660,Z3753⟩,⟨Z1020,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2808,Z3924⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4017 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1388 u89 89),(R u106 Z2263 106),Z3270⟩,⟨⟨Z653,Z4112,Z653,Z653⟩,Z1535,Z2463,Z3540⟩,⟨Z864,(R u37 (R u1 Z1672 1) 37),Z2690,Z3823⟩,⟨Z1097,(R u37 (R u7 Z1974 7) 37),Z2855,(R Z3942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),Z2056,(R Z2909 u128 128)⟩,⟨⟨Z500,Z4040,Z500,Z500⟩,Z1410,(R Z2354 u42 42),Z3335⟩,⟨⟨(R u71 Z745 71),Z4142,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,(R u113 Z2568 113),Z3616⟩,⟨Z924,Z1825,Z2766,Z3878⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3982,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1201,(R (R Z2194 u41 41) u59 59),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z569,Z4063,Z569,Z569⟩,(R (R Z1469 u25 25) u61 61),Z2382,Z3433⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,Z1592,(R u113 Z2632 113),Z3665⟩,⟨Z971,Z1867,Z2794,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4001,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1228,Z2241,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z599,Z4093,Z599,Z599⟩,Z1511,Z2435,Z3509⟩,⟨Z803,Z1631,Z2666,Z3759⟩,⟨Z1025,(R u37 Z1912 37),Z2815,Z3928⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z4022 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1392 u123 123),Z2267,Z3278⟩,⟨⟨Z673,Z4118,Z673,Z673⟩,Z1542,Z2479,Z3568⟩,⟨Z875,(R Z1734 u42 42),Z2700,Z3828⟩,⟨Z1106,(R u101 (R u71 Z2000 71) 101),Z2863,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),Z2029,Z2882⟩,⟨⟨Z446,(R Z4028 u90 90),Z446,Z446⟩,Z1397,(R u37 Z2291 37),Z3285⟩,⟨⟨Z701,Z4123,Z701,Z701⟩,Z1554,(R Z2487 u128 128),Z3575⟩,⟨Z880,(R (R Z1761 u66 66) u97 97),(R u101 Z2736 101),Z3854⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,Z1184,(R u106 Z2154 106),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,Z1427,Z2365,Z3380⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,Z1579,(R Z2593 u122 122),Z3632⟩,⟨Z940,Z1842,Z2772,Z3884⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3989,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1213,(R Z2218 u105 105),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,(R Z1497 u125 125),Z2392,Z3443⟩,⟨⟨Z787,Z4163,Z787,Z787⟩,Z1600,Z2651,Z3716⟩,⟨Z994,(R u37 (R Z1888 u5 5) 37),Z2799,Z3910⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1363 u25 25) u59 59),Z2254,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4104,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1516,Z2456,Z3519⟩,⟨(R u1 Z823 1),Z1643,Z2682,Z3764⟩,⟨Z1051,(R u101 Z1937 101),Z2830,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3957,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1149 7),Z2034,Z2886⟩,⟨⟨(R Z465 u42 42),(R Z4032 u90 90),(R Z465 u42 42),(R Z465 u42 42)⟩,Z1402,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨(R u7 Z723 7),Z4127,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1558,(R u121 (R u113 Z2525 113) 121),Z3589⟩,⟨Z903,Z1788,Z2753,Z3863⟩⟩,⟨⟨⟨Z158,Z3975,Z158,Z158⟩,Z1193,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3052⟩,⟨⟨(R Z541 u73 73),Z4050,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1437,Z2369,Z3386⟩,⟨⟨Z765,Z4151,Z765,Z765⟩,Z1583,(R (R Z2615 u49 49) u59 59),Z3652⟩,⟨Z950,Z1848,Z2784,Z3892⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3994,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1221,Z2223,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z586,Z4076,Z586,Z586⟩,Z1501,Z2414,Z3463⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,Z1608,Z2656,Z3724⟩,⟨Z1003,(R u101 Z1895 101),Z2804,Z3919⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4014,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1372,(R u106 Z2260 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4109,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1529,Z2460,Z3531⟩,⟨(R u65 Z849 65),(R Z1657 u128 128),Z2687,Z3789⟩,⟨(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),Z2843,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),Z2053,(R Z2906 u128 128)⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,Z1406,Z2343,Z3327⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1563,Z2541,Z3613⟩,⟨Z919,(R Z1814 u97 97),Z2760,Z3873⟩⟩,⟨⟨⟨Z164,Z3979,Z164,Z164⟩,Z1197,Z2188,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z563,Z4058,Z563,Z563⟩,(R Z1441 u90 90),(R u106 Z2374 106),Z3413⟩,⟨⟨Z772,Z4155,Z772,Z772⟩,Z1588,(R u113 Z2623 113),Z3660⟩,⟨Z966,Z1862,Z2791,Z3898⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3998,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1225,Z2231,Z3221⟩,⟨⟨Z595,Z4087,Z595,Z595⟩,Z1505,Z2427,Z3505⟩,⟨Z800,Z1628,Z2662,Z3756⟩,⟨Z1021,Z1905,Z2810,Z3925⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4018 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1389 u89 89) u123 123),(R u106 Z2264 106),Z3272⟩,⟨⟨Z657,Z4113,Z657,Z657⟩,Z1536,Z2468,Z3545⟩,⟨Z866,Z1712,Z2691,Z3824⟩,⟨Z1098,(R u101 (R u71 Z1988 71) 101),Z2856,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),Z2057,(R Z2910 u128 128)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,Z1411,(R u106 Z2356 106),Z3339⟩,⟨⟨(R u71 Z746 71),Z4143,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1569,(R u113 Z2570 113),Z3617⟩,⟨Z926,Z1827,Z2767,Z3879⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3983,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1202,(R Z2195 u59 59),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z570,Z4067,Z570,Z570⟩,(R (R Z1470 u25 25) u61 61),Z2383,Z3434⟩,⟨⟨Z776,Z4159,Z776,Z776⟩,Z1594,(R Z2645 u123 123),Z3666⟩,⟨Z977,Z1868,Z2795,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4002,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1305,(R u106 Z2250 106),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z602,Z4095,Z602,Z602⟩,Z1512,Z2437,Z3510⟩,⟨Z804,Z1632,Z2667,Z3760⟩,⟨Z1028,(R u101 Z1932 101),Z2817,Z3930⟩⟩,⟨⟨⟨(R (R Z410 u25 25) u41 41),(R Z4023 u90 90),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R (R Z1393 u89 89) u123 123),Z2268,Z3279⟩,⟨⟨Z675,Z4119,Z675,Z675⟩,Z1546,(R Z2482 u128 128),Z3569⟩,⟨Z876,(R Z1737 u42 42),(R u37 Z2703 37),Z3829⟩,⟨Z1125,Z2011,Z2868,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3954,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1139 7),Z2030,Z2883⟩,⟨⟨Z451,(R Z4029 u90 90),Z451,Z451⟩,Z1399,(R u101 Z2304 101),Z3317⟩,⟨⟨(R u7 Z707 7),Z4124,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1555,(R u121 (R u113 Z2516 113) 121),Z3577⟩,⟨Z882,Z1765,(R u113 (R u101 Z2738 101) 113),Z3858⟩⟩,⟨⟨⟨Z155,Z3972,Z155,Z155⟩,Z1187,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z529,Z4047,Z529,Z529⟩,Z1428,(R u106 Z2366 106),Z3382⟩,⟨⟨Z761,Z4148,Z761,Z761⟩,Z1580,Z2594,Z3635⟩,⟨Z945,Z1843,Z2780,Z3885⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,Z1215,(R (R Z2219 u105 105) u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z578,Z4073,Z578,Z578⟩,(R (R Z1498 u89 89) u125 125),Z2408,Z3445⟩,⟨⟨Z788,Z4164,Z788,Z788⟩,Z1603,Z2653,Z3719⟩,⟨Z995,(R u101 Z1889 101),Z2800,Z3913⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1364 u25 25) u59 59),Z2255,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z628,Z4106,Z628,Z628⟩,Z1517,Z2457,Z3524⟩,⟨(R u65 Z840 65),(R Z1654 u128 128),Z2684,Z3776⟩,⟨Z1054,(R u101 Z1938 101),Z2834,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1151,Z2035,Z2888⟩,⟨⟨(R u106 Z479 106),(R Z4033 u90 90),(R u106 Z479 106),(R u106 Z479 106)⟩,Z1403,Z2329,Z3322⟩,⟨⟨(R u7 Z725 7),Z4128,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1559,(R u121 (R u113 Z2529 113) 121),Z3591⟩,⟨(R (R Z911 u66 66) u90 90),Z1791,Z2754,Z3864⟩⟩,⟨⟨⟨Z159,Z3976,Z159,Z159⟩,Z1194,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z3077 u59 59)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,Z1438,Z2371,Z3388⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,Z1584,(R (R Z2616 u49 49) u59 59),Z3654⟩,⟨Z952,Z1850,Z2786,Z3895⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3995,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1222,Z2228,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z588,Z4077,Z588,Z588⟩,Z1502,Z2418,Z3467⟩,⟨Z797,Z1609,Z2657,Z3746⟩,⟨Z1017,(R u101 Z1896 101),Z2806,Z3920⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4015,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1373,(R u106 Z2261 106),Z3267⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4110,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1530,Z2461,Z3534⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z1658 u128 128),Z2688,Z3791⟩,⟨Z1076,(R u37 (R u7 Z1971 7) 37),Z2847,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3962 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2054,(R Z2907 u128 128)⟩,⟨⟨Z497,Z4038,Z497,Z497⟩,Z1407,Z2344,Z3328⟩,⟨⟨(R u71 Z740 71),Z4140,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1564,Z2560,Z3614⟩,⟨Z921,(R Z1817 u97 97),Z2764,Z3874⟩⟩,⟨⟨⟨Z184,Z3980,Z184,Z184⟩,Z1199,(R (R Z2191 u41 41) u59 59),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z567,Z4059,Z567,Z567⟩,Z1447,Z2375,Z3424⟩,⟨⟨Z773,Z4156,Z773,Z773⟩,Z1589,(R u113 Z2624 113),Z3661⟩,⟨Z969,Z1865,Z2792,Z3900⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3999 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1226,Z2232,Z3231⟩,⟨⟨Z596,Z4089,Z596,Z596⟩,Z1506,Z2430,Z3506⟩,⟨Z801,Z1629,Z2663,Z3757⟩,⟨Z1022,(R u37 Z1907 37),Z2811,Z3926⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z4019 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1390 u89 89) u123 123),(R u106 Z2265 106),Z3273⟩,⟨⟨Z664,Z4116,Z664,Z664⟩,Z1540,Z2472,Z3564⟩,⟨Z868,Z1724,Z2693,Z3825⟩,⟨Z1101,(R u101 (R u71 Z1997 71) 101),Z2858,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),Z2059,(R Z2911 u128 128)⟩,⟨⟨Z509,Z4043,Z509,Z509⟩,Z1412,Z2358,Z3341⟩,⟨⟨(R u71 Z748 71),Z4144,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1571,(R u113 Z2573 113),Z3618⟩,⟨Z928,Z1831,Z2768,Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1205,Z2201,Z3158⟩,⟨⟨Z571,Z4068,Z571,Z571⟩,Z1476,Z2385,Z3436⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1595,Z2647,Z3668⟩,⟨Z991,Z1869,Z2796,Z3905⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1309 u25 25),(R u106 Z2251 106),(R Z3236 u59 59)⟩,⟨⟨Z605,Z4097,Z605,Z605⟩,Z1513,Z2443,Z3512⟩,⟨Z806,Z1633,Z2675,Z3761⟩,⟨Z1030,(R u101 Z1933 101),Z2821,Z3931⟩⟩,⟨⟨⟨Z440,(R Z4024 u90 90),Z440,Z440⟩,Z1394,Z2269,Z3280⟩,⟨⟨Z678,Z4120,Z678,Z678⟩,(R Z1547 u90 90),(R Z2484 u128 128),Z3570⟩,⟨Z877,(R u106 Z1749 106),(R u37 Z2716 37),Z3830⟩,⟨Z1126,Z2022,Z2872,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1146 7),Z2031,Z2884⟩,⟨⟨Z452,(R Z4030 u90 90),Z452,Z452⟩,Z1400,(R u101 Z2311 101),Z3318⟩,⟨⟨(R u7 Z713 7),Z4125,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1556,(R u121 (R u113 Z2519 113) 121),Z3578⟩,⟨Z894,Z1773,(R u101 Z2742 101),Z3860⟩⟩,⟨⟨⟨Z156,Z3973,Z156,Z156⟩,Z1189,(R u106 (R Z2165 u105 105) 106),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z538,Z4048,Z538,Z538⟩,Z1429,(R u106 Z2367 106),Z3384⟩,⟨⟨Z762,Z4149,Z762,Z762⟩,Z1581,Z2601,Z3645⟩,⟨Z947,Z1844,Z2781,Z3886⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,Z1217,(R (R Z2220 u105 105) u123 123),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z581,Z4074,Z581,Z581⟩,(R (R Z1499 u89 89) u125 125),Z2409,Z3446⟩,⟨⟨Z790,Z4165,Z790,Z790⟩,Z1605,Z2654,Z3721⟩,⟨Z996,(R u101 Z1891 101),Z2802,Z3916⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1365 u25 25) u59 59),Z2257,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z629,Z4107,Z629,Z629⟩,Z1519,Z2458,Z3527⟩,⟨(R u65 Z843 65),(R Z1655 u128 128),Z2685,Z3784⟩,⟨Z1058,(R u101 Z1939 101),Z2837,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1163 71),Z2051,Z2891⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z4034,(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,Z1404,Z2332,Z3324⟩,⟨⟨Z728,Z4129,Z728,Z728⟩,Z1560,(R u121 (R u113 Z2532 113) 121),Z3596⟩,⟨(R (R Z915 u66 66) u90 90),Z1799,Z2755,Z3866⟩⟩,⟨⟨⟨Z160,Z3977,Z160,Z160⟩,Z1195,(R (R u106 Z2169 106) u122 122),Z3098⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1439,(R u106 Z2372 106),Z3390⟩,⟨⟨Z770,Z4153,Z770,Z770⟩,Z1585,(R (R Z2618 u49 49) u59 59),Z3656⟩,⟨Z958,Z1855,Z2788,Z3896⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3996,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1223,Z2229,Z3211⟩,⟨⟨Z589,Z4078,Z589,Z589⟩,Z1503,Z2420,Z3469⟩,⟨Z798,Z1616,Z2659,Z3752⟩,⟨Z1019,(R u101 Z1901 101),Z2807,Z3923⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4016,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1384,(R u106 Z2262 106),Z3268⟩,⟨⟨Z652,Z4111,Z652,Z652⟩,Z1534,Z2462,Z3536⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u1 Z1666 1) 37),Z2689,Z3792⟩,⟨Z1079,(R u37 (R u7 Z1973 7) 37),Z2850,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1171 71),Z2055,Z2908⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,Z1408,Z2345,Z3333⟩,⟨⟨(R u71 Z742 71),Z4141,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1565,(R Z2564 u49 49),Z3615⟩,⟨Z922,Z1818,Z2765,Z3875⟩⟩,⟨⟨⟨Z187,(R Z3981 u90 90),Z187,Z187⟩,Z1200,(R (R Z2193 u41 41) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,(R Z1468 u25 25),Z2379,Z3432⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,Z1591,Z2626,Z3663⟩,⟨Z970,Z1866,Z2793,Z3902⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4000,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1227,Z2240,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z597,Z4091,Z597,Z597⟩,Z1507,Z2432,Z3508⟩,⟨Z802,Z1630,Z2665,Z3758⟩,⟨Z1023,(R u37 Z1908 37),Z2813,Z3927⟩⟩,⟨⟨⟨Z386,(R Z4020 u90 90),Z386,Z386⟩,(R (R Z1391 u89 89) u123 123),Z2266,Z3274⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,Z1541,Z2474,Z3566⟩,⟨Z869,Z1728,Z2696,Z3826⟩,⟨Z1102,(R u101 (R u71 Z1999 71) 101),Z2859,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2060,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,Z1413,(R u106 Z2361 106),Z3351⟩,⟨⟨(R u71 Z749 71),Z4145,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1572,(R u113 Z2577 113),Z3619⟩,⟨Z932,Z1837,Z2769,Z3881⟩⟩,⟨⟨⟨Z263,Z3987,Z263,Z263⟩,Z1210,Z2203,(R Z3182 u61 61)⟩,⟨⟨Z572,Z4069,Z572,Z572⟩,(R (R Z1495 u89 89) u125 125),Z2388,Z3437⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,Z1597,Z2648,Z3670⟩,⟨Z992,Z1870,Z2797,Z3906⟩⟩,⟨⟨⟨Z334,Z4007,Z334,Z334⟩,Z1341,(R u106 Z2252 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z609,Z4099,Z609,Z609⟩,Z1514,Z2444,Z3514⟩,⟨Z808,Z1634,Z2678,Z3762⟩,⟨Z1032,(R u101 Z1934 101),Z2824,Z3932⟩⟩,⟨⟨⟨Z441,(R Z4026 u90 90),Z441,Z441⟩,Z1395,Z2276,Z3283⟩,⟨⟨Z685,Z4121,Z685,Z685⟩,(R Z1549 u90 90),(R Z2485 u128 128),Z3572⟩,⟨Z878,(R u106 Z1752 106),(R u101 Z2729 101),Z3831⟩,⟨Z1127,Z2025,Z2880,Z3950⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
