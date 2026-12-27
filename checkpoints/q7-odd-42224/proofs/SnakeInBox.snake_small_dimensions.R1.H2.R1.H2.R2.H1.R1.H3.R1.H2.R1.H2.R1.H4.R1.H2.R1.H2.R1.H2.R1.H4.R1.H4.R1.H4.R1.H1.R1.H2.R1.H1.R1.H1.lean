import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2447005 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 125358553464916) (lf 1204357) (lf 1204357)) (lf 103916265447603) (lf 977398781112287384) (lf 8523800679)) (node (lf 117108525670533) (lf 35738222026805) (lf 7181492323) (lf 3408169)) (node (lf 11476967587) (lf 125908377182341) (lf 132506789404873) (lf 3441021)) (node (lf 129204361732267) (lf 102762974726248130400632852) (lf 1144045712696983726) (lf 138549740404776))) (node (node (node (lf 110511187370117) (lf 126459138850916) (lf 110511187370117) (lf 110511187370117)) (lf 828762948696850582) (lf 68725718556701) (lf 8389615675)) (node (lf 963857191877664914) (lf 68723570810925) (lf 107598678076773038304034852) (lf 3408193)) (node (lf 99517413531813) (lf 114912455598217) (lf 16040943843) (lf 1835104)) (node (lf 11879702695) (lf 12618104422856315822162) (lf 974965) (lf 109963242962996))) (node (node (lf 1302673) (lf 3825655833) (lf 9298167940976811344076) (lf 115457101795695841518534718)) (node (lf 972878684850651272) (lf 106115557073053) (lf 131407143297191) (lf 3473751)) (node (lf 127005875314855) (lf 14832738501) (lf 130307900350637) (lf 125354526933016)) (node (lf 97318390276241) (lf 1777753) (lf 2007267) (lf 126456051843126))) (node (node (lf 29139004497941) (lf 106115288703145) (lf 140202699612319) (lf 925761)) (node (lf 121508719730843) (lf 106115557171377) (lf 7047274569) (lf 3539303)) (node (lf 128104984289447) (lf 132506252353681) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 12550840499) (lf 6510288969) (lf 8389566549) (lf 123158187999296)))) (node (node (node (node (lf 9463472261) (lf 139652204838996) (lf 9463472261) (lf 9463472261)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 7986798647)) (node (lf 7822122132367603810436) (lf 33539064504365) (lf 15772475619) (lf 3391797)) (node (lf 15235113123) (lf 127008023060679) (lf 132506789388457) (lf 3211649)) (node (lf 102816082649251) (lf 121510330785989) (lf 132507192107185) (lf 102266124582956))) (node (node (node (lf 110512261177481) (lf 131956831289446) (lf 110512261177481) (lf 110512261177481)) (lf 1107986675685179542) (lf 123709890977949) (lf 2072701)) (node (lf 1261038684137005076) (lf 106115557187757) (lf 9003074085041039229092) (lf 3457353)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 1941613) (lf 2064508)) (node (lf 16040452263) (lf 122610110881943) (lf 958515) (lf 125356405981236))) (node (node (lf 11879456909) (lf 31339638497305) (lf 9298154428528259072156) (lf 17114710238)) (node (lf 102815008792731) (lf 139100905971869) (lf 8781695141208057757862) (lf 3277149)) (node (lf 1035923583082487970) (lf 14832738445) (lf 132507057823917) (lf 139648178307096)) (node (lf 132503030833297) (lf 48934106603545) (lf 2023635) (lf 105565599039546))) (node (node (lf 86321931657363) (lf 864792845495992488) (lf 123710025212121) (lf 3416479)) (node (lf 846763051944411276) (lf 12953551024) (lf 62129454227529) (lf 3506547)) (node (lf 97318121808009) (lf 6107603027) (lf 132507192090855) (lf 94569274638376)) (node (lf 12282388643) (lf 123709622509781) (lf 7852433461) (lf 138551351017536)))) (node (node (node (node (lf 10000375941) (lf 131955757547606) (lf 10000375941) (lf 10000375941)) (lf 9002839869819446395028) (lf 14967070875) (lf 17114783927)) (node (lf 118207768879251) (lf 68723570860077) (lf 57731139264581) (lf 3522869)) (node (lf 55528357437477) (lf 12101532535098593321028) (lf 1049465172316979368) (lf 1409068)) (node (lf 1417261) (lf 121510330671253) (lf 132507057856689) (lf 125355869110316))) (node (node (node (lf 900812294115631236) (lf 139654083887216) (lf 900812294115631236) (lf 900812294115631236)) (lf 31339772813353) (lf 139103322218709) (lf 139104664395965)) (node (lf 119307280507017) (lf 103916399665309) (lf 9003074085041038983332) (lf 3375445)) (node (lf 125906229436549) (lf 1794253) (lf 62129722662957) (lf 98966247473176)) (node (lf 62125695672361) (lf 135804653068487) (lf 1007715) (lf 139650057355316))) (node (node (lf 936845489248239752) (lf 4362543129) (lf 1576329145255452762) (lf 8523849825)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 1908841) (lf 3391845)) (node (lf 1384489) (lf 123709085556937) (lf 139104127590605) (lf 100066027552796)) (node (lf 132504104607889) (lf 48934106505241) (lf 1728691) (lf 123157785346106))) (node (node (lf 117110136283283) (lf 94905178124558541550665770) (lf 1013431976714764496) (lf 3547567)) (node (lf 10671579287) (lf 55531042054213) (lf 57731139051561) (lf 3449251)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 132507192058031) (lf 105564391079976)) (node (lf 6863008549520194945170) (lf 123709622509721) (lf 16443547861) (lf 123158724870216)))) (node (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 11437512784544570728498) (lf 51133398294557) (lf 974953)) (node (lf 100615985488019) (lf 35738221912093) (lf 107598678076773038304280612) (lf 3473719)) (node (lf 99517145063587) (lf 119310502125765) (lf 109412288176133265261609002) (lf 1572928)) (node (lf 130304812884109) (lf 9002984002601856041108) (lf 1085498367919587504) (lf 139649520484396))) (node (node (lf 95118293049477) (lf 35737953558553) (lf 139103322218653) (lf 139104060407996)) (node (lf 972861642219094152) (lf 139100906021021) (lf 1612353544764842082) (lf 3490133)) (node (lf 100616656707747) (lf 6241755205) (lf 132507057873125) (lf 109961363914776)) (node (lf 106114751783081) (lf 9076798002144061571222) (lf 811059) (lf 116560447045686))) (node (node (lf 10403111059) (lf 101717107974297) (lf 140202833862871) (lf 1024113)) (node (lf 981886983818403986) (lf 1581121) (lf 57731273498665) (lf 3539301)) (node (lf 1333122668064800809) (lf 132505178579089) (lf 9298240007368016167084) (lf 116558702215196)) (node (lf 3691421747) (lf 53332287332377) (lf 958565) (lf 139650460008506))) (node (node (lf 99516071190661) (lf 103366643761306) (lf 123709823844560) (lf 3424537)) (node (lf 35736342732825) (lf 125908377215173) (lf 7047028777) (lf 3219847)) (node (lf 8560118009301034107016) (lf 1744981) (lf 140203773485231) (lf 123156577386536)) (node (lf 93091568025198314593337364) (lf 119311307448473) (lf 1040503) (lf 138551887888456))))) (node (node (node (node (node (lf 1335429) (lf 126458065109076) (lf 1335429) (lf 1335429)) (lf 103915996995749) (lf 1008925627905540248) (lf 8523800663)) (node (lf 117110136348821) (lf 35738222026797) (lf 15504023779) (lf 3457321)) (node (lf 11476983971) (lf 954875284611965060) (lf 132506789404841) (lf 3473789)) (node (lf 102815948431523) (lf 102762974708232082422267924) (lf 1974385) (lf 139649252048936))) (node (node (node (lf 110512261111941) (lf 131956697071716) (lf 110512261111941) (lf 110512261111941)) (lf 1107986675685277862) (lf 105181121531399715726917660) (lf 8523833403)) (node (lf 963870386017198226) (lf 68723570810909) (lf 128108474179749) (lf 3440961)) (node (lf 95119098552453) (lf 8560262142083443769540) (lf 16040943787) (lf 1867876)) (node (lf 16040468655) (lf 12618104422856315822162) (lf 1007733) (lf 116560312827956))) (node (node (lf 1433745) (lf 35737953542185) (lf 8265136760400524181660) (lf 140204243271902)) (node (lf 1269787) (lf 139101174472877) (lf 135805189808295) (lf 3490135)) (node (lf 127005875298467) (lf 15906480325) (lf 139104127639725) (lf 126454038577176)) (node (lf 132503030833321) (lf 53332287348821) (lf 2007251) (lf 131953610063926))) (node (node (lf 46731190542357) (lf 106115288703129) (lf 140202699579551) (lf 794689)) (node (lf 121506572181645) (lf 106115490054320) (lf 7047274537) (lf 3441003)) (node (lf 101716168335497) (lf 1008921229187940496) (lf 1957999) (lf 131951865233436)) (node (lf 12148170915) (lf 53332287234073) (lf 8389566517) (lf 125357211287616)))) (node (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 6936804533563976614036) (lf 14967087323) (lf 7986667575)) (node (lf 7822230220957683957892) (lf 33539064504349) (lf 15504007331) (lf 3424565)) (node (lf 8338730055520019054755) (lf 14362935495) (lf 128108474212521) (lf 1245208)) (node (lf 129205167022243) (lf 121510330785941) (lf 132507192074417) (lf 105564659515436))) (node (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 1107986125593821334) (lf 139103053766869) (lf 8389615677)) (node (lf 10330573028833030774804) (lf 106115557187741) (lf 8707908163813707907236) (lf 3490121)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 62129722712109) (lf 2080894)) (node (lf 1071953480082866342) (lf 119311441649815) (lf 974947) (lf 126455917625396))) (node (node (lf 11879456905) (lf 3825639465) (lf 9298167940976408625308) (lf 140204243271902)) (node (lf 120407194837147) (lf 139100905906333) (lf 9076843046387410583718) (lf 3211615)) (node (lf 1035927981128999074) (lf 15906480269) (lf 139104396091597) (lf 92369446043676)) (node (lf 106114751733905) (lf 6510288983) (lf 2023603) (lf 109963645616186))) (node (node (lf 99516071190675) (lf 833265998702641304) (lf 123710025212113) (lf 3449251)) (node (lf 990895282651873428) (lf 12953518256) (lf 62129454227497) (lf 3375481)) (node (lf 128104984289445) (lf 14430150867) (lf 140203907735787) (lf 98967321215016)) (node (lf 12282388627) (lf 119311441764553) (lf 16980549861) (lf 139650862661696)))) (node (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 9002857884217955877012) (lf 14698569883) (lf 16577781975)) (node (lf 100615985504407) (lf 35738221977645) (lf 57731139264549) (lf 3359031)) (node (lf 55528894308389) (lf 1477237858288345156) (lf 1080992019110232232) (lf 1474612)) (node (lf 59927477755949) (lf 9003002018649834406084) (lf 132507057660081) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 31339772813337) (lf 123709890928797) (lf 139104597410012)) (node (lf 119307280490633) (lf 139100906021045) (lf 1892455) (lf 3391829)) (node (lf 6641602578041397330052) (lf 1925325) (lf 68727060930605) (lf 100065759117336)) (node (lf 62126769446953) (lf 122609976533143) (lf 1007699) (lf 102266795671606))) (node (node (lf 10134659219) (lf 3825541145) (lf 123710025195735) (lf 1040497)) (node (lf 120407194820755) (lf 35738356244535) (lf 62129454243941) (lf 3424613)) (node (lf 1333096279248805924) (lf 132505178579145) (lf 139104127590573) (lf 102265050841116)) (node (lf 7084346957107568115856) (lf 5973401625) (lf 1108019663920054450) (lf 125356808634426))) (node (node (lf 86321931657349) (lf 94905178124558541550665754) (lf 123709958095064) (lf 3383707)) (node (lf 14966579355) (lf 117111747322053) (lf 7584161865) (lf 3473785)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 140203907735727) (lf 109962437656616)) (node (lf 1482805) (lf 119311441666201) (lf 16443547829) (lf 125357748158536)))) (node (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 11437512784544570728498) (lf 68725987057749) (lf 958553)) (node (lf 118209782145171) (lf 68723839311917) (lf 107598382910851810972958756) (lf 3506487)) (node (lf 125905424130211) (lf 110514274869385) (lf 16040960235) (lf 1638472)) (node (lf 8707709976289488486564) (lf 9003002017000365523092) (lf 1085498367919390896) (lf 100067638165556))) (node (node (lf 112710479093893) (lf 4362543159) (lf 139103053717709) (lf 1139544861982818492)) (node (lf 972878684850667668) (lf 106115557138605) (lf 1612353545167503463) (lf 3539285)) (node (lf 127004935774371) (lf 14027432133) (lf 139104396091627) (lf 116558433779736)) (node (lf 132503030849705) (lf 9076770979996205891734) (lf 679987) (lf 117659958689846))) (node (node (lf 14161240211) (lf 106115288719529) (lf 123710025162911) (lf 1024097)) (node (lf 981886983952621714) (lf 4362592289) (lf 7584161895) (lf 3359079)) (node (lf 10920940896786848227364) (lf 132506252353737) (lf 8855504637150434525356) (lf 117658213859356)) (node (lf 3959857203) (lf 5973385289) (lf 958549) (lf 109964048269376))) (node (node (lf 117108257235077) (lf 846779546229620890) (lf 1859683) (lf 3490073)) (node (lf 53328528777241) (lf 117111478853765) (lf 132506789404901) (lf 3375485)) (node (lf 1400875) (lf 51133264076869) (lf 140203773452463) (lf 125355600674856)) (node (lf 93091568007182266614972436) (lf 123709622395033) (lf 974951) (lf 139651399532616))))) (node (node (node (node (node (lf 1335443) (lf 131955623329876) (lf 1335443) (lf 1335443)) (lf 103916265447589) (lf 6376104027) (lf 8523800631)) (node (lf 117110136283269) (lf 35738222026781) (lf 15772459235) (lf 3522857)) (node (lf 12013854883) (lf 1026932878649892996) (lf 128108608430249) (lf 3383707)) (node (lf 129204227498147) (lf 102762974726248130400518164) (lf 132507192107241) (lf 98967589650476))) (node (node (node (lf 92919001391241) (lf 138553766936676) (lf 92919001391241) (lf 92919001391241)) (lf 1107986675685277846) (lf 123709890978005) (lf 8255266875)) (node (lf 963870386419851410) (lf 68723570745373) (lf 130307497435301) (lf 3547567)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 15772442795) (lf 1884262)) (node (lf 11745452199) (lf 1540295949653041234) (lf 958563) (lf 117659824472116))) (node (node (lf 1433759) (lf 35737953542169) (lf 9298167940976811344028) (lf 17114775790)) (node (lf 50031738724379) (lf 139101174472861) (lf 9076870068535266394310) (lf 3539287)) (node (lf 127005875364007) (lf 13758931085) (lf 139104396091621) (lf 131951596797976)) (node (lf 106114751766673) (lf 48934106603593) (lf 2007219) (lf 138550679928886))) (node (node (lf 46732801155093) (lf 101716973658265) (lf 1144036915530088606) (lf 14167666970339222224960)) (node (lf 121508719730837) (lf 106115490054320) (lf 57731273269289) (lf 3482023)) (node (lf 128105521160359) (lf 1080978823225868432) (lf 62129856929895) (lf 138548935098396)) (node (lf 12148170899) (lf 6510288921) (lf 7852564565) (lf 126456722931776)))) (node (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759972) (lf 14832853203) (lf 17114783975)) (node (lf 87421443301523) (lf 68723570860085) (lf 15772442787) (lf 3473717)) (node (lf 1351717) (lf 15436677319) (lf 132506789159081) (lf 1277980)) (node (lf 837765199746654370) (lf 121510599237781) (lf 132507191877809) (lf 117659287601196))) (node (node (node (lf 756688309946753156) (lf 139653412798566) (lf 756688309946753156) (lf 756688309946753156)) (lf 1515577) (lf 139103053766813) (lf 8389500989)) (node (lf 1261056277933662228) (lf 139101174472891) (lf 9003056068993060733092) (lf 3195211)) (node (lf 99517413499013) (lf 8560262142083443753096) (lf 59930565189677) (lf 85772107743256)) (node (lf 1450033) (lf 122609976631495) (lf 974931) (lf 131953475846196))) (node (node (lf 14026940553) (lf 3825639449) (lf 1826911) (lf 140204243271902)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 9076870068535266164902) (lf 3514795)) (node (lf 1035927981531660455) (lf 8707854109071898083468) (lf 139104396091565) (lf 94568469331996)) (node (lf 132504104607913) (lf 53332287348761) (lf 1859795) (lf 116560715481146))) (node (node (lf 117108257235091) (lf 864792845495894168) (lf 123710025179345) (lf 3482023)) (node (lf 990895282651873420) (lf 106115490054320) (lf 7047258185) (lf 3408249)) (node (lf 128104984289417) (lf 14698586323) (lf 132507192090799) (lf 100066832859176)) (node (lf 12550824099) (lf 119311441764505) (lf 16980549845) (lf 116561655005256)))) (node (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (lf 9002857885867424645268) (lf 999920078253867162) (lf 16577781943)) (node (lf 118208171548823) (lf 35738221977629) (lf 59930430971973) (lf 3408183)) (node (lf 55528894341157) (lf 12101532535098593321028) (lf 1080992018976014504) (lf 1490998)) (node (lf 103915728511141) (lf 8117540287063797563540) (lf 132506789224625) (lf 131952938975276))) (node (node (lf 112710479126669) (lf 3825655861) (lf 139103322218701) (lf 139104597409980)) (node (lf 119309428007061) (lf 103916399599773) (lf 13208400242012188368994) (lf 3424597)) (node (lf 8412490009117514285188) (lf 1925339) (lf 68726792429613) (lf 102264782405656)) (node (lf 106114751783085) (lf 9076798002144061571270) (lf 1007667) (lf 105565330604086))) (node (node (lf 10403094675) (lf 106115288719541) (lf 140202833862875) (lf 1040481)) (node (lf 837756402579759250) (lf 69823350956087) (lf 7047274597) (lf 3457381)) (node (lf 10920940896786848227364) (lf 132506252353741) (lf 130307497500845) (lf 105563585773596)) (node (lf 8855234388183685070992) (lf 53332287332425) (lf 2007157) (lf 131953878499386))) (node (node (lf 99516339658901) (lf 103366643826858) (lf 123709958095056) (lf 3375385)) (node (lf 14966579351) (lf 125907840344261) (lf 7584161833) (lf 3506553)) (node (lf 8560118005452542083208) (lf 14698569875) (lf 140203773485287) (lf 116559507521576)) (node (lf 93089501971846011145191444) (lf 123709622493385) (lf 16443416757) (lf 126457259802696)))) (node (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 1396180759429439538) (lf 53332555767837) (lf 860249)) (node (lf 118209782210711) (lf 68723839311901) (lf 107598678058756990325784612) (lf 3522871)) (node (lf 99517413499043) (lf 119311039013063) (lf 15906726115) (lf 1736788)) (node (lf 8707709974640019669132) (lf 9003002018649834291348) (lf 1085498367650955440) (lf 102266661453876))) (node (node (lf 918828891648401540) (lf 31339772715033) (lf 139103053717661) (lf 2089087)) (node (lf 7969822186296669536392) (lf 106115557138589) (lf 131407277777063) (lf 3359063)) (node (lf 100617059377319) (lf 14832771277) (lf 132507057873069) (lf 117657945423896)) (node (lf 132504104607919) (lf 9076798002144061472918) (lf 111830139851395718072385586) (lf 123157516910646))) (node (node (lf 7748434236364146507923) (lf 106115288719513) (lf 140202833862815) (lf 1024065)) (node (lf 1286173) (lf 4362575905) (lf 62129454243913) (lf 3408231)) (node (lf 97318121824421) (lf 123709085524113) (lf 9298240007368015970476) (lf 123155772080156)) (node (lf 3959873587) (lf 48933972287513) (lf 958517) (lf 116561118134336))) (node (node (lf 117110136316053) (lf 102816283967642) (lf 6913040483) (lf 3522841)) (node (lf 53330676293657) (lf 125907571875973) (lf 128108608659657) (lf 3391869)) (node (lf 58827831877675) (lf 102762974726248130400632900) (lf 1080995317913796782) (lf 126455112319016)) (node (lf 93091568025196665124454420) (lf 1008925627905638600) (lf 974935) (lf 117661971955796))))) (node (node (node (node (node (lf 10872832132) (lf 138552693194836) (lf 10872832132) (lf 10872832132)) (lf 134702859493557) (lf 6241869851) (lf 7986798679)) (node (lf 6641530511650192507012) (lf 68723839311931) (lf 15369789603) (lf 3375413)) (node (lf 12013887651) (lf 1026937276964839556) (lf 132506789388489) (lf 3441023)) (node (lf 129205167038635) (lf 121510599237843) (lf 132507192107217) (lf 100067101294636))) (node (node (node (lf 110511187435657) (lf 139653278580836) (lf 110511187435657) (lf 110511187435657)) (lf 9076626847213796245654) (lf 139103322218715) (lf 8255135803)) (node (lf 1253401) (lf 106115557187765) (lf 9003074085041039229124) (lf 3375433)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 1071986469458690218) (lf 1966192)) (node (lf 16040452267) (lf 1540295950055702615) (lf 958547) (lf 123157382692916))) (node (node (lf 11678236816) (lf 4362543157) (lf 9298167940976811278492) (lf 17114775774)) (node (lf 87421711769747) (lf 139100905971885) (lf 9076870068535266394278) (lf 3359067)) (node (lf 819750800968704162) (lf 15906611405) (lf 132507057823949) (lf 138548666662936)) (node (lf 132504104607917) (lf 5973401685) (lf 2023651) (lf 139650191573046))) (node (node (lf 46732801187861) (lf 106115288604825) (lf 1843297) (lf 3285391)) (node (lf 121508719730829) (lf 12953551032) (lf 7584161893) (lf 3359091)) (node (lf 128104447402121) (lf 5839167571) (lf 69826572574823) (lf 139648446742556)) (node (lf 12550856883) (lf 5973286937) (lf 7852564533) (lf 131954281152576)))) (node (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 9002857885867424759956) (lf 14832853147) (lf 17114783959)) (node (lf 100615582834835) (lf 33539064438813) (lf 1876069) (lf 3506485)) (node (lf 29140078370853) (lf 15436792007) (lf 1080992019110461608) (lf 1376296)) (node (lf 1053937981860438178) (lf 119311307415701) (lf 132507057856721) (lf 123156845821996))) (node (node (node (lf 900803498022609028) (lf 138554572243056) (lf 900803498022609028) (lf 900803498022609028)) (lf 35737953558581) (lf 123709890928845) (lf 114852565098911132447113276)) (node (lf 10330573028833030774804) (lf 103916399665325) (lf 9003074083391570215076) (lf 3260747)) (node (lf 125905692565637) (lf 181426532859980) (lf 68727060930661) (lf 92369177608216)) (node (lf 35737416605737) (lf 118211661586583) (lf 974899) (lf 138550545711156))) (node (node (lf 14027202705) (lf 4362543145) (lf 69825498701911) (lf 1040509)) (node (lf 120407060603027) (lf 9298023808194401632412) (lf 9076870067985174806694) (lf 3375461)) (node (lf 1035927981531652258) (lf 1712209) (lf 132507057627309) (lf 98966515908636)) (node (lf 132503030800529) (lf 5973401673) (lf 1859763) (lf 117660227125306))) (node (node (lf 99516339626131) (lf 864792845361676440) (lf 123709890961617) (lf 3514795)) (node (lf 990895282651824268) (lf 1613893) (lf 7047258153) (lf 3424633)) (node (lf 128105521160329) (lf 14295916691) (lf 140203907735783) (lf 102265856147496)) (node (lf 12550824083) (lf 123709622509769) (lf 16980549813) (lf 117661166649416)))) (node (node (node (node (lf 11074183301) (lf 125359358771296) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 1810525) (lf 16577650871)) (node (lf 118209782161559) (lf 68723839311925) (lf 107598678076773038304280644) (lf 3424567)) (node (lf 95119098552483) (lf 114912455614661) (lf 7181459499) (lf 1523770)) (node (lf 130304812884133) (lf 9003002018649834406036) (lf 1085498367919587536) (lf 138550008840236))) (node (node (lf 112711552868493) (lf 35737953558569) (lf 123709890863261) (lf 139104597278908)) (node (lf 828746454143238280) (lf 139100906021037) (lf 13208400242012188368994) (lf 3473749)) (node (lf 8412526037914533249156) (lf 15705260236) (lf 59930162339885) (lf 105563317338136)) (node (lf 132503030849709) (lf 8191327264458147414166) (lf 811091) (lf 109963377180726))) (node (node (lf 12013707411) (lf 101717107974313) (lf 123710025195679) (lf 1040449)) (node (lf 981871590655615122) (lf 69823216705591) (lf 57731273498697) (lf 3506533)) (node (lf 1333122668064743460) (lf 123709085556881) (lf 139104127393965) (lf 109961632350236)) (node (lf 1466419) (lf 6510288981) (lf 1024117) (lf 138550948364346))) (node (node (lf 117108525703317) (lf 103366643826842) (lf 123709958062288) (lf 3408153)) (node (lf 122056462254230) (lf 112713432342661) (lf 62129453998121) (lf 3539321)) (node (lf 8560118009301034123400) (lf 981902380739747986) (lf 131407411994799) (lf 117659019165736)) (node (lf 93091568025198314593337380) (lf 123709622493337) (lf 2023543) (lf 131954818023496)))) (node (node (node (node (lf 92919001325701) (lf 139653010145376) (lf 92919001325701) (lf 92919001325701)) (lf 100617327796375) (lf 68725987057693) (lf 13872483031964266987576)) (node (lf 819742003801809042) (lf 33538661785629) (lf 107598678076771388835266596) (lf 3359035)) (node (lf 125906229436579) (lf 128107668906183) (lf 15906726059) (lf 1753174)) (node (lf 11879702699) (lf 1761367) (lf 1085497268139327664) (lf 105565196386356))) (node (node (lf 918828892453707908) (lf 3825655849) (lf 139103053652125) (lf 8523735103)) (node (lf 972878684850667656) (lf 139101174472885) (lf 128108608413863) (lf 3408215)) (node (lf 127005338443943) (lf 15906513101) (lf 139104127639781) (lf 123155503644696)) (node (lf 106114751766697) (lf 9076798001593970114710) (lf 2023669) (lf 125356540198966))) (node (node (lf 1220629) (lf 101717107875993) (lf 140202699612375) (lf 925793)) (node (lf 121506572230805) (lf 96716463925156082222497824) (lf 62129454243881) (lf 3457383)) (node (lf 97318121824393) (lf 132505178546321) (lf 9298226494919463764140) (lf 125354795368476)) (node (lf 12282405043) (lf 5973385241) (lf 8389566565) (lf 117660629778496))) (node (node (lf 99516339626117) (lf 1548349) (lf 7181475939) (lf 3375401)) (node (lf 11208532131) (lf 125908377247941) (lf 128108608659625) (lf 3416479)) (node (lf 102816082665643) (lf 102762089264516544363790356) (lf 1144046262788374702) (lf 131952670539816)) (node (lf 93091568025198314593222676) (lf 1008925627905638552) (lf 974903) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p2447005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a4d2c569091213124d1c45306e20ed24d0c093008d266622a8642932f06ec023498f8a721214253466f8cbe19bc3b149578282132a337c66f11bb198c3aa48cf80f60e62337c66f0cb61d92337c1370cde19543b3466f89a2233c2b7856b0ec2138c26a874b0ebe073444c85450bd61cb431986350b3e216c13f82ad057e0cf43ac87530e9e0cdc03281db081607e4323868f0b8e183c33784a70eb61ae417788fc919f1344322860d0ec2138c26a874b11ba1d7a09bc1370bee17e42fd87670ec2233c3ae865f12561d8a467c1370bfa1d6c2fd87610bf21d9c2fb898f08b21d8c0cdc56f0c8504de30f88cf0ece195c32a86530c9e1d543ae87630eca255c09b872d07be0f4c4cb413793321d5c1ad8957078211e42188855086a1d6429d83c70eb6116c4cd859b0b3e148c2b685070a1a011c0138051133a00fc18382c3064a18d40cd83b30bde04dc05c899f800a022a4cec011002a02e41d983249333255c1ed83cf132f1d643ad8453132d255e1e089570eb2262e218847292af0f041ed898b0ead233e30f83c112ae1d6c1e583cf078e1d743ab8759119e11cc21887650cb21d8c4c5c35b08ed233e30f89570eb60f2c3ae8455078e1d641e7875707a61cb41e089990ec6198432c898b0eaa1d9446784310e9a11e4319863711b60d44294827f055a0afc3af83370ea61d3c28d81db022a19140fb860d0d1a1d8433686d51311266622e845506b6265c3b2865d0eaa11e42178879133615ac4cc859a933707440de8046933314f428f8999008e06f417482eb0b3a19140d5826304ba099c28085cb02960b4400280d704f926660e880270b3a0144280803f061e005419249978bda10c431989938a7626424abc3c10c1e25643ae83d70cbe196c3ac87630eca0dac4ab845f132626562b58644932717b442d8337125e0e4a4c8c54b066d263e32987670bee17f43ad898d88b2191a4c5c5fd0c3e19641e387650bda1d624c4c5d908fa12624c3c30f0a0a0c2a4c2c3670745260e311827093031714019896e92ff12744bec86103ed25ee2b981bb0b3925e638086b58de21ad2467c2c3119d25de30282d7043525d60ec876c92e7118c023497188b6011a4b7c96b008e25b6064827692d705fc13a4969839a05e24b3c2f9094d259616b827292c7185c1124961890e12a2356c6ad065d257e157827692bb1174323495b8fc615143f3495988b2255e307864692ab0b5c3f5470783d21c1a4a9c0c9008d254603b843d0bda0dac1cb494f844a1e1a4a6c6570ecd252e15c8636929316fc31b49478bda251621e82c50c6d250e3318661103525060bb80ff02f124fe09e8046927b227c1c1493b8bd2178c403493985260a5c3cb493783de07b40034927924e1e8c2f287a8926b15142544933838615342cf49318242070c0bc492f86860d04319492d8ae6011a495c56f0c8924a63068646924f179c2f48800924b19b437949238612184c1dd492186de0e6248fc139000d247643884b88e071b94381491b915607ea48cc47d09aa127248bc6110c8924560fd891390c21272488c6d50dca1ada110c2210b9608a2487c13903d20882486c1b9027a05da485c66d0d19212642486d0921306e402349078dfe1b42482c11b000d240e0f1820c9203153431a48cf8bda233a47fc5f10b9a121c474839891fb0f1c1b3838291f715240e3835b0b3d23e630783b891ef0c2426548f583ca23ce035820e91e323c40df81c30fcd23c63c581cd0f2923be2f585530c6923b642b86ec91d70d6c23c48e980da001a369c6f10da5239e1fd80be91cb07342cc48e38f52141c3d640bd80fa0fe405e48e184c609943b848df839a167246ec1cd0a8a166246dc4550c66236629f88b291af03cc06b48d58156234e34987050ce923462198396919f18d431b854310b5233621e863691970b5c3db48c986d60eea463c1e5000d1a76338869c918b1bc437748c390b612142578301071222ec2e948c1890613fc26348bf90de1baa45ec301117707940f18006917303c402c809e8ce719cc35e83a2916f047c0988006916b01c404280068e0f07ac00346978e0e1bc434b48b38aa20cda458c5a50b4212da457c43708520cda456c3d30fdd22ae338869091530dac1da48a78b0e11d2452c0ad11471a24450c6ff0ced227e43e868e913b01b41b78396913712b4254834306051fd627187f49133073444bc26705d5225637385bc8db71bac33986db0975162e0d6858b0b12055408684a89127073417548918c1212dc2dc821c911f077410e488d821e07da445c2a1111304540fb48878206053a442c47d096d220e1e088818d22187c33886f690ff044c0fb487d8cde1ae243dc1db03f121e6212842f066d1bf637f86fc90ef0d8423a487590da1baa439c60908fa044424c84b710e31b3c437c7050db521b63828692826b0004002813490d71bac434c67310cf1b6c25b48658dde1bc4351486389322186346885f8dca1b5242ec1d903f1216e215885988760cda42bc6ff0d6521562138435066d214e218863290a30afc31a48478dd619cc423484f866a1122426c66b0d15212e37e88498dfe1bb2423c69304352116213833690871bb4420c6ff0d1120fe16082e8907b046409380069077140c0a0817690731f2c3e987cd05e20df21bfc37f0b4e0e1241bc42d087e0cda41ac2f90725) (q (ReplayFast.packedGroup 6 0x1f8432787eb08b219643f3835b08ee093403283df082e178c1f784690fbe0d9c1c086b90d9a1a3c0fc864f03b21fac3da8a458c22191a521c2ef065929063828693043928fe291818e947b060c0854a3b8b7e170409f8571098d255e2df85c112ad28e605f8a378182014c0524a35805605da476c8ed06f928ce306856f098928c6306848b0ba528be2df8a2d8a9618ca172c1bf05c928ae437867e945307e4513c89f0701100e2f6843d07360e541b58402944b09841054a23852e1faa510c061140502a60fc88a301510abe0f082af0425279623e84d91376279424c4a1f83b60a040fc49d38bd2274a50ec1d90439286e2e48392943317d410885d107310e761268065015d0e561ca85c3073901a60398069000d285e2ef85b50b7218bc33e8498942b0c244d184c509120cda509c5b3070127c62f989f0933307644cc4a118226283e0ec81fa90f70a3443d4a0d848a07fa4f1c2f113c5282e34486b3141307ec485c5bb07011a0e485868292f3178431789790701281e0898826940b182c10d4703838a06d4023467d8e061b521f1c3e313b119e637886788ce319c433e4a0383f219a634486690cee02ba500c2bf13ff01f410749fd90c207f24fdc24b0c3d26ce2ee89b30c3d036e02a80da924b2494341466d8cda1a0a4fcc8750c3d27de0a0822293eb19a4368c6d1131127ce2fe83670c3e23b41c049f18252098410649ef89f612a24f6c06313b1279e2f289e70cd21bb430f85ab0b5a1274488838293d7026c11349e98bfe1f1a4f3c5e50d661b444ef48a191421aca4f2c9070d01278e23e849693c3025c1dd49dd883a27724efc49d0b6e0e0a4eec3d505e20dfa4edc0970449276607d80ae93af0bbc1bf49d58bf620b24e9c065070527462fd83db139f138430f46af8a1a167a333c13904450cbe19786670d5d272e4e580ac939b02ac4e5c6f50cf71b3433d494d8bd612144a6466b8d161a34335866d0e021b544e4c62f0b6212624e3c3f1138b196c40f49c38512270a0cec2b7030e06724e1c1db11190d0e09b812b02ea12a42568343001e0c0a482c12b1209270604b8227137f02ec05f800b0e0d26f62418613061213f426542158c120862105c20b0b8a08524ddc4d902a926e62728156936f11744cd49b3908607da4d8c5e900ca07fa4d4c7050d79269e0f382769333178c15081f691bb0d1c28f83369187015420780d69177072c44b48b58b96183413a8277030e03cc2be86488eb304ac0ba4013802617542ee85d70bb2176c3a787650ebe1d6445a843110b61d7429f8663135218d245ac0130bb61d642ee874f0bb21d7c45a88b700e20dbc2ea839b094a230a45ac0130bb21d7c2eb87650bba1d3c2ea88b5118615144cc8762916b004c2ec875f0bb61d6445a85dd0e9e0c0445d85d70eca175421883910eba084c15f88dc9187004c2eb87650baa18ca45ac0130bb61d642ec875f0bae1d942ee874f0baa269c25785c70b9a121c46188b50735269e00985db0eb217643af85d70eca17743a785d50a8a269a4d4c2bf0ea9269e29f876310b6266633087550eaf0afc31b466f89060be427e84ac89e70bfc19b41378be204ac18084ac802704dc268866f0eba004c3ab84f30ec613843b084ed0ebe120c46d876709f21d2c32b87550c9e07343b285eb0a8a16642b4894d90aa18ca46dc56f0c1a1314185864b88b2190a18cc0950771004e337875d026e13444cc83ef07f6004c3b286590c9e19743b187670eaa0d6c18c831d0ec20c3c27184d50e961d7c0e6897b11f6167c2a383370146011c0148051064e0bf401f40a388aa11d432382eb05d2103c2e5861104c20b4407b827d014600140c7431d8ade18342ce899b08ba192a18cc66f0eba26641f780130eca19643b1864f0ece25342b589a7061d004e09b866f0eba26641f784d10026253418e8319061e12244d489ab0ec6139c3af85eb0a7e129a009c1370cde1d7442a88db0ece194c32b87630eaa004c3af89338bd61514319401386b6215426884ef09aa1d2c3b08933039a16742cf85710a960cdc23a8457008e00a4028803f002a004c19384c102e5236e09b88db0ebe139c26a87630ec226b62b789a78c1a191246dc1370cde1d742f5863311b615143b184db0ec2269c3234999826e19bc3ae89990ec6139c26d875f0ec2269c32c86530eca1d9c2f589ad135f15d43224999933204dc337875d09a20d6c4d789b30eaa197432b87650ece26c44dac56b135526ce26881cd13361d2c271847708f21d8422e87670c9e1d9442a853b0ad2165a4d7c4d10b3a167c28d89b50ec20c3c26a875f0a8e0cdc2298476933304dc337875d09a225344cc876109b6138c26a87630e961d7c1ad832305ea0cdc4d781cd0b3e15143b2864f0ece115423b49af8eaa11e432e88550ec926664a681370cde1d7426889af06b60c8c4da859706860cdc4d987670c1a26624dac56f0ece26ce32787651363215423c49af8cde1d7409b84d10ec6139c3af8483134e131426581a90afe19643b285eb135b215446d8472929b04dc337875d09a225341ad876309ce136c3af8761090626a426289a78c1a269a4a6c13709a226b43b084db09c613543b1874b0ebe14e42cf8597039a15ac4a68754935b04dc26884891352131430687670ca6193c3b18765135714ec2cb49a98ad215d43b189a78ca6) (ReplayFast.packedGroup 6 0x29d40ec8a7294eb0a842f1888d14ca14e4324846b08ba266c2cd4a738542178c3b68751138622343d981d7055609dc17480c91335222e15084170bc6222c2da862f0a5229ca445c2a10bc622344458a650ef614e4539ca430b2d29c63b987b714df07644464a6994d21edc2ff861f078e1fbc536c60f0c9525d62f1856b12ea1a1c34487050dfe1a4c3768a690f6e29ae2ff8a1c94d30f6c4e8861f0bfe1f024bac2a10bc629a403381ff03f2043c4ba4a698542178c532810f138622344cc87b303ae1d44155827701a2299e21b833694cb22bc3a549b789a21d0c4db856f14c61fd63fa84f909c21df2531c56b14c51d0e268872f09f2138c39c874306b60c72531c35b07f6230c23b859f081629161a383368feb1fd43b949b7936e290e2358648936f13442ce89299336247e22e864891870fec4db84768dab066c051815305421dc43da810f049617fc0ec86590fce290c4d984ef09f2138c3f187db0fca0d6c306856f0daa190c1a38539109f102c19b46d589a2138c2cb856f0fc9066e0a980a3109e066c3b886110bc6191c322845908161f7c0b983c70496105c2b5856f066e1f9421b84e30eaa019c4f9419b83220de431481f304ba0b9c17586110c8e1914235846908ba068c0cd804b018202fc072805305a21b54461808b03ce09f4001818e909f18440518153148e1cbc323824b082e178c22c840b0e7a0f1c32c87450c8a15bc2b58743066e138c21b89f300ce1cb2051c153148e178c0518611109e1cdc12d864708ba242617588e783962422427c25f109e22ec17581b9148a11ac234819a909f097c308884f0bfa17ec3ef87e507e2116404b814107721744113484f909e247c12f841711ce11a4522491f84be184400f8707044a088c047891e91cf184406080bf00be025c3ef836707021ac438286bd07461134323484f84be0f041ed83c70fb61f7c015849f812e02fa051c0a302a6291c1bc849f125205cc235846f11ce18a40b98267109e28e602080251471213e133833d112e0d940dc802b05ce213c0604a618cb22042427c0e5109d239e45d8267067a225c1b281b90056239c52ec095008d127e0518a47093e24a632c8744893f028c0a98173112e072c0dc849f03360fec23483f106f218a44278437085224a432385f70bc6297411a8a5f8cb21f0a52ec6590fee2044414836713a20e944bdc9a90dd524a632488878aea0cda427c6490daa24a42be449f8782066e23b845d008d05ce32c87e68147054c523819b039a225c051411b804a0142051c49f039a0a841bc86290e6617fc11a81d912f61ccc0ec82350bfe07340c881f30146010c174864908ee15bc2b583c1109e167c1a383370abe191c214840f0b96183c168840104fa00a40c78887023605ca4bdc45908161cf41e3884f0b3e167446ec34711b715ac19b484f89a214244d981150e81028e0e680a30816117417580470ae625ec2cd816511ba06aa051c6490ae615ac0238477039a191c30784010a1a167c1a383370852028a24fc1cd082e178c1ad835508d6225c3998739046a1924323856f0ad6183c3a183370e7a1384214872d00ce0f6c4f9419b82a6291c150841706f2178c31487370f6a08d40ec849f0eaa019c0fc868f0d9a1ae4427835b06aa11ac3ed844907b610341c0819b06ce1f7a427c84f07820f1c46d87de909f0e041b387df07e2236a36ac333109d127e11a85ff148e1cdc0a984170bc610dc214833714ba1a24345868d0dfe1bc437286ed0e021b5424f861f14870f041ed83c70fb61f7c1ad88db88b211da24fc2a10bc6134446d87e3022a14d4276862f0fb616c41ad802b07f6290c24f48db89a215ac29c84850b2e0d6c3ed88db09c21f9252ec43708520cdc2b581d90bc62664445810d0fc6142429c84850b2e12a423585bf0c85054e32d815294b7079c1558276896312c42e084aa949f0d9c1d24153948e1f8439f8a4f0ef2092c0a9825d0f7a29660ec810f1332295e34387050d2617fc10e4153949e1de4125810f0c520de422285e305d60b9c0d682ab0fa2270c34486ff0d02054a52ac507094d293e13382eb039a112e32c881a888b112c19884448eb3008c3ac4a4787be01941268a47149e178c20b82a114a6196c32c881b14aa07e40ff81d9021e1ef4528877894ab105c327881f06f218a4344868b0d1e1bfc37886cd0dda1c0435c861f070213442d983670c5e202c294860f0c8e117c231844113360cf42cf4a538b5e16b45144a4f849a01941ef853307be019412688a48337183c1ad846f076a066c1864a4d890628ca299c2a1082e178c0fc81ff0b5e16d42dd81d9021a04540878979070214a429986b10d661c1437f86bd0dda187c32784d1149a1f0c41886110c8e113422c898510212936526846b149e1f1c3c18a5184b6224a527c6470b8e16fc30884a90f7d29362cf81cd03a206f43c1876d008e292e308895c948f105c15083df00ca093432d85e30fc2291c0fc81ff0b6a16ec0ec8115021e25e43da87e30ee214a429987e70a12193c3f586110c8e1914235845d0ae6167c0e78046948f105c15083df00ca093432d87e10bc61a24345868f0dfe1bc436686ed0e021ae41c085ad0b66187c31786590c9e134429a87e70fd61f8c52387db09c21f94524c48311b5291e1ef841700ca178c34786cd0d720e041b387df0cb6))) (q (ReplayFast.packedGroup 6 0x1b3417786b9070920e60ec82350bfe289a377c3db082e0de429485490dde187c4e884d109da25d441046ef8dde1bb437886ff0e021acc31785b30c4220e2521c2a3051a1d4a1dec3bd0dcd20b61ed81d9046a17fc2f187670546019c24a81f9104e1a2434785490dfe1b3437686b90c3e27441c284d109f220b417784410f05212e425862e9187290c461861d0fed290e30e87c291870f6c52182c10bfe08d40ec883f038e06fc0e287d510621dfc538828d115e11744618a770c8e192408688230b8e16fc306851b0a2612a2521c83f077b071c0da81c5077a20c248fc64f0cb2298c18e84170bc61ed43ed87e70fd617fc11a81d907b6247c3aa82a300ce12540fc87e30d121a3c2a486ff0d9a1bb435c861f13a20e1426884f90fca0bbc2208770923f1f9c457856b148607240db891f008d290e2b58a4312e129ee13582ec877b0aa41de8a7094c7298c051871084f30aac0de899b019209e413b85cb03da28fc3224a6386f218a438c865b0cb2298c40d495d8ade166245ac549024a12c21dec8b512b90ede1db85c9077927a62fc89e894eb0f5c1ef873e94d3044c3c84a6583b208524fac40f04ed24a62fe85ff0f75222e11a824d0e651b9e15482e8892714042b7859c863b1c64051841706f2178c314865b0cb2193c24987870f861f1c3de81c711f60d6c4b887bf12b222bc3dd87510bfa0d9c1e3806707021acc37f86ed0dce140418e46e78f82135430f862b845a0baa249c64f0cb2196c38c80a3082e178c2ff823503b2124c3cc878f0f2a222c4ac87930f1a0d9c1e386e70c561d32373c35b085222bc2b5892914ba166c268850d0a0e14a430f87690f221bb408989f489271c6437384930c520de4531c61d088921a60e382e88da3102c323449394ea08d42ff864f082e0de41ad8493104e1b4421488690ece0f0424a46d186b6071c52e84d10da121a620584768da30d6c0e381d90bc618a452e850d0a021e0c416811308fa18743b384490546153c0fb859b0d0e158c434461d838e20fa249ca75046a17fc24983c1078e1874368486781ba1122368c6d1038e0d6c4b888af03b2178c4ac84770eb6102c151806714ba0cdc0fc85010a9e1a1c407859b0e0a11f42b188668da325644064493838e0d6c4b88a7503b208d420b85e3092625644068367115e1d7c315c2a300ce28a2249c1c706b625c420b849506b62564368836709260194315840b085211dc1fd872c8c570d6c0ec82350bfe178c52e833709a2143428084370c3e29943b086eb14ee11f4382862b112925c62b5853d0b351b461ad86d112e21d6a24ac2a300ce1252368c2350bfe178c268850d0a02187c3bb880f0dda044c53b86ff0c5a1b4224ac1d9046a17fc2f181f90d121a2c34786ff0de21b3437687010d72187c1c083850b66125431746e794ea193c32c865b082e20c440d882314d21b9c2498a628dcf196432d881b0146019c03287630e8a10dc21482c1066e1b9c3ea828d14ee1dfc4788a7984ce0bb253bc1d9046a17fc4a9c4ef022626ca373c2c1030e20fc13c81b5038a254a249c36703b208d42ff85e313e60e0435886b90e0a1b34373868f03f607e4249862b0b7929d6314865906f223ec3934a71808e06d41744a69878e298e4ac8810948f187c513ca410dd523ee0e3850711f620fc2224a0b83f627563418154895702441dc4441824a120c25540a38146291c4ea84410e31271e125870e93830d9c1c0421983b208624b8c42914b915de1128223012624fa220c441082e193c3a487fb0aee22643c1457787b6193c15085e3021e092c27c85771186187c0ec81db0dda1f1c3ec86ff04ba282c173806705561d9a2bbc64f0bc617f42ff8a53102a1f1c02f89c704ba025c05d44418542105c1bc85e30c52110432d864f103e1d241fd835b08ee1134205897114ba07344cd85770f06116c116825d021e20543e38367078e2664339c6730d0d25c615085e309a214342838783104e29241258a748aef07344cd878308b603d4087824b102a02ec1b383c700be289c0ff44418bee17e42fe85ff0d261d2440a87c70a020fcc2208309012e15dc12e89c1077a009c0a2897094bf092c4464a5d8b3a167c52cc34714af146c19b4a15802e022a35ec7050d7a0e924eac0a3136f1964327883088830fcc30983090336110446ec40d08160ed2349c5f913a915de1fd86130612268c0cd832b142a0cdc235835d0aee29741de419b86820cf419141538e0a1a4c53540a38146066c299815314be296432c877e918713e41ed89b28dab295c4464533846a092c3b6415382a61b540cd80a3148e105c2f189b70a660d6c4618a6303b2076c39987b307f611dc22c845d0f76266c1e389f305d2019c155875091870d6c0878a490e5e141c1fd88c308ee16742cf840b11b9298e0a986d5148e028c0cd853311160d6c2f182a1136e105c0f981f70d121bfc34086ed14c6141c534874110420fec23b85fb08b2187c1e3880c94c70d6c538859d14c609ac1754a7186b606b446181550e5d222e28089748a67178c15089b7082e14cc4458a4914e21efc53ac53514e7285c33581f694e30a842f185ff03b226644d983db0fe629a629a866a94930454087877a92eb15bc521831c911713ec52445338bc60a844db897514d21bbc37b86f10d4a1c043488a7107b614cc033888b0a22) (q (ReplayFast.packedGroup 6 0x28960948a24926b142449a4b1d84fa09d415580d6869b0d4c1a6418f834a063a046c08d15eb07bc0668276932f281457a86ac831f040c0c741cf839e265a49ec1e7044912762f28249022612742dc85b7127a07ea24ec5e50226127258dc215163312ec58bc6c70d312c5600c8304962710bc1aa8478962304140a34b0f80c20a2c2ee81f8961b09741118225028a2682585c111036214c44f24b098b760e82583c5f105f22c0c2564b0588b222a2581c5c10b9a0e62580c5790c892bfe0e382bb05d92bf629a8aa495f706a40a34af9892e16dc1be4af785760b9a57ac6c30d352bce04d837312452bc61e489c095df151c576c539066d0dd61ba81e50ba52bae0ee82d7108d2ba62db84b895cf15ac3214ae58a022b8e30a848b0286131a570c1dd04292b7e1f387ec95bb087438a4adb86e2174a56cc5ef0ead2b5e12a82e695ab141c1814ad38be62092567c1b1022213d40aa48b391662b3a568c3370a961f9a567c99110452b363d685450f510da62a68368959717f44c24ac986b611d23c8c7950a8a1e423afc7630a8a1d7a563c1db15092b162ff879a9587077c12a820c8d930ce4197442380de106603f80068813077c12a820e86d3154c411433987020ce41c1432f865e1b2421140c586d2031420c840508112b062a985eb0c752afe33880ac880b0da42028380957b019450f439d8ce20e7255dc12d04152ae616182e6956f121c0034ab589a2167a52ac2f514a92ace17a84fd094d2ac61648636893b127436c86d7115621f40fd85bb13a529a60878a68955f227c54c4aad8d8e1a32555c47d09b21262554c6b710be1272553c53f066d2a9608884989547146c2be4aa180a6028254fc0fd01f21d7254ec9a90ce92a6e029800695330f64031841d07012a5e40681110f1915fe26284cb035215fa54ac1a30af92a4e178849c9523182426c8a8f88fa12e2546c2c31517153431c44f789ee056a544c9910f292a1e2ab8543066d2a162f4806503f12a0e0f1811d04192a061dc8371066d29fe2e683b494fb04444f24a71815a234c4ba428394e21d34141875294e30a1414c878894c701040ea4a5b8c1a15d42624a53902e13bc3bc41638172058c05d468b83de1a2c19b4a4b83b208640fc8a4390821a523a4c74907ce1fea456ca43115a1ce2521c3cf07ce1cf251fca3b0e7e0f9c3f84a3b87ca0f8439c49d1876e0ee4309830c933b12142e94989804e0d7c02848358be220d24b7c0d114b518ae31586928e0b079c13a401d803a014223fc47f08891be62f884ae8dd307b413d46e58b8a17441cd44c98992171c26646e38a7a0cda004c3f300111b7e15a896e8d9b176c4e846ad8c162622352c6f90d591a1635286848d871b3436146ab8d9a1aaa363c6e50dbd1aa637286a888131c1420445bd8dd216f228cc6e30a311026363840884f31b9c13c457784be15da004c0091339277e2f289de935f18344d7496f83ce25ba348c5e90d2127ce2d08a5293db0f544f649d1878e27ca335c5df0cd5260615a898090e713644394989879226121cec3df07391b9e0e386e6833b150c0ce498789aa26224bbc5db13a125ae0f3896a91fb176c47e497583ba25da486c25b121924662ec891892a7140c51d466f8be219ba4a7c1a7147d24de00f87069217184c18484c491f7171c2df84ae915f13bc27a8822912b158c25b431185e20c4243dc6f310be128234fc7050d3d1ae622a86468aab13e430f44458e0a22520dbc1c9036e011a046c007126e060c13a405d811a0dd402e41258aaa150419b40a381460494388444183ce1e2c12e82170c2e025c4a74349804a046c0608349002200fa092c12506f218a422084450d721c6241fc3c707be1cf2396c617013a089235cc8af0d711bfe12e82a905cd1ae63148379123e1b9c5218659088a105c2f182eb045a096c43d86110da2112419e872d0dfe1f543a281db00ca07e434786cd0d720e044ac836710211bfe314837908920cf4222841714ba134437f472d87820f1c1ef847708b21cf237fca430bc61cb40328a530d67187c348c6f70dda1a9437f86910d661d0e48581f88e5b290c2f1872d0e6a1d0c033883e90f7290c327862906f2105c2f18749136e1f643c1887b07be01940ed88fb14a6254c413491f84ba0baa43dca430bc61e0c3ec87670ff6092c03383db09f220fe43d8a5311011a262b9859a888304942208689107e22be0e381b5038a22ba461c24d04961cba457c659008e193c52588308d13049422088af0cb21a243f3483980560302416c987098d1f1e2e685268de3079c15a868a8ddf079c345c18704e91a2632787eb0c222652220c659088118ae0a1800688831c64220883f0e3112562b986448883071c32d881a870b044c411412581460494388431d89da187a13cc2ab04f20ba2092ca63063a178c32c864f123e230c09287b70f861f1c3a881c70546019c37387b303b618ac1c243bd820a174a1c2c3db082e294c0fc86890dfe1bb44e8861f0f8213444ba4125882e178c2ff823503b20ef452181250faa1fdc3b1862107b6019c24a81f910461a24345868f0dfe1bc436686ed0e021ae44e8861f0c5e0e1441484d109f214a417784410efd04961de871b082e20b452183db03b208d42ff84170bc61bbc41c861f13a2004c26884f909da019c4ba81f90efa208434781250962) (ReplayFast.packedGroup 6 0x60c15a827489bf3024605882109be208a605c4d909d620a2604c77b0efe134c3be45538c6a0d1c31b42cd8bd618dc31985530599301e45181f4980b17745b881fa980701941c04c01887218da5ffc59d067e16625fec85f130d1ba60c586e897f714e42b5859a96fb0bc41ed8b7c9237246c37b4bf98a7618e25fbc56b0c912fd6129876c8d6b14d417886b497e71bdc37688ab1413215c5044ad5895e12a41a08ad497e314e42544bef868e2f9a5f6c0d104ed2fae28f827497d318d431d8be7885a2caa5f2c53b0c6912ae1b984aa97c7198432e87c312661f125abc60d09921314245891716f6051a5a4c5d908fa2d5c5524a3d84ba0892469c45907e211ca10dc8d30435047608e8b48822f07b42458117147912e626c84b897c31a7436c44b988fa18245088aad09711b8e2a786e281d303cc0744bdf883a019c1b383c314512f7628f827c9607034420a44a78be22c0c2534bcb8bda10ac3194b0f8a52153424c81150f31292e1198a4a9537170454d4aab8bce2aaa43fc23110fd28462f38a10957b09345874561848a2af22acc5590666158235ac5e10d6928262f48a0896fb17945be421984660862525c5e914952c6e3048b1a818b189c0624b418c0e2d02201c25b08052dc62d48b709537173454d4a0d84b60b9a45ec2951419023615a808c8eb317c445e43438eb20d0a486c25b12192e1e11a8b8690ff179c43f4afd8bbe2bf2508c23114212c3e0ed8b0e957b17a455e49e389ae278a5d9c50b17652ec62858bb093df120c4f749358bd624d2559c483156529562a38a5495970f1c5654a89950e2a22315c62b13d127ae30b89ea951f185c5474b6f84a62f2a5b2c50116c91e462a28b6e86d30da43c84a5b8912296a01cc0ef01d600e4066800697b7102c23246b782aa1a0c0fb438388fa17941b383c505e212e435b838297b316fc2e3889a97af1a140aa4bd5824e084213dc18704f52f4e17c839893b3150c31a43cd879a276233ec67d0c5d2f4605280be979f11f426b849883ff09f40788b1c83eb07d42d481fe89bb13745a0c9a910de2d041d24bcd8b8e16fc2544bc1849a1c4a47bc2f10705100e30a8402863f0efc18f83b888070504282840311ed1d6628587588807173c2e389f681030204201452f8a5e14c45e087ae979709343b54bc98a7e18d25e3ca990ec92436486813d03722f1c0068170978f010c017890c8e5b1cb40234bc5972200bc0ba4a9b87260e5c00c8a9a97870b1421f863897830b0c3c248c78bce045429888c685cb0b0c1724bbf849a09043cd4ba58006002c00b801902f212b40d08483029d2a3e1b9809b077d1b0e26b8a8e8b7b006418145658b3e2e942ce4519874a1b0c2de417d8aca05f428c4bbd86ee174a4fec531022a27f446346d383d6028235ac62f0e021ad43698af893c717944f14bbb86de20f42e8821097730e641cb834106092ede0b8800d02ed2ed629085d28ccf07a43334ae995d20e925d9c02305fa0c9a5cec05917392ec60118baf825605e2248c49108892eb64a7864c9757078415982769753105c31b4ba786120ca2463c47d09a6126204cc1eb0131041608288c6813302640234ba58a3616025d1c47d09a612da04cc09904492e860158178973f00a40bc4b9d81e202825cdc4890ad2133a5ccc031017d2e5e05d800b017d08be1218771045e1db2121c24304621ed25cac00f060d2e4e2108af0893b0f74278849c972305c40258174971f019c030873a93d707ac4f5495f83c2257a5c6cb23126609fc20b8a289717197c329881e956317bc55844cd8c26141418484cc920717cc08f890291e7079413188f29713043c3b64b8783b217fc4d94a298bd228a25c2c0670d9923ae1fa88ea96fb0e0c2db849696e316bc2dc8b7d0c3d08a62ff823503b20a7c5b841cb84ce072c0dc8047012608a25c1c0970c2e0fb44644b7b8c1a2dea339c3670ce52e062948b7f882e18e2492c155124a187a586c61516192c8659086ea93731bdc34289b896fb212424c4b7b8af61912582c30916092de612f8093017d2dde1cb839300be0bbc48981fe90a717b44294b75803e001a113c2270ba223e25b9c45513212dc608a89b296df13ec5b54b6d85e223f25b5c48316d317ac2534b678226128231dc43f0a9618ea5b2c5690912242a5b1c1cd04c205c25b0c5690912131a59ac5ed16692d7e2f58b22949b13ec52649678be2259a5aec3cf0db71b6c30f4b5b8c3e24940ab4b59930e2d5e424861e8d97229454244518d9611425aac10d09592d4e2dd83a496a3117c19b4b4f9352293a35bc6c70d6d22562268894941b091403080f90cd2283224ec2f109392d361b78006802f002c00b817496970dac41a4b49825a001a4f0c5cd0b8e278246ac1e90c2a050c115421991aa08625a3c341060d2d16087815a966f2cdc2534b4386d60e4a5a0c5b709692cfe24485d2967b10ac1cb4b3b85f6233a59cc59f0b2e068c2c04aab82262aaa59bc01b060521fe0ec887e966b18d429d885b0c6d2cce1b383810742215c35f4b31885a0cda597c6c30d1d13de0d884f6965b290c10e469b90fa1a6a595c53b066d292e0328a4a9223125c488837c893b019424e48e980f623a2594c6f70ce20f8a593c3a3153a02aa592c2bf13e12c8e2a28634912b225432148bd842222f450c4b2190de12e258fc5d1072d)))) (q (q (ReplayFast.packedGroup 6 0x16bc2d083e51696197c1f18c1916221d821f1cb57135a01840f985af0b421fdc1c283e296af26b43b14b4b8bda17fc2fe85fb03e617dc5a587c110423064407891709de0dac1f58647122a117c21d865f11b620a25a5c3e5010217b44a281f30b5e168452688eb0cbe0e143b18b1180c203ec6194a4d8bfa26b432f88108927317c2fe85fb010217dc2f88b4b162217fc2fe85fb0bee29341f28b5709252936609881910161ef448b86470aea2d42249c5f10bfe17f42fd865f09260dac52688290ec21514614827f0c6929362fb8483149a174c3e1876303ce1f541458c28982717c421d8b8d8aa218ca5b9c575122d2d5e2ff85fd0bf62d5c32f8b730f8220a448b8545126615ac5e5885896e70be424184fd0f22259c40888d906d610ac6224b579032202c1b58c450856319a5a5c5f10bfa17ec2fb894516232074415881306d629346044487890e174a526c495090615bc27d85d3098e245c58848eb861215bc2808b56810f07441af8a5c8103021c0408c5f0bfa1ddc22c85fb0efa1dc42fb86430ade19843bf40878102317c04385fd0fbe11642fb8646810f197404080870cc2317c4758a4c960b16b42d785eb171929362fd85fd06f225642498c4291d7317c040866112b223aa4c5c9ad105d23ae2fe85fb0bee204c40788110a0215bc1ad89ab0c862dcc5d340878cba19842fe85fb0102317c05381f30bee021c475898b1056204c4178a3f8ade29b24c5c5fb0bee262c2fe87ef1886204427c84310bda214c31b854d04fe31443c648eb8bfa17ec2fb88eb100e20ac40983f5160923ae2fd85f7131617f43fe8811086223aa043c087092611644c5882b105e15bc324498b88b2190c43188030ade2012431c45907d2262a249c30b101e2934408408789260fbc51f808710c620ba51fca3f1005218e1f784311695124e3fe881107ea021e2f882f906b6141c196832309260c3c1b5845910c60e6447c800b00a6021a249c66f092600346094ba78ade14042cb408198be02043f085fb103212764d689428103020462f86630fba1dc424e87e58cb61fa224ec0650bfa1f7c2fd87e507ca16b42d585af0b422e9c3f1811309de12740fd87db0cbe1a3c34687e710fa217c2b785011806126448584170a5217043194ba78bf61f941f285ad0b5e2e9c13f8a850d1e21f44e982ef18d12e9e2f5848f0cbe256c31a4a3f8ffa20141848a4c873b0e7435d4081810228fc3f4865b0fc128fe0408a338cc6197440e48bd8a0228ca21ec1e70ba50206040870e81532c0c19b4081810217ec21e4081815217b405385a1147e020456888170fc2294c08988bd0eba23345d3827f18a21e3a568c6630e3128863f3853b15a102060538a3f0bfe17f42f685f7090631ac3f087bd10160dac2e981e703d207ac3e8800705020c0451080810eb931ae24185ff0bfa17b42fb86630fbe1ed41b585d303d207ac003830118d31e44632c65f0fcd248e27c84f50fed02a605487710cc61de2054c5fb015210f63f2821f8cc62062054c5ff18be31941f5836b0bda16bc2fb85a10612248c454845f18ce31a410f8663102e044c48a843d153e1d7403082950151087e2f685f70fc61ed4089891508760cdc2ba8489099e087c2e94c69935a22ba633c30906d6311427e843b14b60cda632c5fd18c71f7c630c66310150bce179833698bf17e43954adb96ca17ac3c8848314aa0bf419b870715b53176323864508c624b262dc5ad0b5e20944038c490ff1315e62b87fa985316bc2d08c28988317e43c188090f32043c6204c598d1a19b40ab4c578f06209c24e880898ab207c21c876698a7206430487bc98a3043c0d786b6986315bc26343dd87ba30c2510c5af0b422882627c81d0f1e0b0c31a4ba7859623323b4ca4914d21da217bc2c305ed218e21984eb86d6311217bc5ab0b5e168431a88ef0a5215344138831022613ac43181f68047008c17b8ba6982330443e2493992721fa4150878a9447288c4194c4d8dde0cda624c3dd18922a124abc5050612255a625c00f06090d0e27f83429893227c6184bc5872600641cb4b1587260e5c4978b148687120c4828343178931062d785a100ca31042d685a107ba300a623c04d009e05da451c2fb06450f8e45183e2922b16ac2d785a107260e5c02f82ef122931161f5883498871fbc3fe849d1019310644f81fa9873208c61c87f6987b16ac2d08c3c987f0bf45b54c3d8a6213ac5524a2181f2288261dc50106b60c8a61cc49d10091ade2d785a10d6d30de1cb80190e0d0da61b487970a9220ba61ac2f9072930ce05788a3914607ea5aac6ed10ae1bdc45585ad0b5e168403289d303f60bbc5aa4c3185e2274a592c1df1649287e0338a1e985f09045024c2d853e21724ccc235133130160898c049857040c0a34c2981f62882613c1df04b20842612c10f03e9276e30b89da984710e415c8638984307d420b827f0c7121ee1ed82f110f6187a4f1c90713c529961188a64983f01f43ac4bfd97fa1a32537c23114dd3076089897d1555306e3d484ef0ed5306641081130f55305e3ba80a30ed530563ba84ef1001180e17887b68487180c3d2423784861e7c11b879a9827012c016447588ea1c82608c2970f69045e09d8116981f19743b84c0d8cba1f8a605c84912310e163bf83850f59302632f882e83db1984417418383da) (q (ReplayFast.packedGroup 6 0x1a3c20b887d13a60bbc0ce863307c61fec1ee882709fe120c2a8853f095a0cdc482845306e2105406782cc87c70fbc2828309099a0c8c4d1851b05cb0d4419b41238bda124c2e781230455087e2fc85fd102a02040a081370b5a16bc2fb81e70456048c404806507be2a144f9868f082e19ec43e80ab01f21d9c15c8637033b17ac4ab882707ba1fea091c4310bda0fa41b585d309162a6a054c0a901a31a4c1d48959026d02a606880a90bfe3042054c0d113d209fc09b8081014e17dc2ff81230f6a116414a82930502190c3a887870f6615d421c8c011846170c2ab80a881a304dc04085f9014e03445118959024717f43ef829705c9034609b80810bf2029c31480d112b20b9208bc3e3052a0a043a940d184fe119c3f5829505260a043b38c550f321f6408b86df038200cc07680d1019a001c091801d033a0d5c19b4137810204dc2fd85ff043e126440187c1103201941ef825b089627cc20d841d10561d8416282e6893317fc38a85f70102050462f821f04b6088432380f51211112e13f8a0c87c71f24145875485cb17f424c87de826f087c09b85fb10321ffc04085ff0bf61f0412d83e50b5e16842f6894505ca1d843c9806101f60a7c50143a98bf617f44074137843e317c04080a70bee1e0c2ff81370f7a0504011825b13d60f8c1d489ad0896207209bc65b0bfe1e0c10f8c5f010217dc09b87c50cbe1f0c0e685030ade25745ff853b16a2190a09bc5f70102317c10f87830bfe04dc39483a984b6050411082230b8a008c1b58b730c8e117c1d48859162920860a08bb70e0d04de27f8483026e20843e289af182620a619b845f0c8d20860a0825b0e0e088a3c1c21f18be020405385f71252050412d8223044207ac05080f50c8d008e0a0836b07d62bcc1848505076a132c52d845f0916001c0118336843f087c38c477d89fe120c09b877c843f17ec4a18783043d207e33187bc8f0726b462f44998bfa17ec2fb8929101e204c0a084988efb1c1c2e946b783ce08aa2bfc2f30645126614a82810eb61f3c0f384990afd18ae27984ac8aff0ae413b4499973a08aa1f1c5f1068502062fc80810f0617f43bb895901021de42fc87830bf61df44d6865f0efd0e7655e8716870b17f438f42f78cb22012040c081070a317c2fe85fb12b2203c32c8b4a83f70dc420a4081870a020417b862b0bfa0e744ac85fd0bf616ac2d785a1101e20342bf8b4b022613bc21a86b70ffa01940fd868d10be30f424c83e30f191ade2d585af0b4217b44a288530c6e1d6c294827f00c2126443081f88c5702041c282f70bf216b42d585af0b421a4c41988270bfa044c27788150c56202462b806507be279c18483ef03f60bbc347868d187621f442f8831180630f424c841707c61e62315c4310bda0dac1f4891485ef0bdc2fe839d09fb13f44ac857f8bfa17ec2fb8929101e245c35c888689fb17ac21a8b8c873b256440942f78bfa17e42fb89e90d26205441984830bd6124c404806507be0e743b384fd0ff613e42bf82f713e61e6420b810f0d6e24cc0d888308aff09fc14f88ef0f3113f634984830bfa20544f485f707de2b6c27e89bd06122bcc2bf862b0a7e30fa249c43106d60fa42e98c3716850e761628c00870b16b42d7849300ca0f7c41083850cb61d7421082a314510e1624983df00ca17ec04085ad0b5616bc2d0881f073a0e1440c881d102e294c08989ad03f6206c347868d10fa217c6018c3d0932105c3c783e38a520b0c31c43858bf6124c410839d1052207c1c2865f07c520a603281f30b5a16bc2d08c1910521d821c2c39d103e2084249806503e616b42d785a1149a23ac32f838516ae20a655781fa873b207c24983df00ca17fc2fe85fb0bee0e7440c880b0f7a20742f589170c8e15d422f83370aa6154413f8633082e27ca1cec81f1042124c1ce882907be197c4c580650b5a16845828b570fee2a6445089ec873b124c414882109260f7c2d685a1090613f44e2801301f60e7454c49c58b5a16843768b5510ae17ac5e3481f9042124c1ef80650bf216b42d785a1103e20cc3b3841d153228a435d827f115630cc50381fa904320844e285fb162127162fc89c490432e040408493161e2cc4410837916fe197c4d68c3897032cc424983df00ca02042d685ab0b5e168440e881714a60b140898b8090430f7c03285fb03e616b42d585af0b4220ac4108c19058a18645c04b7f961e2dfc5988b0f09260f7c032808103e616b42d585af0b420b1432f8619169623ac4118385170307ec347868d10fa217c6018b8109312cc60408b8b166220725c5cb0f092602045c5882987be01942fd882b160a197c4144b8b96622dfe4d68c0896630b142f586350c6e154c29f8b30961f124c1ef8065010217e42d685ab0b5e168441982c51866209c08984ef03f62e2c347868d106221f442f8b0f16fe300a619c4930bf20de42f58c330ff618dc4778417188130ce34985f90bfa20544f485f715b62e2c4184c2989f213bc3f947ff985220aa249cc5f0bf6124c3ff8803135a197c4024c298cb620625a5c5fd135a2042588c65b1695124e2498c5f0bf62c445a5c819135a112a588c65b0927317c24987290bf602042d585af0b4217b44a28b1110321d7440b8a5300c2044c4d681fb10361a3442f8c3d093214a46274b11810217b44a285fb03e6) (ReplayFast.packedGroup 6 0x2002407c02b05f2142c1944803945612ea3ffc2b70f091f961af832a8fc3060c003441388260dda3c9c5db0bba1e8a3bec131023e1df23c1c5f50262047c17c877d9242001a365c2850d951d9e23e84d915f91d8617c850706451d562f88bd282070adc0f381028e8721bc574473f8bae1764412472d8bae17743d746f9927e088236bc5f513fd1b4e31a86370aa62f9c40d46198bd2210442b874282071864115810304e91b2e08b879c8d270a543a64619845609d40d281488b5f107403389c08b4326a4565450596ea02da27ec6eb135212f6527871e893b193c3d744998e56193c39443ed8682090a1eac65b0f5d0e1632d872885030a0438942438f221514181801b13dd089e0068030843f227c0fa41418bea08440938bb88103008c12187b08047008c2fd8724804712f40118c5f0bee087c0a0838508b2141404b825f07e2089a011c5ff0e2a317c040802307aa12744d6809709fe1dfc32f8778843f1c3c040cc5f0bfa087c04089ad12b204de53088128103317c10f85ff004617dc0408929026e1cca040c081043e317c27e824b0bfa008c2d785a1135a2564408873d101a09740688113157209fc0fb84990f19087e2ff83ed043e1ef4249c65b0f89087e2fe83ed0d26008c30c808118be07cc2fb825d012e0f7451e88d5044207ac0a282e705d6124c32380b708c61c0c10f82d08d27202c32d88128c331cfc32d8746897b17fc38a43ed98be17fc011861907aa12741f687bd0cbe26b43e143ed98be02045bd824b02a207cc2d785f70b4209744d6891701a20b0c16282eb035a07540258097147a088405b80bf0b9e17140f584bd00be0fb4505808b021a29a4325c019095912762fe8b4b0cbe202a220c0d10e290f5639f89ad0cbe1d121dcc2c311dd0d0e13f85eb11de18d431b853f0f0e20dc14f875081a309741734035806a03ba040c02301020e1406883f10e15034638c849d18bd020662f85ff0bfa17dc282808106861f7c3da8097147e1f9c06886590fd1034622c86430aea03421a1c3430102317c1c28a3f03d90d0e040850518be17dc1c2813788b2190c2ba885511a5034622c88d3086a2a02040c64b0fc21f941a1864b0fc6044c27787e10bfe1ed42fe87df0a0a092c62f8081026e0bbc06887dd05e211043ed40d186d617b41cc807b00da001c3838a3081030d0c32587e3022613bc3f085fd0fbe14141258c5f0bee09fc1dc87dd0d261f6c04086d710fa034432f84170fce18e42b783d514411a4e32587e10a0a17f43ef85ff0f6a317c220c30913c222f463243b984fe17f43ef85ff0f6a025c2fb836b0bda25441dc89150eaa045c22f843b053e313422043438c961f843f283850c961f8462f848f0bd6197c3f3895b0ade0d0a325c6630e410c062f883008a0b008c38544ff84be050411043018602233a278c141039512664308c3c89270bac323804b12e5112e0e8859e825f0c0409786f8862b0d3c18a440387320f8e0078bb887bb025c49e43d588be190a1a1c48309f61e4448585970b3224bc027836285cb0fb44a842cd809e166210fc073000d05ce2b1844d0c9104de2d585af0b4225fa091c027008d03462d685a105e20f541be40818b5616842788a92804709342fb81370246008c4c683a88047029c04081370046048c4ac85f701a224a2091c5fd004604dc04085f9014e17dc4f48693102a05040b9880907d20dac09188330cb220c42818b61043e2c4c2298336843f100c281825b0282274404e88e710762edc017804d08ed048e2fc8173101227a4091869282e717e4040802313d21a4c05385fd102a100c2258173104e1fec2d685af189105ce12d814113d6100c27f8343120a24345c885c50e5903460a0825b0c8e0884111845d0da5008e01180d0815314fc3194023815204dc04085ad0b5e17dc01189e902e617fc49487b907be2a14347887d13a60bbc10f87bf07ba1edc1f785050612268c52d82e50645087e01181730bfe1ee41ef80a900ca27cc20b8be30f6905ce01189e9026e17fc49487b510c6033e32e87c4804702a409b80810b5a16bc2fb8141019e087c2fe8023059a1f743ef87e9150a116434783e310fa1f6c1ee87e302e62302166c0810282126416641ed8cba07b2166c5f7010204dc166845907c6230432e8c5a88370f7c56f40238bfa087c06781370102008c2e184930fbe1fa422c83e90835124e10f80cf0926126632e8498899b0f9c38d44998ade07b2249c5f70102087c0a080cf00461704249864b026d124e2fe80810bee204c249856f14c1124e41684ce804717f410f80cf015204dc04080230fbe1fa422c83e906d6106e47c841b02e715bc0b9441b8bfa1f7c0a085f70836140c0b94023810217dc16680230cba04dc22c83e90b5e16843fc83e7092607e4347867b015603e43b2843308e5124e1b583e900be0184468876488370fa42638ae3091221e454d42cd8bfa1974409421f819e17e43f5865d1065033e05481370bee033c166821f08b2190c2b7841b00ca0f7c2d786ca88371f74330880487c70fbc282830914fe132a10fc5fd043d0b362fe813710c6087e3ef89ad033b198440841238bf217f440a8137010217dc21885ed07d20dac2498bc50efa122c0038af31629033e2fc85fd102a1fac0408141015204dc0f985ad0b5e17dc10f8123101201941ef8a8513e6))) (q (q (ReplayFast.packedGroup 6 0x18ca1c9c3c912ba1d3c03184230cee19ec42b86f512da187c330841709aa2b3431942db8792191c22686ad0d8a19c4211874f12ba1714330839281fb104c07e82da8afb191431b86d110890b6e30885fd07920d9c323844d130a0b6c4d48b270dd6018c00940fd882618442f782c9180203f44a14413882615f42e5881f05a61f4433086b88fa30de429585ef0566243235cc5ef05922ac431a86b917de1f5235ccab10bde0b2431a8beb106d15f6323864511de207c169852b8cc61f42209c6610825069e29181a70af9104e35c854f0bde229c1698413084e18dc159871688270b4c2e585ef0a561f5415982750aa618d428f84128a57153c4d7852b128a0cdc2268bf6914f17bc3a887c300c626bc11c842708aa18cc453864884731f0c11c8649066e14ec319841708d61b3426889b4935f10d451746b98a9e17bc32386450d72113447789450cc208e24a2c3c905a61ab43a9893f0d8908e63e1856b047123be2f781e117560acc13a84110aa6148c19b4863858e23ba422c55314ad153e2f782c918010676431808c81570f7c2a782d314a602ac3d287bb033a18442f782d90c8a15ac63187f18d7208e619b81278a9626ba07ec5ef059208e2055ca530a9e1c4c33085ef12b202ac07e8a9f0592049a055c2d314c2176c2f789590156250c33189ad0ef2049c40c82c90bf6138c3ae863b928a187a209c8d9150e156a11cc63b0c6e191436888da824f25643078845103502ae0ef85ef12b2183c11c841304ae199c04e809b000e049c108805f015619ec37a89430cc626f440c89770fe129864ac881e94af295c31a481d8eca10dc40e454f8cc2153a529c65d0e51153e39387170cba29842a78a5294c3204c3d287cf0bde0acc0f086370aa618d44fa8b2a94a7294c52dc6630f4d294e331860f103a17bc15988458c8e19142a9845f11b5153e4ac88130f4a204429587ce86b3211431a41c986b207242a74a4f87920e7c25e8a9d0159293634389a90d5928c60db859a9143228457844d989b21d9c0888bd70db124b632b872a91af191c322845d1259062e0e78a308313104446b40358312062c19b8047086e00d2431c07f10c524d6136820a8d6f078413f8277126a0e7c5ce81e104ea1e1c30886b7138a1912525c00700fe270251fc5f311350dde5f68af50c8a09d41bb894f0212174a4e2c523031d1f8603f87e0926b1e643c789590f191e5e277872280731f1401c87968f131f543a9879d138a26c43c4810d022a24d43e94a3180520142143c2870e2d284e50987ac94572cdc2544a23878e0f6c3f74a21884e24ca502c2f51409284e3a789c50f0921164228636941714342ce43938f5a0e4c3a74a0997f22642364c7850d922a2a1c9c2b918462fb42a5833708722fe2179c2f30725281e17c832906460134016800d00162c1a334c66903e928162a384b093ff21b44d489fe8a9f153c2cf49ff96a628124fbc48517e127162a689c493e701e4098821092c7138426a87f28827095c4b9405580aa001a11cc25712c5086e11c821b0845016e02d841293df048c19249e985961c424e9c5eb0bde1ea208bc1170e9d1d3615c82b70e9921e6304887890f713b443d48858bf627a2295c5ef13a505f6295817c8b5f182444243c3878616ba2bbc6110aed1b2e16c86ca87bb185c1ee45a3867a0cfc31c42b18b460ac24f6c5e716ed14663038518828317d40a0487b8bb221ea4f5c5ed162927a626c8b4891d717c447549b38bce307226ec60709b905f6312817c825704ac5d242198046086215ac023136507be15a81ee910b136444245af8bd216ba121c5eb048513c630a84f092ff182c52543838c0e0e0a4b6c5db12fd2536303894c92c3079c4b6492187f22cea361c6070d851b2e06e86ca87bb09741ee443d8c2210f2482c46712091ffe2f989608d6f184435b46ef8c2224f21b4c48f06d10c161a28304834b069461546c985661ffa211c0f9124104860908710856316cc36440398eca0ac40f081830dde108c5f68a670071279e2148b0293c307645424557886a155c31c49d38566274631a86370aa6211629d8844938b10e4165863892bb10e44a544238eca01bc4ae412d830604b201cc183007104b6211812c9007200c0ac412d855e04b400381ef819a03ac214843703dd270619b843701dd26f628681cf137a04f40b849bd8a1a073c5cf8046935f10d43194237860e0c92117c22f046e1daa4d1c5c70a4d093e127870e929b0d9c1e283a0926b15144a689348707135c1c1498b88fa1364552497f86ce0f1c1c049738c2a27da4b0c11f12c1257620c876492b71f1412b878092af09443a349518a92167a0adc4f902b5251637b893f81f219c4490c06301551b2636483d8922f14940c7491583c209d21ecc5a3142502be1ec80ae87db24cc1f68790921b18dc2a989f5088524264208a08920b0f9453a873a91d70be43be866e8a3311f428c406b83ca01ac10848d38bda0db459e48d18bea2eea0a0c21102520502467c86d12e9128626a88848937126c2d284a09183179c5b348bd8036001a279c42b09e5221e1658a8a876f01e455d427b812a0eda0f7c1ef019a09ec19b487989c612ea431c12d04252166033885c860b005418244cb8996131407f8afa90ab25dc1788c0a90a72ee400d8398907704540fa46a98d521bca416c5db0bb2) (ReplayFast.packedGroup 6 0x9fc019405b803a03f413f85ef1802198c33086d280672fa431b401d803a1ca407e829d0e19007600e80330e5100d630f8875185d00ce14380fc803b00d40f982d9014e007413780fd04fe016c0f386ef04ee07045ce401d946603f401a82d9127209fc02d81e70de21b7c5f6808d066e00cc00e405b806a0b6407e8c1100ca0f7c05582dd043100d601a8712807311544f34035946600d42e280fd04fe033401c818303de016c3788bed1302292a02dc0fd04fe07bc0c182d9014e106408e89348073033423380350be616fc2e285db07be03f413f8657014e016c10b86b702120a6c22c8781104a0b2c0d785fd007104262df8646819b00d4066810901fa09fc2e2895f04ea2fb4064817f030e03f413f804700662702084c1ef0fc1033601a85bf01fa09fc053805b04ae1bbc4b08af50cce028422c85bf0b8a2eb413a405b806a19740e082da806b1c4c51980fd04fe033409681e101fa09fc16c80a7006a17dc3078611065e09b41bb820e806b03f41bc80a70212078413f82d9041e09b4382896117da00d44a7864d08b2016a084c0fd03c209fc1bc807f00de001c4ac827517da04245de40cd83c203f413f82c90726033421b84290792084c57a883c879309fc03f806f01be001c3748336872703f413f812c819b03f40f0827f0726084c41e80cd01d50e4e07e860f065e17dc1bbc05f149d0cbe409829b0f190b2607e898d03c209fc1bc812d04fe0dda0f6ca87151214ec3ca40fd8cae1cac12880fd004601943e840fd81fa0cbc16485ef03d90cbe07e865d065e0e4c2df892a872720ac2f787aa865f0cbc33d85fd07be10f407e85d509aa0d6627e861e865f03f432e82de863f1ca42f7871285b70b2c2df87290bde1e6c055864705b611343ce81dd132d0b7e4e98ad30f5d0b2e3d285ef10250b2633087ac85631f142f587be84e322fc30f421b91420f32093c0630bc22e4a07ec25101fa0f7c158812707be250c10d89ad04e1086e0938943135a086a138c0fd1466176c03182710d421a8c3318857118a20642fd861f09a2138c26a8779102e24cc1658417025218643d3427181fa28cc2ed80f901560b7c33188190bf60b242fd81ad0c2203f451980dd00c603e431984170bb60de413886d11016110c366833d15690b2e49985450962105c4eb421b81fa049c51983df01f202ac16f81ad0cc6250c62988190436176c164c545065e205a10dc5db01ba018c07c83790c66105c138821b101509c630786d108860cf42cf84d1114d049e33081270e4d086e4b6893f0d75049e4d680fd0436294c4ac81270bb60f7c07c80ab075209c41b082cb066e109c41442b18d4619e421142718c22235a11cc3bf063e0c3210dc66101fa018c05583df12b224a416482390f86251440887ad0436108c0ee86770faa215c1598ba912d908e607e8929059208e413887bb056226b43e042b1824e176c1ef80fd00c603e405582b1066e28843df832f89aa18ea158c5db0a760b2c319835b082e1edc27086cc84e324a41ef80fd015609c40ee82b10f9d0b2e2b5853b136a166c26881ad0c3e219416f423981fa03e449482c907be018c16587bb0472109c51086370f7e0adc15987870f3604543344239824e08e2165c9ad024e09c40ec82cb05660d62165c5db0f4a0e4c3d5427187be09c407e42c98cba0f7c05588130f8a0ac6211854f0ce909c6055821a81fb0944386866104e21ef43088a5301fa10b4331881b103e191207ec27107be0b242f480650046294c314894b0a5615840ed86870d1e210443e86ed01fa198c30f881b0562202c499836711fa124440b40fd84e20f7c1648a53129614ac2b0868f10fa1a1c34f81db0c66019431480ab0cc6206c15883c90a7609cc19b80c301f909c633082710592019452983df00261bdc34888ab082e26c42b086370c661d4c3a681150ebd09c63308a5318020b2c4ae84390f7a0b2405587890d0e1a3c43e869f12ba119c2f48065004618a44ac87f10faa20440ed83df12da0d9c19c82b1088a09c41398517080e0cba158c6250c4e0ac23f8c4390c6614ec30887f09053115443b478983e626c42b087d50f1224cc3b447bd8cc21ef2301c6030f7d1ef6164806514a602ac4ad88ef07be250c1e487bd082e10b449782b9064e28a4414836718c120a63078995066d1ef605582d91052198c631897f0f7920a63078633079214ec414495b8ea22784421801291df0de405384390c6625644a283c90a760cdc22a88ee928b1f0c4bf8810864f07640ed87b285931c4c19382c90cc61d72164c32714a60b24558842d0cc224be2a986350cc60cdc29d881a91672364459853b1045153e30589fe864f294c2a7870c805300a419341ef80de07ba48bc5470a0e165a486c971066d23be564840108e5211e0ee8846914f273430f48378bb613b430f884916f902ae055892c903f15ac1e48336848b24bc2a88b6a815702ac032824500461f46527867a8d8b045435ccb7105690596112822b02ca09ba33dc71f087b198c142441383b2280a142c9590e4107064ac8a32803b0d5c0e0801c8157094405541fb80c61074366419d850a1c32057c671015d03f622f81fa80731f1406e8277173a08944ad84ef124a044401c405b83be184413a827701fa2e7402d822b122e10f207ec1e1033902ae0558a5301fa1c4a1e4c54b087e)) (q (ReplayFast.packedGroup 6 0x1c821abc3570e410d861b0872086bb0d74390435b86b61c82235c46b0e41116e22d872088bb1174390445788ae1c8222ac4550e41116622c872086ab0d54390442f885e1c8221bc4370e4110d621a872086a30d44390443388661c8221cc4390e4111a6234872087ef0fdc390443188621c821fac3f50e4122262b489aa910f0ab443bc1cd14f121c60e682e88d531aa430f486590fe2ab42d748618976214658b821c894f129c4bd878a90430734410484d87ce273a28bc507109a259a253c3cf07410ca612682470e6d002e28382f90a2e0ca450384a70016213617c83f911fd21264558abc907b06a40a7483b8a1a2e821ecc6fd10ae0a9421083d89057077c12a8210827705241114119823204ec2818b62896312c4324858b05d5108e12d81cd0845125624a804690530a8429a82c89043099c51a481f8906174a40dc09308311c1621086b4871f0e3c10840fd81fa01c4382481984b2077c4f94817878e2492407c56f0c85202e28184c885e717b442d82f28feb12242b485268fe3140c0e6853b0ad216623f2c1db051607da3f0c6f711561bb461089088fa325ec3c247c1853e20ea054c5eb01511ef62f58bc88f5706c45a247a7812608823a1c9a90e851e5603c88f3000d15660c885588f2317b41318a008f1f0dac30985d28f1b06840a3478b879e273a3c4c23f022221ea3c3c707012e09745cb4231846221723c2c5db07be187a3bcc29f1849059614481db021e13e40b243eb87d60ed23afc2b30c6d1d764cd82e8805314341af80288e4b0afc13082ec8e0310842f0806705461c940fe868f109a21f438083d987b218ba392c5b50b7625e2259c4b315290a1e2598286834f12cc0d3442388461c9207ec0fd0e4907260e487248e9f12cc5514239896608e2122c2450e491d364d287248e0b23ac39243ed87da1c92081c4b30205132e26587248487090c39246f1967e1c92278c4f10e490ea625983a889ff13fc39246ef974e1c9226fc4b309bd1ba65cd87248dbf12cc59c46d392161c92368c8d50e491b2e5b287248d931e4439246c5935a1c9235bcb0d0e491a8e55987248d432b94392469392a61c92345c4b30fe905160a28724827f04fc39244c189821c9225fc4bf0e4904ee09d87248287050c392430986121c922b8c5710e4915ee2bd87248aeb15d439245698ad21c92245c48b0e49130e26187248c1b183439246138c261c92281c5030e49144625985108c2b185439245018a021c920a6c4b3029905262598148829f12cc0a744cf899e1c92264c4c90e49131e2638724898b1314392456f8ade1c92244c4890e49120e2418724861f12cc1874581896616020a5c4b30295143e259850e861b12cc18644fb89f61c92289c4b30a250b260ec8235059204545fe467d85922184463467b8bde214233cc5390b2d19be08782b48cd70734284859e8cd3043c2718b868ccf0ba417381bf04d51936133863b855a0b9a2f1c5350bc619ac50b888c8c4f0a8c210861887e700ac1f94159835a05622b2c2c313b115861fc880e8aaf0b0c560449f855a17ac31b43f387e6127a0f6c42b03d914ae00f8bae8a2f141c4b344fd8bb213bc10c44b18b8e191a248c04100962f420f7c5d903dd10f612c81df011e08920b9c5fb09c205ca1a2c9070dfa2722183c015068a0c1a211c503104225ca1b9c37301220eea203c5df080e1d9a20ccb971731101e29a867c87cb290c42e43cd8d8621c45e743c98006047c56a43a7976a19121c9c5bf14350dde2ee85d90f510cbe01185fd0f490c7646385dd10c2095a16ec4e70d890b6e03083cc8593179c44442af90de2a4214ec4ef0c3d0a662728158852b1a7410e42878096010c1af856485072aa45b6417393522d040b983a68503179c48981fc84df0434157811684db0ab431a425783b6045414481f684a3212424d421987ca187a0f7c3e7063907263068c308383193c3f4419d8c6e18d42a9842b154d062619883350ab5061e19883350abd060e1e7861e82ff13b40b2c24d07ce0ad2096c50912a104761d3897b0c3d045e3f1878b02221dc2084c2d315c103f645b866e81f3141c3f240cd83be095411140af943a1c4a055c69d15b902361e9871e80b7007438e40598a8e167a019c06110b9007632b872b04a203f416c803300b200743658116803b03f401980590506007413f85ef120203f40ce86610fa9016601980fd00b60a0438b403983ba30ba019c039011a03f413f82d9014e00cc06680590cc202aa02cc96b03ce09dc3088647082203cc0c480470d1601640b281c8811b00cc04680f90e19023604680fd006600e4057829514b502be009875d0e9e1bdc03280ae81571eb414a8762811b198400e80fd006600e404683df0156047414a81090ea1047607e827f003a00cc066811d0aae023431487ad05b61b24536842711b5047631b8635084e2a1a084ca1300ca0862066c08d0d261e12046c29905261d3a01cc039003a17bc01980fd04fe02344808942811b03f4331875d05321e3a01cc01d0bde00cc07e827f0c6e18d4213866104fe07b414c89d10ec500ce00e80fd00b6198c330808d006617042e1803910361534443843f085a0cdc0c3856b0a4d00e66118039150d00ce13f8c010066206a046c08d0066170c066878f05261e9a066c27f0872308c01c8a08811b1eb414987948067) (ReplayFast.packedGroup 6 0x10ac1b689ea880b0fdc05d418b86be062a1fec3e911910f0e22b8474827b179c09e43a188aa109c23a41c98616133a09cc4d109c6072445740e3804a0144060813901c611e219cc339080a1a94228438380560fec4ec43498e3e025c12f89db06920fc44df43498cc601a438c416194c6152c29d897311ad057637585fb0e8501a62bb806904be0574175413d83b6159a09cc34908f101ce1fb80c080d3058403980690272194c408413982c204f412f8139017e19541f8416187421caa039c25f112501a609e825f027202dc05f8577074201cc278806900f60fdc0b041cb8ca61caa0b0c05f05d608940e6816103960f0c55483c30e3a0e0c1f9c6530ff50f0e3fb88050706208a0e5c5bf0b8e072a09cc57704be057c175407b80560fec05f406989e2181c09e857702720e8412f83f307fa00ac05f80b707820fe417581cd10622a7c40283670ca220bc034895b0c9a1d8c3d687d500f60f0a1fec39f088a04f42bb825f11760bac37c815f07fa2de2222c601027b15dc09e84448c0315dc09c825f05d6057c47480b68aef097c55187a711cd111604988bb008d0fce1d08583154d0e8603988bb0aed072e3258bd880f7188c0ed86b107421112039c25f05d6172c03988e7039a1c9c323865f08b901ce473893704be024c05b805f16f2172c0e58161037e07340f381df0b8a075c2e784f10e0e01ec0398019095a249c3cc860107e51e6641887b10fb2209c3cc8567851227f21f9c1df0e26077c49381bf039a079c0eb84f105b2159c3ea88f1100a1d8c41186230512045423e81fd0d0e1a3c222887d06ce20441f983f113ba1fda2b3c72309e2159c5d186dd120e231c3884aaf9062193c4174aad8ca626dc4194aa98ca6209a278c4f115452a9e32f865510612a8e12f82ea953f175c2ec85dd105e208c59287ac94270fa41b5860f142522d62f688b4953b0d740234a9b90da2992359c5dd0046087c26886b29533043c27c82b4952b11d4239835b08012a4e1fa835b08f1234e1fb88d295170fdc218889c90730fec41c4a8986b6165a543c2ad0c6e09b44fa88b2802303ac00880ec8ed30ab45af88690ed12a16470873704c21cba541c6eb150321b44d48b090439113e0f08790874326a422785b70741221e398876b110e1e7a3bfc7710efe274c3bd48f585660afc3e445618f461cc43b587a10ac21ea2443c8870f5920f64a0883c876f23d41db8a83000d29fe1ad85e294f31a443c249bd857e18d456c85530a7e26f253ac1a1029d29b6286835b0659256e2f7895a94cf215c4838af88377078c1084175825217cc1328003003e14ac40c81750376053a365c5f304ca1b2a531c5ed086218ca530c355066d296e08a8b8690d71384435878a94af274439d480f8a8a203a514c3ef1451293e20b847494970a9c56b4a3586b628cc3fe480f8be60acc31a468188aa203a0aac68102a9244e489899a9467116c23b4a2986b6116423b49a3833e268c5804a218a1a073452e4a1d91b60cda50dc473067a11da50cc4350c65285e13082e688930d0422446af83861aba509c45907692826163863494070fbc2384a018c3e1bac4ffc86d10de22424f9c3cb0ff9279e229847093c3201431a86370aa614ec4de49d986b60caa4e9c5f313a5275e1b0847693a70afc59148d58a1a23524e8c3d30ff9273e21389cd886a0cda4e4c5eb07d9270644489bd884e0cda427c84f08ed206e020881a935f09743c389da935b01f413180ba83ef076408982a3165a07da4d5c621080d0f8e03e85f504c6214c06083e314310c261ad850107de0c2448584790656066c5ca462b8be227dc315483586da109441a49a58a0e267617c84eb131e25ea2bfc64f0e550fae1b5861306120fac280857e932f1f8430f498d83be18542e946798ad219e24c0c42515d9203e306880e92ff183c4ce45658c6e159442d497b885e25e6212833692e7115419b44a9982610c4054c0a9066d0e061b383c50701087e2f58b6909520bbc086821f06fd246e032891b0f0925c61e387a492d703fc0a4496185ae1e6c12e822292bf0d5423c475383ee07d40ed875292bb0904366495b857e2b0a4acc5f912a708fc4fc8951847e25d23a8c7511297019c3dc47538f9a019c3a94945808a298a4a1c6570e3124fe19389398a660ad249ac06304a62ca43c2492f86ba0c92495c01d0e15211e423861e922f21bc375878492271174324490b86120fbc191490988ee11744cd46cb825201aa2bfc35b07ea114c18486cb0afd24061ad807d04c602ec23c80f5084a23fe4cd8a5c91df0d54217847081fb0fd407e48eb8c1e116457342f385e614ec31948db886a18e246bc43108e20d6c2a2858713d6172432148d586b6167a45fc4590c8522d621886368bc70fec23c43d1821e178a0b9c3d102e5104e1198412894f181c25343458bbe0d1216ec53105b90bce1fa82f2914f181c1d0478b8c0e1e2a16dc23305b5062e020818a9043143441043f384ba0fca12bc5e704ad0d4e1a98916914308cc4f047218a1222d2233c6290e590ff623383fc87ff119c1ff444788ce111a221c46708850d8e233836288ef11dc390447388e61c82238c4710e4111e623c872088a7114c390442988521c82213c4270e411096212872087d30fa439043f187e21c821f7c3ef0e410fee1fd872088db11b4390446f88de))))) (q (q (q (ReplayFast.packedGroup 6 0x9e63eb87910f3902f63f189410fa502be1b586550cbe02ac30d865b0cc60f0400984e30bfe12ec37086dd0d3a241c395860f11f2118c22f83bb061a02bc3f18825104622cc2f682e518ba266c4ac863512422624161803e815f08fc2ff80bd015d072e0ec8adc817b11f418684e30bea01f41cc82ef0636246424b80bd022214a41318711137e1fa2055ca09015506ce13f82c3111a1c42055c4e3047e17fc179861e815306cc3ca87e68027138c11f85ff042e1c2c0548013141208642d488b101561b820d9c9d30e3102a6271823f0bfe0f4c1468891116227e2009c0130e16138c11f81510bfe02a42eb8659141215fc3c2861f0366106c4028a290ff906ce0d98285061d06ce1e08a13115a281c40840a98e1606cc1ef82790026072c38e843107ce22b43288c1301510f9e21884eb061a284c329874883971c2c0d983df07ce09e400984e3047e17fc40987f9100e194427585f106d610bc19b81cb10c110ae37084ba8397075c4bf81ca836709e4394823f09c61c2c14b80130bfe06cc50483f38f0a1c720d9c43103660fcc32884a887e70c343f78a1307e506ce11f8299036206cc38885570e3109e600984e30e1609e411f85ff058e0bce2d4885111610b1e11f84e30bfe280214bc4e3047e17fc33f866d10de1bcc458861e84f30f9c1ef871d052e10c44998278852f17c43fc8813134a20ba13cc81109d61fda118c5450a0e0d6c2f589330b3e165c4e785210b15004e38584e3047e17fc43c86eb0f0a1c7411f84e30bfe21e437580130e1608c413c8785052e0f041f383d305e617643678687058e20444098a630a52153405c42c78b5e1b8434e823f07ce0f0416387f9105e0d6c2158433084a10bc3b2833711d620cc4ba86570fae1fa4519899b09721c4c2aec2a705d112e603084b888570f9c54987f8858f11f42ec84e3086217b4222839705de017c48c84971422044429487130e220b1c31c42f39046209440087f3101a10c42f6836b05e50c5e11f89fe852f138c11f85ff0f0a187c2d485d50e7e17641bb88b110021b8414684310d3a20343af821507d21c5c16b855d062e209a13cc23109c608fc2ff8a0904321e1427e873f06ee200433187e315b219ec21588b28463197c33084e3047e08c42ec847d0b5e2c2c138828d0e22194c13c8813050a072a13cc3df07ce0f0413c87df0fd61f6c18b87dc84f30f7c16188b50ffa0a14404423189c608fc2ff88250fc609e42b386e110de22ac3758785100210c42f6828d101a0e5c02f82970f520ddc118827f0c6d0a5e2f68756851b21bc37586e10d3a17fc1e9821d0b52187a13cc4e3047e17fc2dc886080271c2c00985d709c608fc2ff86590c9e197432d828d04e2159c1e083e707a60f7c38986dd10de1c74375857f04f20a5c3ef87e70fb6116447588ee852f15fc1e9865b0cb20a5c1428810852f241c3b38711057621a213cc27910450a36271823f0bfe16e423e8823104e289c13c401382a2085c0f9826b0026219439142798c3e21341e987f314522032009c23f04fe0a5c14682a30cb218b451686cf0dd62aac2bf80130fc61f4c13c8822945b21bc2d782e70fc5281e2838a06942b187c13886eb0b722902504c6eb10f321bc43c4271847e09c24fec2c70e2127ae20b86cc93cf114c23949dd8f7a273a4edc509145527662b184a093830f6c3488976937f17bc50449838bea1e3a2a4c5490e21256e40687a50f7629dc3bb48ef88e223bc4bc44a18bf612824acc5ed087618ca4a6c3f106d60f8a4a0c8250f520b7c0f08a868a47146c29186350b8a09d249bc43513811e562f582bf04c623cc48188b70f2a082a40ec4291039242e1ad83fb14fe13ce205847687db1b242f5893309e60fb2484c59f08ea115c4cd48f1838a0142474c29f17bd182600e874085b70b6c0308c0686c71824520404d86c6311c021804d029f25040a7481d866e10d440e48a986b62422240c45d08ed05f6240817c88e30d6c23848958f5213b43d0469783ba0b5c4c142f386b6279c17943178bda10c45a1860f08b222a418b84708c830ab445a43b195721c421d6c6970c810e0e30389a910de22544a642a9838e1c42143c43b1459074e1548710832b010407a841881f31d9c38840b990e61c4202bc5070bd60fec5af835b14c618cc2cf85970872109c21a81a3066e27dc2b58889090a11dc0ca805703a6011c1c1845b061d015e2838041050e119407c83b107660eb405f80b90ba6081402b8a1491af0d6c280890a919b0afc464c26305cd19f613f82c30cfa1c42443c2c30e2115962f685648e970aa416187d68d4b1ebc443879c8a6f0fa4454452d8a5a14dc35246a18f021ddc397874b05ca1dd2166c4e312b1072616683628287122c0a186150d420722463c7b700d21dca445c88b0e2520c6418871c915f076c54c4835889a11d2418c831058a1c62418c5ed11991f6632f87268f332a0c30f476384c601f43a1c02701810bee2fa82fb010a0e62383c47308f2117454e41f78bba17fc0fb46f988622a4a1cbc36b07d20e5a328c3f51069192e1ad84768abb0dac1f489ea82e705cc37544af890612b425784fb0ab918062e28b1e8aef0fec53642718bfe138c13885678bfe138c25b44f18bda0ab42be44518bd610e4319444587d22d0a0f6c63703da18d207ec35b07ea03f4187876086db) (q (ReplayFast.packedGroup 6 0x1cac32986570c9e1f9c3e487e90bde23d43af8be5139d015e0ee823f0026015c2718b1a80af0b4c4aa401389c617fc58c8031033a0084005801300ae02444db80af05be2ab44de8aa8815f208c3ca8aae8123098c1f88151012202ac0e8899b012a1062055c26305d5024613183f106b628cc0294057802600c40058021091e024402b894c8123004c01885d908fa09c413182d90e3a0f6c02b87fb0c9e25443fc88f505cd015e11f8013006216bc37086850122002c01083f100ae11dc1ad88cd155d02461318583159e2ab438885ef057e0eda02bc00b0042116c009803104c62334557805393360baa018c19d0e25009e05f805301810086271823f0bfe200c01086610e3200840d881ad05d21c4401382c30e51009e32c802180ae02440578021004e17fc11f84e30026054432e87e30f3e04242d785f500fa1b8434e8685111e1f241378156804f1c9c0578057004e17fc11f84e30bae2d7438d4027804e02bc02b800b01fa1c742eb8160804f02443894021815e024402b85d70016004c271823f0bfe03e424781530042067c47183fb06b629fc23b840b14ba193c45487b08043002c02b8091015e03e40a985ff047e138c2eb8b5d0026098c2f9802107820fec14b827108f60bac055864f0ff5008607c85f30026098c0058057012202bc0a985d70c520c3c0a88021058e0f1c38e807d0eb201cc08f8131169a00c41cc81d106c2128c252859e8043098c57f835b0a0e29fc07e847706560c8c2058a5d033600840138449133600f415e807501d1054e009800b0bfe08fc27185d716ba1fdc3d683fb04c6054c40283c71429054e03e87830eb103e6009809100ae054c3d6882304c616bc36e890715ee03e20a9c013001602bc04880570bae138c11f85ff02a6067c3d483fb06b629fc2d7847708161b7432789070f6204243b388a9085e243438841538bfe138c02b80af0976002c009826315fe1c442ff823f09c6175c5ae86dd10de241c37587670c3e193c39587f3078222a417540af8122015c00988110f4a02bc40685af0dba197448387df0ece02f613180b995fe1c42057c4e30026002c18b85f3047e19fc32e864f0e561f7c13182eb1336117425840ab8b16244a048c057061e024438f40a986b6141c2cf409183b2175c11f80910e220a8436a409181221c9c2ff823f09c6175c5ae871b0016004c11f83fb06b61d840a9800b00261b3c32e864f0e5602a4432862d155502a61ad87e314fe071c212842f1219024605581d90bae138c11f85ff148d015e3948727001608fc0a885ff0122015c2ee8657017202bc4ba80bd01521f7c3f787cf04da1da42f585ed101a21543fe40bd8bba138c0a88b5d0fb61f2c1568769116a0ba43f681ad102d02be2ee81d90016138c11f85ff0d2a1a6443688410d8e1bac2d7861f017a2d741e387f30fb602bc3f640bd8bba1f7c3f7880d03660f6c2f580af13c102e6005835b00260fec2ee863d047e02f405487df14fe11dc2188439084e11943fe875b01e6019c05c87cf12a20a2c1f240bd8016138c11f80bd03da1a6453541ed8cda1b1c11885af0fc502f6005835b00260fec31e84e3047e17fc53f8477082e10c421c8427089a119438680f3170a264c05c87cd12a20b5c31183ac81730ab413b85c504d9015e048800b047e02e402b847d0b5e09c4370869d12ea195c05e87a50f3e1e741e386410e3902f605e800b0bde1be438e83c703d902f600984e3047e17fc0cf85ef017a07b605487df04da1f3a05ecb5d078e1f6c3e5844f0e39015e00984e3047e17fc16f80bd0a8a18d432b8057033e274c3ef8b5d0fb5067e3d28b5d0f41015e005854514c61c7400984e3047e08c402b8297057e25c205ec7a90cae23343f140b98016138c11f85a90bb61764458871d0dc210c434e8933042a25d416a80bc8123002c0488815033e002c271823f0bfe2d743fd80b914c6202408483c7104e0a5c11840b98a5215142a680b9104d067e2ed85d90e3a209c2a28a628123002c0098091033e15140f685db0bb20ddc38e88b300fa234a0f6c54d0e221514294800b0026138c11f85ff16ba21cc3f988b307f6109c22a847082c3138c11f85ff02c1067e0058a6309c608fc2ff871d0bb605861e386da8213176423e827101570f1c38e40918016004c04887fd0bb602a405586350c7217ac1658439101a1d6c2d780670dc222ac50840ab8026002c04887fd0bb602a4271823f04fe02ac406893308a2105c21a84270eb60cdc24281090f4a2164033868d0d6619b41ed82310fdd0426242856b0a4e17ac4078863079206340cf864908d62fea055c27f0b5e219437087a50d3a19ec15987df02121f3a054c5290a8a153405c880c81230fdc0b0400b8026054405583c107ae0f841e586630cb6186c32f8091061e1f7c3fe87ef1026204446687a5015209fc432880d0a8a002a054c5ed102218d45af81ed0a5221cc40640918cbe196c33180ab07c20f5c1e080130122123c0ce871d06d60c0405487af0f421eb45668516815301f405487550ff10676271823f0bfe10ac0ec8294815f17c40d9819c812302ac1eb871d0caa02ac32d866307c20f0400984e3047e17fc0578095012212ec370869d043a29ac39581d703ba183c13c879f0fd217d447a857c84f3183c323845f0c8a09e458e84f1034e1fe43d7876318b9) (ReplayFast.packedGroup 6 0x10e385805b0cf605445b78a630f26015c1ad8a290dde0ea41d08043066e273c3d187fd076e236c5e1828507a6138c30f829314920ab437b88ab0ea5010e1ad805b036e1bbc51483a90e1619ec0a88b6f14c61e4c16c863d0c52160c02183c1023607442cf84d1018211a414286330c720ab4162870d0cca1c2403187850dd61bdc37688ab10ae241c1ce82df0f3a262c062852c82370e8402b804708ba273423a404380b60d6c0db8043023506de0de868882371204023404380ae010c4e7870680b7016c08d819f886a257a08dc05b00ae0cdc22a842708e5042626a85fb0bb22d6202dc057045e11544c8822f08d224cc23684590782298c31985ef02121c2c200831b0dde0ea402d879f0fba1354032832907e61f84089811505961dc2084c6c507f608bc23486330bde175431c8a631266116422686290212067c08d81b70fc620043f982df048e0d9c25341b7845e1164234893314c618cc2f783fb0c7204240cf811b04fe175422683c1036e1f743d187ed048e138408a84a70b760ad20dbc22f08b211a44998a630c6617bc1fd86390212067c08d82b90e1a0ea42ea83c103d61f6c3d084d5048e0454033899682371f7c40687ef0f4a1ff4123811510a904261fd822f08d218e413f86330bde24cc236845508ba11641e08057046e1f7c40687ef066e04243e787a509c2091c2b981db056a011c0898115006e1ddc0db811a846f298c38e83fb045e11a431985d5126611343148367046e1f8c3f982df048e129a11bca630e3a08bc22c83a907f611a431c827f0c6617bc2ea83c103d61f2c3ed87a109aa091c0ed82b50c3e045437b89e91156287c38641eb8b7e07aa117c0c108de040632386490b7e161c31940c180ae273c23a40578ad6192429d856b00ae149c3e385c10b8e173c1d340578a8611a42b5853b0a9a166c22e89a3008e012c0e7899b059e26d453188eb066614944ca85bf0c22183431a830f020206341598269092203044ca861108ba15ac29d854d0b36266c0e785bf0c6a268c167833314c626d4023804b0a8611a4292860d11d60c3c080818d056608bc3c984390e1a105c268870b075a155c3fe80570fd903064ca861108ba15ac29d854d0b36266c0e785bf0c6a268c167833314c626d4023804b0a8611a4292860d11d60c3c080818d056609a421c870d082e1344283832507220302080c00302022b5411b85108183030438583ad0e3a155e07481088a8715ac29d85428a9b14ec23585438c6616fc322410982121c7a2a0c0dd103914f632788068a431ebc5a287808a2f008c56244f18caa1caa041c0830e1913ae5a786b089d31a0439544e583b6076438b876d055a0342141c29f022a179c0fe80130d1e21f4141865500d20fec53f89af082e25b43bb42838bce07f4347887d06f2123c0f9828309aa195453f835b0612242c20b8a2112da256a141c5e703fa1a3442f868f10fa24e44ef802b05de19542bb428180d203443b9827f09da0a02009c115053e22643b984ed095a0a043b685b903b60a0c009428185e2179c0fe82810d1e16dc43e88f689af0f6c38d83d7078229fc1ad84770816288438744bb92861caa14ec5e70046092c14e4491804e124225cc419017e012c17544b1837e221c17644af88f22f6c23b407780ee1c320b0c1610e19129621389e685270a4c25244ad89da296a252c29f10621c32219c4330e19128e06080bb004a268224bc0610e19123638b81130fc9121e16c826711c21daa23fc5dd138511ee0f1848688e317c43be882a88a3189423f43b184ba0ec2227c5c504ed10ae2748772836306c44fe85ef0c690f9e4378a910e450c56177831487cb293445043dd88f211d4229840080b30d5402c43c987ea0d6c2f8850705f21d8432883c9131e0cdc18785470d450f262f8899c878b076438a438f871e12b20cac99b0b2a065423b43bb9036014a1c1c747003a201a189c4e5096907ae26b82f108fa0f141c186a7062505de37d862e829f053c0bb413b800a07ac09d43b98e2a1c64034870e830b12340c2852687230e4400c8b46876f17ac2a88a18806b17fc1208034875b1ed43dc801d0e650c6e40086090fc50c5e11e8a70850717941788282860304d403542f387721c42172c6e70e2106464788710831306440c440e38322038a16ac74b0e210b4e0c884ae85a3159438842cf94621c42165c6af0e2104be0978710858f06444a242c38cce1c420c3c191030d04d60c88134825b04b438841178322045a160c7210e210aee0c889c48207040c38842b78dc61c42092c1250e21063e0c8818e852f1874388429583222a5a146c19114d10a2e3818710850b2a3438842798dfe1c42138c191129d06de0db871084df24c4388418183021c420dac1b50e2100fe0c8803e830b0614388419983321c42118c5430e2108562a0871083db06442af41d58322156a0dfc1bf0e2104ce0c88132807b064401e41c7832207520c6c191031900de01b8710838b064416741c383220b420d9c53d0e2106c62a68710832f065c388419f856e1c420cec1c30e2105ce0e2871082c30b04388415785761c420a9c2a705cd042630788be81fb23441f140f982521d62074c06312b902be011824d157a0246421878480af05cc3c5402188ee11cc19e836480270d243bb83dd0edd002e0058021050a00c4005801300ae))) (q (q (ReplayFast.packedGroup 6 0x6542f58245139209a419b419580b600240ca8435034a13bc276833704d21dca0d2c4d1126e1dec1ad8c28832b016c004818d182a13440218583032a22cc3bd8639036e30a413f82bf06b609a41848a7f0f5211d42cf8337101a1c2c226846501ea0b8451783e5044a1efa0cac05b0012063460a84d1008613bc2768ad90ee6306c1ad8269061229fc23a83370eee1c2c226846501ea152c46d8a2f0b3e06dc13f82e1044a0f943b6418d886224cc37c817b98521dcc276877a82371354271877a80b700242c1805b086224cc08d84e109aa22cc12387f28237073400484d10fe2264408d405b9326016c3f881cd0012134408dca610b3d016e0e6800909a2160c27084d51166091c2cf87f306aa0a0419b400980861cac08d853b14c619ec3c982b30e1a17e402d82ad00121c2c0bd82470836063412688810739063633d871282f71c2c02d8887055a0acc386853b14c619ec5b7871300861cac38585f9020e043c0f5871c820f08bc3ba409782222152004c11b0566016c44382ad04fe010c39585f90a76298c33d8793066600243fa87f102f609a4121809706c206341f88613032a0694146810705be11cc1d982ca85bf0fc40ca8613110e0ab413f872b0bf218c437883af059712e411681f105961c743ce87a112c20f6c42341f18f361ee43db876d064e0f6c54c410787e2041c0db81f108d612aa0cac7870d6d063604b836104d21fc4185818d08de065412e83ba832b025c134830b066614ec53182430fea05ec2b487f100b6221c156827f056619ec3c980430e56069401884c90b2a0bac1168195059729243a986870d3e1a5c38b41958bf21c743ce87a505ae0f1c423418d8fe214ec0db86330d6e16fc14640978fe2016c443853b0cf60ccc5318269048615a43fa82ad04fe1e4c021872b1112166c17081bd032a06341e083f1028600c404b8327149224e204bc5f90ed6254c3ce403185961db2004c11b0566016c44382ad04fe14ec531833300861cac01883f1012e0d6c51984771336166c2b680471312002401f40978e1a14ec33d830d012e1c7418c879b0f6e1d4419383db05be0c961258a9885bf1edc1ed853b0cf61e6c16f876c863317e429d867b0f260c643d087cb00ce08d416b885d0d0e210443686ed14ca135c30f43198f261c4c166c067046a21744218976812f185c12e809706e602ec5cb808a8063046c02d8887055a09fc29d867b14c600c4034825d059a0c941dd83190fda0f043d187cd049622ba18cc11b0a7619ec159870d00b6221c01882ad00d20b3418c8712864b097403482b30a7619ec531804306b60fec257804501261e9c05d8b97133e052218cc0670496043c62c8778859b010c39585f905661c3429d8a630cf61dac3ba876f0eee019c0ed83c706ce0a0c3bd8933082e25b435e86b08063029c02d8887055a09fc159870d0a76298c33d879300861cac01882cd0f361db43dc87bb00ce0c9c12383c705bf0a0414187be859b010c395853b14c619ec3c982b30e1a016c13f82ad110e00c42fc82d90c52160c16682df0ed61a943d282470c4607741e38367050214643d442df80ce0c9c11a81f910821bb430f8977078e1ddc12387ee859b14ec33d8a630f461dd43fe824705021fb440083cf095900c616580310f461f345378a4312a100c601882df0f3a1e941e382cc85bf08fc03387790d0e18fc54d42cb82a21e6c3dc87bb04960c9c5c483c70569016e02d82e8851b14ec3fa81a50dd1056e3cd8b850f75016e16588710a7618d431c84170f7a010c39585f905661c34531867b0f2606b44cd82a900b61c2c068815b051a1ea43cd811106320fc416f4319847e205c3d2428d80ce092c14689d50ef10b7e2e185bf08b60c620adc53b14c61c7202dc99b055206b40538b6f00b61e8c4008b8f051a1de434688410cda1bb40ad829d0fda0f041e98a3480b70f7c02d8712859721c43de80430e5617e4159870d0a7619ec531877b0ed61dd417482a914920b2c068870b118607aa165c0430e5617e43b68533045207ac26b870a856710e41628bf8850314ec19984850bd6276a134c35b0a022222123c1cd11a907ae1ef878500ca1f8208dc11b1326010c39585f9066e10d446d8bc3126606dc13f82ad057e1c341bb81eb0e16094c11b839d10821bb430f83c112bd08de15f871283d710d44998285145e0d54021895f08ea0f041f8846501ea28f43898151051a24fa08dc99302360afc50e411b82361c4a0dbc5c50c65067e24382ea82370cdc21a893306ee264c5e1870d11b60ab413f828506aa046c3bd876f1492076c0cf83c112720ad44618a7f07ee1dd4033828082370a1449980430e56073446a859f0b36140c2c080450182225c080c5f90e160e7442086ed0c3e21341e0841b115a1fcc2f6836b08fa04544f640c1845a014a02bc27f058a125c42e404380ae010c2a589730181031608a85fd07a6093435c8b7112360a4a060c1eb020211d202dc063049a0a7c53c404380ae031402b89cf00b606dc021893308ea29fc22e899b008e166c2cf856f11761442021c05b0cf6298c3858043023607ac23a86390182117415682c513361c342cf88d509a21dd43b5822f815e1dba0f5c057139d046e02b80c48087015c02180c586c2273c31981010b7e117424a40438086298c02b89cf018311d423c84590801) (ReplayFast.packedGroup 6 0x10b438640eb89f2248c06ac0090ff1030e1508a6e814308d412588c6813b0e0c3f4408189ea19ba021c93b100e1e0440987470f8a019408786ad165e283a020c26302a5004e00280a10da100460c0852680130044004842700b6069404e8013055a18dc22784111529004e00484270082030c31b85bf0b8218e42948081013a0c2c0d280110802004c38680430e56016c56c8793050a24cc23c81830b1e161c11684c50e260a7c0804041834a0204008809d0802010c0208361095d030e04e80c30022069402d8009084e266c22b8a94818702740d280430e560044385808100261c342fc8009084e016c56c893301862a541758457045a011c389839d10821bb41f984d112c615c42cc40c384fe14a4040809d06160694008840100261c34004842700b62b643c982851266010c3958479152a0bac2c7858708ae08b40238101099204fc0a2826a813b0204009870d00861cac2fc80110e160024213805b15b206943c982851266114c1b88415018603ac1a7809d0b2603545df80f105d209fc11c41018e1617e44b183f302021bb43d4871d13c61e82078c2ad05d10356075805b013a164c2948009084e0694021872b00221c2c04080130e1a17e456c828512660bac06a825b02f6032a04ec0eb069e0024213837108a6105404080130e1a010c39585f900221c2c0d2805b15b20a1449986330c7206dc2df827f055a027418680f10236279c1d5822b044a130425f82e10b31046e5b7879303fa306c6148a49064e1dec0bf877281e3020400880130012114c1b88427082a18cc2df805b0c720ab404e830d04fe06dc0758361069e030c38680430e5617e43858ad9034a1e4c1428933039a046c47284c10d26011c07882eb045608b411cc1fd112a0e7419386870d3e08e43e987bf0c46259211cc71709da188c465827283fb106c0f583f30dee1bd445586ab073a08bc3d483110f41027604e83be8237140c1868239013b027445c40eb8012109c0408011034a0f72065c1eb07e61bdc37688ab10ae241c06587a30ef21dd2065c0cb053e29244d840cb8f522df43d040818012109c1ad808108a6280a040c009084e016c56c81a500861cac008870b00261c340f585f91266090c0658081048e03ac08d89cb07e503ae1ad805b0012109c28089088197004406a870a81030694008870b0486020413481fc810314a4122835b00861cac2fc80110e160024213805b15b206943c982851266160c065808108ea1134075426994a2016a122c1a500221c2c1218009084e016c56c8793050a24cc3d188010ffa063406284d5084607f2121c3df13a107f6004842700b62b640d280110e16004c38681eb0f260a1449981fd0cea19dc4d48841045e090c3cd87c10f7d090e1ad8009084e016c56c81a500221c2c009870d03d61e4c1428c2d0f4a20d4356422f8f461ee4149885c83fb016c004842715b20694008870b00261c3405681eb80c601843d140cb80220694004842701962a52048c0911361032e021872b00221c2c00484271266016c1428ad9034a14a40c6822d0bf21e4c22680cb055a0304391418d8f261e8c400818d0ff9032e00484110022109c02d8ad904d6269c226822d0a52010c39582851266160c06580430e5600443858009084e104402d8ad904d6269c226822d034a17e43c9828512660302009c009084e016c162801306b611d422b875c81d7032c060c3df01821e9460d87d1130903061ef8115018213bc5b8891a81831dbc060877681971c2c1ef85f9159a20343e980c1851219cc56340138012109c02d82c50c7200440d283dd0b260ba2008c009084e016c0088013058a060c05a80eb01961d72009c70d00220f040d28009084e016c142893300861cac009822d010207ac11a824b03fa01a419387bf01821ee20fec70d0ef61dd427280c083d70024213805b15b21c4a0c1c05b0012109c31c82ed1336164c1e140818c76016a009c009084e016c56c871300220f04004842700b629fc0d282851266010c395829f00260454040871703b60ad461484ed0fda030603382828103045414f82ad0c9a18e4294817b0d71004e004842700b60a1414f8ad9008600441e08a7f034a1e4c499872b0c5220043f980130fa60ab4326863701a21dec15881d91531004e033829f03b607e454c86870ef601a446787be80230024213805b08e6115c4cd82e90012109c499805b050a2b640d28a7f094a11cc22b833108f20d842088011008e1134185804301021e4c13f82ad01821c4c00988010fe61f4c40683db03b60d9c54c84a70ef615c409f880a80271c3408a875310821bb400987ed0ffa13b40c140139446019c14e801281830024213805b08e6115c0604011858a03b4008803c834b00242138933034a29fc1fb836c834b0024213805b15b21c2c5e08009084e016c56c870b034a0f040f5871280730b5c01c41eb80b622d415689470e1a0e7403088a4834b0024213893315260db206ac009084e016c56c822d11262dba04ec617077e2a3c04e80d4832b0d6c2ce418d982a0312004c00900b7010c25d40098012134416c80430b06016c0c6819509aa138c345811b11661dfc3ba876b06b62d7c05489330bd61e4c36f827f055a0b144cd841713ee263c3b7870d021a0bbc0ed806703fa1a3c43e88fd06fe1ddc1e08a32832b002402d818d09a2)) (q (ReplayFast.packedGroup 6 0x2ee0048877057a033c1fb886680ab02ec116889300a9033e15e886700fa03f202ac05500121c6411d80ce839f14341ad88de82cf1f1411a87ae81cb108c19b40e389d20cda017c59d02f20d8401740558012015407180e502bf197438c40e592ae1fa2071c0bb045a224a06fc9d7008d015605d805500d2002425280c78cae070202ac22d017601540e78349073e102c235846907f20ddc15b80e3087e011a02ac0bb069217f41168417008a024c03d890f0e360f3c02a84330e3a176c06380f7089a11a4599805f04bd031e11680df018e141202ac093068e002402a846907ee12ac07b4055817608b4049890f09fe0884022825f16f22e5c0b3815f00aa03dc022846b07a2167428d841081771c3c11684a3049e08fc1258715001202ec1fb82eb00a6164c0498477135a12741e840bb81a20d1c00484bb081611a443380e5017603d402944bb81a20d1c00482eb00a6164c04980e0897317cc241898c849f093c38c428786ee0024206818705020a1c21e8006895f0af417340e188ee03dc1fb80e10957103c43344a389461c2a252c37707d50cb61ad85010659128e129870e891312245fa8732892f10dc1734489847e090439744378e3a10dc15381e117d60c5a21bc26304c209541168417001210dc01cc64f0e8e1f143eb881300c600e434d896c886f0d1c00484230e2a0cdc29c86050c9e125c3a387810fae204c277803910ea1e1218bc347054e07844fa8336840b0a9c13a40eb8c2617dc2e38307091a1c3c15382bd01d6219c175822d040a098c3158c290e7e22b4327861f0e8e1f143eb88130dd621b401c42158c9e1f12103c8ad0c9e1d1c18b87d681d70af43878417084a1c7417582630c9e1d1c3e2881301d603a2100c599091a085420682e905d6055c1038201103e061a10ac59d091a12642fa82e9057a10dc1ad82eb04020cdc24482150e99126643382bd05d1125e3278824892b0e441ee448d88fe0c1e1c880d387420f7202ec33701a60172014c029060e062a245c5330e250c8e1918b95065512061eb89f2877b122c1de40f1858a03c431c447f8caa002220ac2c5082a18e223dc2c50c7111b60f382ad04ed11962808a8888c710845c24461822625f4460445f80ee10cc1ca445d8ac60f6222cc48907860fb426781c9061501fe03f806f000d1156078833688a7000c044444b87a2011a224c1cf1415111e0d982ce888706cc19b443f87560f720e2c563074211f41a640dd81ba071221cc0dd088510de06e8446838703740e1408981ba0222045c0dd011500fe06e803e81af037406b40d981ba0362076c0ed0e1910b621c870c885310dc386442388521c32073c0e70e19037e06f870c80ff01fc38640e581ca1c3215cc2b90e190aae155870c858b0b1438642bd857a1c32037c06f0e1901d603a870c882b10fc38640e181c21c32064c0c90e19031e063870c882318f42c043f98c7a11921f6c6430e550fae323872a87bb191439543d98c921caa1e8c45d0e550f0e2ba872a877f118439543bb8af21caa1dbc45f0e550ece231872a875f15ec39543ab8ae61caa1d3c56b0e550e862b7872a87231834395438f8c1e1caa1bbc6110e5508f611e8abe86e70fe448042738c1609ca062c5d901890db62f2891086d317cc1c7435f854a1c121a7c24b18090876302821c85b70f6c41b40818496020201ac3d3006908ce11982da869b181c43543318bc20f62194c4f912690c6615083d0862717fc3c4414191a20502184c3eb06110c46303831284bf097c25143018bce123217fc3fb0c950b4644382d082eb14240ba42f58bf6213216fc5dd14bd0b2e12984fc8567019c31342498bd221620c1c24903050ac6125847e850f17cc23d41398bda0a1a01dc13900750a5e1538a16833b0fec4d7412d833a04b2097c485025d0a362138ad88267123c099428584ba1e9a141c5ed15150a062f9881884e70f4c540426980121c9a118c6370c6a08c44e742458fbe19ec3d240ad8dee19c403080ac84731154395405b85b21984331872700b6294a115c5ed0c6908563c7830a83971bac43687150046072a0fec6590e4d072622c872a836f0f8419241a5857e082a0c1c0610ef106060e4859682ff0fec3a140ef81de1c320bdc3ef08a611da0a9c35f089505162fa8263060104fe1538bea825f0854097403b89a213e427184ef09ea1e5c01d857f027e248c3fc80eb0d9215141f682ff0ad2072433c413f8906259c09984f10ca104ce4598aef105d046e03e83f704c61d6201dc92d0e32046c38984f500761c9a021c2ad13ba127a01dc4d10e5613e427184f50f2e046c278813f125a051438d800904961cac0a8835b14fe11e433c847507de11340a9870d007624242a4864f1026010c4b787d708fe1684343403b889a1cac23280f5052e193c021833715de1b4417a8a05069a00ec099415386b611d4226847907de0f04004824b0bf2019c0a9859f05521de434389a90c9e2614409415380ce092c2948549021e1de438086870b42204a0a2c009049613d427184d1082e028c075835b0cf215043868067028a102c23b83ef102625b435d88ab0ef20aa41b480a8828b0d6c33c85410e1a019c20b800904962bbc224859f11ae0aa44098779113e25b209fc805001214f208dc4f50e4e1e5c4e9849882030d6c33c84830be62954485833681e3) (ReplayFast.packedGroup 6 0x1ca2006c3470a520024006871d0032003c27d8503005e00d419a81b310ce0af456b802c806b0d1c19b800d0e3a006400784fb00120d1c0f680bd005e14a40a68055042a181426884230c9e1d1c41287f907e6018c376885705b500be1c8801d07b90066006801d068e00241ad85010b3a0aa400c8309030e219c15e8497060d0066280801d001a1c741a38417001214e424180e30da60c5c0808337081a108c25c8038801f003c006801d068e006412a802f0a7217cc24180e3086e184c2638337081a0ef404f402f805e00d40ab82e88077106c1ed8738806b0074017859d08d600341a38009030e219c1ec82bd092e184c100402f803a12540048529001a1c7400782a900320954016c02f0e290066006801d068e0024016859d055200640c38867095d00be3278781104a0c4c3fc4019803a00b42ce82a9001e00341a380090a7217cc241802f05a6226c00c8003105608443c685cb098d00be1a3801d0a7200b42ce899b001a04c408f802f05ce001c101820900b900be29c83470012039424185f310ce0224205837508ee184c200402d8b260baa007c00d003a0d1c0048261039a073c0678867066a02e407e81ed003e05e42f982d3001e00ba006c01d005a0794038800d006a09840e681cf028211bc2ce4035801a05c401681e50a3a17d41b785d3130601c40d98539003a04d40598211042613241708195061500360b8802d03ca14742fa836f0ba60e444c1800d0a3e06cc29c84d10a02140c0a28034805b00340b8851f036614e402285cb0b92184c1c8803b005a1344280803507ee0f8a01ac009040a0854063800900aa14a43278747104a1f5c40984cd0e7e04445b882d7006900ee2fa82610232001c0428bd4805b01141c886130b92172c00681710a3e147429c8425003a002405984c906160d6c1fa859d08ee021c17d899b06e6001c079802d02162f74196810d05de031c004821500120154294864f0e8e20943eb88130076126c16b83d30a9e1b3a059c00d003a0d1c059878d0b3a0d6c07582e88167130c1c886130b9600340b8851f0a7217d400e800301fe01d4059846f071a167410982e1042102ce2e485cb0bea00245dc83e300be08140598214818f193c3c040b3840e1c3a03ac42506b60fd40438477018e0caa022c00d02e2147429c85f5084a00741a3804500ea131c059835b039e0fd423b809f010e000c1de8389065a031e1b9802c816717d418583e906d60ef400380850806214c04f826112d1027e3c6820080eb011400681710a3a06cc29c85f500aa14a400484d10a02140c25f830b08b20fa44a6836b0f1e08540f18605000e02141cc82ef0c9e1d1c3c088250ff2044412881ee808b00340b8851f0a3a14e42fa805500121d3437484d10b22163c2808503060e01140a381e3077a260c1c380ab08ee08542268605013a193c375874704e6204a022c0450156027c1fe85f500aa002410a860500ea174c0eb821d10da1bac04ec73f115a187a03ac425008a015400485d1163a181439f864f115a187c57587d6801b05c428e85f5003a09540ef8615131a260c1c5838906de0e1c0a18211000e0034196830b0e9a00962c882ea803b146c4bd851b068e0cdc38e842300ea0074012826304c2095416c85870ac60154294841701c217ec04e83df00c602cc3b684e30f0a1b3437687bb10ae0cc40bd837f0a92180a059c00b0e1d0276542800b0e6501d600e802504c6098412a85870a36158c02a834700121d1c19b87c500ea1e0421284230bfe0e8438e84370242018c2ed817b0ff2155411e86f6804b00742b18009004a0964132809d0fd201d432b83a0813b009400e826504b219740b187b4804b146c1a38009066e10940af809c803b002406381970376027402a80c7032e1c740dd83470a360cdc211840f004a00741ef80b2803b00240e0801d0167197439b401d874217ec28d800903da17cc2c485850a52007403183310dda1e144bb84e30fb61dc407e80b31762063c082827d01ba08320e0c70b003a07020ddc58905d502262f98089000e047c0dd41978a3605c61a38978818f146c1a380c701eb25e438e40c78b120bac1a3851b01ca0de41a3851b001200940f680f510ce058c06382870f8a19743da41638012031c10b80090ac60e8403a800b181d03d62c4851b0b0a002407e801e804b009407a814d82ae2b5a07ac02503be03d40a6807d0bea1b5c0cb8c26829b1c642a4802501ea002439f85870a3601541a385290e3a195c1d085fb0242197441282b709aa102c30f82ff0dda278c3fc41218782213a07ac0090a360d1c19b840b084a1c7449587e90c9e1292012c5490a3601541a38009004a02e419b84250e3a0eb418d85ff1256158c39b87e90c9e0e8423e84d5122e12da070c64f074102c632e8382804b162428d85850ac60d1c0048025035215c41d580b30c9e01d2012c5890a3616141a38009004a02c4059c0fd02e102c605e85490b0e146c02a8347109e002439f83c107ee0fc41fd871d1252031c1d0868b06b101d63c0800b0f89009605e8009004a053406383a0804b161c28d8585068e002407e826f004a011c03a820b016211a407a8162816300242c3834708ee02c4070407580fa01d4059806b89e6219a00fc5f302f220ec035801f02420fdc60f4121956e28fa07ec12903da0482067c2bd05d9)))) (q (q (ReplayFast.packedGroup 6 0x8e453041ab83561ca20e8c39107860f720d5c13f0356055c0e186590e8a071615482e88387055c46441ab83561c3a0e0c42f12bd06ae39181ab042e122c0fb871283770f642398563085e109400583c3066d06ce1ae85e2835f08e419b41ab827e058432c82e9032f0aa43934133854e245205dc25d05d60b9c1bb813303860b1c0f3893d0176039c04780d6832b0e4403840f787a203da0c7c2eb030f0a2c07fc3d1094900f60ab81e105ca0ba407f80ce803717d41fa84790c020e541ae83510426006c01e417b8bea1454185830507361b942e684cb042505e621983f700ee097422f847900e60cec1908c4a82ef0af40f080c9819209da0b8c3390d5900561d080148097012c248416d855229ea0b4c23908e901ee01583fb146e01ea0b1c337074e165a0aac421054a0d7c2d9815482bf0c04389400f801e1c9a05dc377006a02ec13e41558a6a0bc435a85b106d9052e2ec81c4828f0e9c1e8846b088d050e1ef811309de0a7437b87e1115614a41a74141877600d209fc05b0e3104d63918c2908561c9a085c1d3021504ce12e80d100a6070c049893c802b0d6c232801508f1049e1e882fe82430ddc12d82eb0233239c1e883ea822f0aac438410b837e096c171410587d6040617480ff87a20a2a07ec42d057218dc2e2863900120fec23c85a317d6075207ac33f08f10246011809081e720f42cc40eb885a11ea073c239094903960258226812b0fc422d809505fe1062071c263095d03861ec83d100a503762b1800b07410326064875c819f0f6413a83eb034e0e42063c2410bfe0f4c52340bd889a117205dc2bb044501161f880448173222c08e40b3879e0f1c2b040b185d6073447381b902da05a41e883d90e9e2f341f5409f87e20f4413d409d87a2239a044c01d0ab1021e0e483ea810b0744175407181a60f7417583af038d005e01189fa8007000c00b8a750a5501562738726808b072423b401f83360c8a00ec0090e520056327800d8012003400f840b084a0bfc0588015001a007c20582ff08461094004801d07420d6c0bd847707821c7439485fb01461e94398802589d6049a00fca59002b00bc0228009002a204c0388347002a0cdc0d98025101a0024409800d00aa105c0e7877709de0c643d2802d003d01761e8899a802b0094006835b148a00542ce805d005b00b44cd405d801a0d6c2ce81ad0366002439f80550a52021424a8087104a01743f4408780aa14a420b84e309b2021c14d87e2810f054432e87e3022e0d140aa4085801a00241ad8087089200b61e883d8802b005400685010a1a134452281b30012009402a8529005a021c01a8084810f303c3c040858e7e1c8c55286cf10de017454887b480bb04440d789e4805b11f46068824802b0034280830f0a1a16442688a450a3e06cc2fe8009004a1cfc1ad8055068e007c01683fb00ba11341e882eb05d20f7412e827f0b9600540d5814b000a2c740e1843300621c741e38798802b011c4f78989002a00fc073402d85d60f741bb826a803f00341a38009003e1262006c00d0a720d1c19b802d008b102c1ec402d801a14e42a48055068e00242c1801d074200b402280f4805b1fe409987af08460a7c016404587420074006871b0a7201541a3833712ee1bb41ed842305661c4a006c723001a258c183400d8e360024006873f008a0f6c38e405d88ee161c1ec404580aa14a420b80450c3e1bb402e82f10e390176294841714ce1c72022c5ab0b5a1c74178836c803317f41b388ed0c3d0036004873f00aa0d1c2128019185200343fc8337056e209428d8111005e204c2fe83cf16b500be0e4838f07d9003600c8c290866002439f8055068e14a420b804503da0a9402e800d061a00e414a880d0cba29cc20387df0f4a18840178716801b00241a381ed0a361cfc02a8529082e0e441f681c9052a203453987a5001a01c632e87de80bb00241a3804503da146c20b8055003210cc152849518521cfc294805d0fe60f3c3c586ed0cba1bf43f1862f0b6a18841928717005e1ea202ec5290632101c442865d0c420f3c0388716808b10941a384428033109415b843300121cfc02a83470a52105c0f6851b003220943f982a5092a0c3401c880d0f161bb437e862f0b66129c22683d8803300241a381ed0a3610cc39f80550a52105c022800f054a017424a830d0bf6258c01c87df0eee01d43d2802f00321f3c04e8621109501d608a8a7280bb10cc004834703da146c0078045092a17f41cf82a500120d1c0f6873f00aa105c4b1805d0f1602743ed88990ee5017629486eb0dda26a437e83450c5e04542d986210e2e0174038c7db005e1e8202ec5fd079e0e92022c00914a500e60e4838f0a6d00d61bb83dc805f078409f402d882e1094211880700ce2702012c5391489007e00e81cf001a14a400483c9005a16440128255005e00d40e480c705d2055c153864f104a1f5c3e2873f003d00d61fa864a805f0074006802d004a16441fa83c9039e0d6c02a8417001211dc226825504c614a4174827f02ae1c3c153873f005e00d43a087d3101a1efc310827302ed00d620386210e2d00be3a3882510260f4c442402d87ea073c1ad859d133628cc18788a300e9007e4c58be112a1006605e8263068e00240e680cf0032219c4c080ba8033002419a818701fa142400f400f8012) (q (ReplayFast.packedGroup 6 0xde05a800d027e005401b822d00121c8c024839104d60afc45a882d0e4e2c2c3874049816a003409f8015006e0f740048049086a09ac043867a816b003409f8015006e221c024842702020f641f585bf1089012656c826a806f003409f80510e4600dc02483ea806f172c2df8391016a0ab401b40b58c6e18d44e78beb006d012611c83d1027e098c1168517001a002401480510e460f7405a80490eda00c43e187b90f36044c15680750a6221ec07e87b6816b00241fb8a63086203d4043c51b03a90126391800d027e0f7402482ad04c60b1411c83d1001200a4028803703a20ebc4e78047066e0d5c23c8055878208a4389404984720f4409f8263001a002401480510e4622d417481a3038e013c024805500ea00dc0e889cf036618e423c871d0a520f0438d822906261daa03ac52300ea17142278275000b035c002827080eb09b42a981d480ab10b407780b508f10146006813f110e0ba414583d107d616fc118403180621ecc144879a806f17641168009006e09a41168b0b063a121a01bc7d516161dba014c0550e4500360068728802b0e3c043400d802a04fc006825b05d607340fe400d802a04fc32c8727039a0034175401b87260f72006c723027e005432c8727001a14d4130822d060e034c08b400d827e1c8c03a822d060e17ec00d85df01a6187c375886f001a072409b400d827e0c1c2fd8723039a006c116861f0dee22ac038826704c200a41ec811d11aa0d6c0068474805304fc18385fb0e46073400d822d0c3e1bdc45586eb04c2099c1618071089a00a40468037073a02e43d2403790de1cf4361873880530f4409f8307061e099c130822d039a011c1b0803700a204741fa8028823b1c8c08e839d0f42052c3d2411d8e7a052c39c4051859e16740cc816f00a100de1b08239039a11e400e81470b3e05bc0c88037066d034e1338261060e0b643898095003a028c123830d115a133401c873a80eb073417581cd01560a5c00d822d04ce034c1528075052e099c069822d023a0c1a09bc9d907b1047629a81178212045438940758a6a177c03a871281a7074c16140cf8556045c1f585cb019d02ae15582e8811b0eac0e7405384ce28e2016c5d90bfa13bc12983d30239005639480150e1d006e26a8306802b00b400d808d094a006c016808d06ee1c8c32c82530a6a11340e48053002a221406940158036029c01682530e46023432c844d0392014c09b83c107a613343e782910c4200540558406828b0eac01a413786ee1c8c27785350bb204fc52580d30e2622141508075815601d2029c25309de176440883d30bfa014a046c72304a614d404683d903fa0e8444283c10c961332046c7230cb211340e4813704a614d40468885060d04de494825309de176440883d300a7187c37586ed1352241c1d185b715f900b6387801b0cb2014c252802c80a71c8c09f801b0cb200b41e8828b00e205340e4832f04a613bc2ec82e903a6014c30f86f71156057a029c23903920f041e984cd0486204454981c1028e0cda016c0a7027e065c17582e902ae09aa00dc729005a006c09f872300a61cbc39986590e8a04dc398825515ae292c13f87350c420bac4cd83d107b20e842c68a4f080d04de39786590e8a044427785350bb2230c1508a730d7202ae20b8095878211e4239835b039222b2029c70f027e00b400d872309de025432c813701560ddc12e80bb03be28f404980530e4d02ae3cd87c3028a098c055805301c20f442c68476826f0a9408884ef0a6a17640f9824b017629cc35c8417078211cc0e4817a812b1c8c0168111027e14d400d85d90cb204dc0aa825d05ce0af43d68053010a0384093809507421e841e687a4826f1c8c08884ef027e14d42ec82a1049629cc35c8417078211cc1e881c902f609740bc8053100a0f1c09b417b8f861eec53f83cf0f6d0556071879a828b0f041fb83fb0e3a05543db402d803604fc041802d0e5102260498285029207a451e40838eda1cbc12e818e805b006c016870a80e30584174402d827e1c8c0e1802d0cb2020c125807081071e6c04487ac80e3196427785d902260a8c03883f701060f6423984a501871f0c1d3897a81070fdc1e881c904720a2c17482eb03a6097419387c312721eec0e083cf066e1edc0a38a9280e30b6403880830f722014044c2a9123d020e151802300ce028c0fa888308e501c60e183d103920a2c175825d0f7210840ad402d827e0584220401b8e521c3c39181ab003600b432c8745060e1d9c15786ce805b1c8c09f802d0cb201c404180dd01c2098c389408387ee04fc10b87ad037605144d683d103920292038c23f0cb20fdc2778829063208a41c881d1082e11e423981c90472034c09b8337079e0d443fb402d827e1c8c29a80890e3a098c18982eb0cb21c6c39381271335006e39181ab022208fc29a82170bb204fc061802d086601c439882bd0bea020c174839701de06b400d89e50722034c0bd4071842e04fc39181f31052196413583910e8a0214038402d83da1cc415e82e90cb21d1406e802c818704fc391811109de14d42ec80e301120fdc22f82ef09361b6445580c30e2502263918535027e07b438e83130f4219643d680dd024e0d6c4cd8a7f0112166a0f6c4ef047e14d42ec882903b20c64150865903a2105c53b846107820dec2398479100a) (ReplayFast.packedGroup 6 0x13bc00680370026221c024870b094a094c00f81fb0f4a197c1d9875d0f59022638e800d006e004c443872300921c2c5068b6f0ed6013c2528887141a0ddc26a81fb020e1ddc236810301360edc1d980d68093003449387230092013a00dc07b0e26025c009803701120034493872309de044c00d871c812f004c01b870f04ce12c2044c3b1045a12c4245408782c2034203dc00d0fb2004c01b807582c2071202ac4550c6d012626a85fb08fa24144458b210c3d00de01b804880a71dd403487b880a309343854037801a00dc027c48d0fb101161168044806f00341c28013009e1c8c00680370fb217ec2ec82bf15ae19ec2948ad90a7601444c589070dda0b2c399885b047e241444240518e1e0734392404f8e4600dc00687130bf613542ec847d0e160934590821880970aac1734037806e01261c2800c806f00dc4668012806f00dc009800d0e46012432f83d500960444125865b0ff20f844dc829c80971c9c025865b0f01012e1ea871b07c201a443b827f095a124a024c00d0cbe004c01b800d0e4601240a8851100961e843d683e1009e122c3cd8097110a03743d1852902720602025c7230222054400984d50bb200dc186847d001a092c025801b00ea00d402785630fee20141a68b831021012e3938013058a092c0a880a701a2014a024c71300261c8c006803709aa012438d83e104520b641dc404980921c3a020c1bd05d500de006865f00a2012c009800d0e46015404388cd006e196c4174037808200dc02787c500f61eca01bc037047e17644c586cf0e2e07741b1408780961c3a03dc28f083e26aa02ac0e300250146006865f0026012c02a805100f6021601a87270756019203dc71300eb0a7c38a872310fe0f9c34340518026012c02a8727009e1c9c3b5829f0e461354006876d105208a4164878107ae0f2c294871d0eee2f2c09c838f00a20cda032c25d06ee0214044804680ab003432f87270026012c0538055009f0ddc12e804e80ab0034391848b00aa0f5426a85d908fa04541e2871510521e041b1867f0d0e1b3c4dd887f03262a9202ac48b002617ec39184d50bb2003416280530ed62cd4088871d07ae24940d682e880a7004c1628629001a1c8c1e2805307ae0f2c14986a113661c74294822a80a7045416281090a5210540788635066e16fc028c3a707b9013e175899b037a0222025c00d0fb21c8c009802b04ce01a423e81cd0a1a20ec0a7810d0756166429484d50bf624744c3404984ce011616282e6806f14d4394402d87660faa014c3bf0871007e032814280370f5c033841d17e6005a009cad1001b006c009800d001204fc00f8a6305d6239c0dc83d107b20fac3a78390803f04fc0068013003600b400f80290e4500b6252809d05d500a617382bf058a07ac1568717110e002439382d9002a0bac47381b907a20f641f585bf07222efc269874f027a18cc12289eb0e39007e00d8013001a002409f870b00d2007c1fb8a63086211e419f847307a2072403d805306c9007e09f801b001a1c2c034801305ce0afc39180090c9a0b1438b8727096209fc17588e707a20fac1c887130a620b244a5813c803704fc006802d057e1c4c4e38723001a04fc01682ad0e2e076c44381150026006c17584a507a200d40d18047009e0024014856304fe095c15a8687078221bc23c89cf0942074200dc13f001a1c8c01682ad057e1c5c443827f001200a4245801b003e298c2188189006e003409f8237005900de2948015001201240628810803f006c09f800d005a0afc00480290e46176400a82ad0e2e221c13f803104860774063895a803704fc0068015005a221c00980090e160bac163801f07ee298c2188283009611e40528047067e0d9405f81a30642006a00fc13f0026003417581ad005a0afc245800900521c8c2ec8015055a0b14443801f0062065401b876b0f5a14bc53e4037855a1c5c0ee867d0e4d00b600982e7027d007e027870b008a00343858009005204fc0b98723002600c402a804a80270034004813f0e4608b4009872704c2007c016827f055a1c5c01b8a63086206243898049863a0b740e883c101ea0cda01bc13f001a00b400a82ad0e46004c162871704fe007c133870b04b609840048727045a249c0f58048805b007c006813f0026099c385825b04c20024393822d0e4622d44938015005a00dc38b81eb051e012601485170486187c16e86eb0dda1e6c3d2871d1352215c0ee83671596114419c4037885a18dc17485bf023100b609f800d002a004c13088b5124e007c133870b04b608b40048723005a07ac01485170486187c37586f7135222ac3e0822f0f361e9435680e9089a105c4a483ea805b033c04e80aa803f003409f8013110e099c12d82610585004e116800d001204fc391803704ba129401a8255002a1c2c226805100260b141568717003e0124531851b03aa0cfc23c83c107ea04d42ec832f00590126391892700520cbc121802d8c3e1bdc45582570ed600b43d2401f801a10c400f4013801a04fc38588b501ce00d400a84a507a20144009800900ea007c31c85290e46249c226832f0182063200fc00d003e07444e7401f801a1294235846900a20054004872309be143c1d4830f003e032c29882688027002421680eb0c6e0ba428d85c509660754009834b04e203bc076827501b5))) (q (q (ReplayFast.packedGroup 6 0x10e418783ff0335017602780190caa015402c81eb120a1e4c16c888b0cbe1c9c068811301da017400d841704fe0c3c1ff819b0872102c1f585c7023e043402f806302f208cc3dc406383d6086c3d1405f8ffa05bc122401b871e006406880ed0035016602c87d880bb055400c40598182006407680d1027205345e580f6807f1eac34182de80330064394402d86ce05c200ec7d705aa042c16140198032193c00e402780d2097405d837701ce0bac13c81b502e60a2c04c8092803b00b432c801c800702fc1338002803b013c03b801c804b013c11683fb091602fc001c02b1072000c013401d861e1c9c1c283fb00ba29fc1ad80ed033601aa00cc02d00b2193c32c804f070a1c9c03b830f003a0064244837701ce0334094804f01da02a409b81bd02910066027872700ee0c3c00e806f01da0e141ad85fb00ba1c7421085e10196009439e872f09c6187c36680190dee017c177868502be00fc399837701ce20ac066833712d606a40a1403f809e138c06e81590b390096027807700ba1c742108063004a138c366871e804b013c02e871d0e4e01dc187801d00de17ec0128776803b0e14123801d007d016632c87270c9e00b402c822d1126069202cc04f00ba0e1407e82a500fe108403b806f0bf601645c786190d7e12f201fc38506b603f402e808d048e0464074803f08ea062c2254059809e03b41c2835b00ba1cc43d281eb0d9a138c3b58247039a00740b4805880ff013c2fd838500ba1cec3d18805049a03f40b0877509c6060c42183f280ef0e1400a406f907e295a016c3850361006e0a9802d002500161c781e1054e0fac1ee813304ee006c1d9800480bb01740718729009e0e1402e83fb05b201bc03f80770c9e063404887130542196405185e3036611cc1a881c907a20cdc4088047078e050433487c2812329fc1ad80ed024e23fa03bc07705ee29fc1ad80ed0c9e024203bc3fb00ee10cc0a7407f870a040a037c1fd05b2065c53f835b0846288460b405d870a017439482bd019601bc03f81fd009e0d6c07687150016158c2cb859d003a266c23a8457025101fe03f80f10e1d0246214801d0846058a02ec05d0e5101ee0c3807080bb013c396838500f6054427181a502061c4c32c82a1021e01743a2809105ee02d406083f50866053c222805f102207d41e9809590821bb400b405d809e025408782a109c604d438b864f03b6039c02e82b4812b013c08782a10cb2138c0a883c512720f04327818d0e4e01761e0835b01da025452e805d08ed0166054805903a504d60f380c880f70e14389807b0e1e193c090410383fa03f6076810280f70b6409a82a100f6028c32c872706b603f423a84790e5e1db422683ef07ca1dda07ec2d90146091c1ad80fc80f705b43ba807b03f905b60fe8161848e0d6c00e80fd81fa03a423a83370c9e08e209ac16103fa05b406a824680cb013c12e806900820192009c99b0026011a078c0bf01e103de06b833681b3146c09e409381b2024c07b40c985560322029c05301022012037cac300de102203fc1df0196095415e807e80df01bc09a41a596de230c398418d8472108c2394117857e0a3406d80a5831a0cda027c04f014a045c0d280db818a036c50c41a587220fac0e881ae823b0a7c1244117809e026c0524027804e022a08ac0c5085a0b1431b407f823a01fc10740f1857a03c2081c35b055203542cf40f184c2032c0818115023a045a02ac0c5058a154c06282c5031a015203cc8f3023a001c13180f100f2069208bc1e5022e001a0e9c0fd066d06661fb81cf0331008e0118235165a26620e7c239084a11ca082c1d30209013e02780a4838b060c55e876e838709ac17341bb81ea0cda04dc0090135034e06987268363065c0fe400d821e13da001c003001902c6058800c81672adc006409d813a02ca0d5ca3f0019046e08d800c833312a4006412f825e00320cbc3c90019010e021800c832b19ac006405980b200320c9c36900190646238800c81f303e4006418f85e60032054c0a9001906363de800c8313274c006417582ea00320c0c651001905ee365800c82f31acc006416f843e00320afc98f0019055e140800c82ab2d7c006414f986a00320a6cb690019052e24f800c824b0494006412d825a00320a1c353001904fe160800c827b28ac00641378ffe003209ac8b7001904c644d800c82570d0c006412995de003208fcbcd00190476481800c82332ecc00641178256003208aca250019044e499800c822323640064109813a2b32083c8fb0019040e4f8800c8203027447140fd8a72003207ac53f001903c6098800c81df047c00640ed8a0e0032075c2fd001903a62a3800c81b7154400640d7890a003206ac5490019034e284800c81a3151400640cf82520032065c5f3001903162f5800c81830be400640bf8a16003205ac5f10019029605287288157113413940a58cb21c9c3278306813b123c006409b8ca61c9a04bc2690f5d023e129823f0e6501b606a87f6806f01b40478404801f193c007403384fe00cc0b0400d801a194c01b4089858e0baa03dc4331525012615f8728806f00343278727001a11fc394401f835a02aa00dc38f076e0faa009c3ab0b310036009865b0019004e0098729006e00340d887d88027006c394803705a2004a00dc7290e3a1c8c03d801b0112) (ReplayFast.packedGroup 6 0x239c0dc809d07a20f641f5802108ea158c3a785c707ee105c01f87a302d60d9c08382ef06fa13743584009800601b404b801b0bba122c00b801d0f8a00243e1401d809e002c2b18019005e204c0048810802f1c9c00487808023004c006800f08ce196400b80030036122c00882a1003a1edc3b680150f760f3c1e28324803b005c00d848b00221c3c0ec810f00450046027801d0546000c00d868b061a00c401987b70f860aa40088563007611340e487bb0f160f3c01686ea80771f0c1d5803b0f76118c3dc83f7018611ca01dc3f1013e037a008c0d507b2166c11c83d1002100ce027800b0ac60f6411c81c907a2049401987f700322042019c2cf00230d841aa8047066e035c0084031809e006c05380030e4e1dcc04180d5059a1dd405a83f7039e070419b83a7025e06141ec8007028e227200ec0750e4d006e133801a802f19643cd80030f421eb400b876b091603740188019809e13843c583cf02b9005e0a881cd033d0036027800f0bf6004c001801f00321c2c00e802b0bba093400b84db0c3e1bdc4558685024200cc006811500860712006c00d0f0100ce1bb818f00f62af408287d6802f007400c8013002e1c9c0048a510f0100ae027801301ce000c3d7831f0012036c088812101ee298c289813c803b013c00980190e16000c007801f0bf6222c01d802b09b6007401985dd00c2187c37b88ab157a30b43d980430f8900ce015888b00261c2c0078033009e004c00c87af000600ac26d800f003e17ec18685a50b4e1e4c01c8a630f4a044411c83a50d821b1c22e84b48067013c00187a109b6007c2fd82f50dd6013c00a87a5017202f426e401d809e00ec44580190e16000c0c7872d0f5e1fe43e282f50dee22ac55e8033003a070a015c04f0076222c00980190e16000c007801f0bf601b404b801709c2177403087270056187c00486f70f8a22ac616403b8026006408a8728803319642338013001e00640a881a50e2600ec001801f0e16013c2fd84e3015a187a01dc713001e119c009801902a20694393804f0006007c2fd84e30c3e1bdc455807505420ac416f81d701921c5a018c02f0f490066387872714a2222c009800f0e26119c00c804f0006007c2fd804c803f013c18688ad007200c2006c7af001a1fe200bc04f0006004c38584cd09c600ec00b80970bba02540c14017809e004c01d870b000601b42668151034a138c08a872d0f5e005c0b286f70fae1a1400f85208077063c41782a900e2013c271818f0f5e000c38584cd0e5a005c37b88ab157a0b943eb400f8ca6003a018c4cd00761cea007c013001d00ae0278727001217742fd80030ff21d1c3c084e1049a1aa409f83150259004e32f8012804b1e0415887d68027013c32a8025002601a404240138e4e0e1401280310026063c062800301a209b431a827f0e260c9c01587b7036e1db2015c0c501a209b4193863504fe000c0c7802b036e1c3a015c5dd0daa1dca012c04f0bf60e1432a8055031e0314001872701a2044c13680570e1600d425283a7081601642ee8051004a1a2c10c86f7115600aa02cc04f022603442fd80030f420cdc21d833d0f460654194876a80af013c1c28655018a063c39380d10c6a09fc1368003147617ec44587130bba0c9c02c868b1272187c0878b890dee1cbc455805680b3013c06280d10c6a09b408980550006034c0e68599074e01643db87330f66216c27080af0f71016602785dd04fe000c02c873910b60b3439d40598bba09fc03080fb0825013627081cb0c3d00fe062813d06820532009c22d0026122a018c267002500b602789a910de229c2db831080572af4037402584b6006e44987268033000c38d4013809e000c39380d301a2044c0e6859f067a0132001c0190026036c03180130032000c1348653009e00b4009819d061e097403483fb00be006408a818f00120ddc01a82eb0112068c09d81c7024605fc49780eb0115000e02785fb0026017c3c9802d003204540c780250036005413484db0e260a7c0018043005200c408e868d108219b4376861f078e1eac3bb4029809e136c3dc81d9007e1dd2001c04f005a004c1fd805f0032000c08a401b8032026c009c02d0026233400c40138cbe013c016801300d219540424013805a01643c9865f009e006432a818f0bf60154015848b00260a7c01483d7083a019c348861f09c61c9c3b6801b03b223a43bb4029809e006402a818f053e20143dc8775003612043344013803201543d6879b0ed60424080811302a60374009814300520f62015c727009e03b400c80d104ce00ac0e680f3104100b600c805d01b600b4031c2bf051a0292016c04f00320174385811500be07ac06d802d04d2136c03180e7002a01ac09081a5009e048407385fb022a063c06287850dee22ac021806f015e04443d289eb0c6501be3ce81830edd01ae02785fb018a1e8c19b805101ea0fcc13686f710921f32031c05d01360062016c04f0bf6006402e870b022a017c0f58793031e0024445809b0e4e136c03183f30dd61bdc37688c5135222ac42b822f002a00b43cd812b02b607e420b814b064d00b60278115031e30b4021879d0f4a05f4016406380be0054121405f8032036c0c081bb14c5017600c805d03121f6202ec70b009e016400c865500aa0174252865f0e4e044c076801b0816)) (q (ReplayFast.packedGroup 5 0x1c0278001000a077c12a80030016055c03480090c9e0ddc1758065044610f40d08513016625ac0d5400980120004002825500fa046c1fb8037032203bc45e400b8c9e07f40278001000a0ddc56b82bd04aa077c11180cb0026002c006896b029204ec229882a801b0514002400b809e0024009800506ee00040ef8255044a000c1868039001603fc550400b809e0004002825503be0ddc11180cb105601044b540098cb6001e002800100922b5a002c00101960014131800b002a00040028263019600440278007047e00340078001000a054400b871d0bb6002c001830d01c6002400c400b801a003c00280070e2a196402780010016158c13180e10e4d005e0008263000601f408d807301ca0baa00ac0110f89003e0008005119a0e12003c00700021c3c0248014800f001c002c001001e045c0028728802b285c000400f800a197c00740058e2a196402785d70bf600340018015011e138c32d801f0c3e1bac37b886d0d0a0014447808f009e0a6438b81ad0aba0002002c04f0bf6138c001801f0c3e1bac00585630e721fdc00287cb03ba031c01787ee800b0004001803d02ee00141ec80ab0fdd0056393870f00270004130889280230afc03c400d8ca61c9c327800c801f1c9c006c00103121ca2003c659009e0004131870f02f6033c06580030e4e034c0ba80b30262001c03e80f903c6064a004c1c9071e0fc42398a1b11ba219a000c04f0026000c007800d000201a40328513001200ac00a87810496004200ac04f04ba0bac03280e70006031406d8199006a03dc06c84b28023013c2ee80090006005412e80690ff2009c409808700961e2c4218024801301940fe4001809e004c006800f00060c3400880090b0600042458513002e007400d803903920e3c1f883b5143617342e18371066e04f428d802e803b000c009800f001a0044000801709161f140c7812b008606640f8401b809e177400181d90032063c08a829f033200a416687ef0ee60f1c04040198ff200644094017809e122c3d087af0f361dac0058563005e1e9400d80188003004c007800d0022005c02785dd04ce02c4004858300060c3445d82eb05ce06fc47381b904fe0f4404f83d90042158c0d384b30e9e0f041fb80d706660cd41b283eb08ea172c2df8417027a05ac08383030b7a000405b81ff064e00740b38045014208d43dd805309ba019c3588380803b013c2ee84db0bf6000c30f86eb0dee22ac0fc801d022a019c02787fd09ba1fb200ec04f0ff2137440940178026003c006801100121ebc00b801b83321e4a00bc04f01b6000c3d0826702a2160c053830d1176005417583650f4a) (ReplayFast.packedGroup 0 0x5b0e32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447005 : (runProg 6 (evenMask 217) (s2447005,get4 s2447005 0) p2447005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h64 h80 h95 h124 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2447005 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1315,(R Z2273 u124 124),(R u57 Z3010 57)⟩,⟨Z484,Z1501,(R u57 Z2499 57),Z3509⟩,⟨(R u65 Z843 65),Z1758,Z2679,Z3876⟩,⟨Z1053,Z2140,(R Z2858 u103 103),Z3997⟩⟩,⟨⟨⟨Z182,Z4153,Z182,Z182⟩,(R Z1388 u95 95),Z2348,(R u57 Z3112 57)⟩,⟨(R Z541 u67 67),Z1518,Z2567,Z3615⟩,⟨Z901,Z1857,(R u101 Z2738 101),(R u3 Z3925 3)⟩,⟨(R u71 Z1161 71),(R Z2191 u35 35),(R u57 Z2914 57),Z4022⟩⟩,⟨⟨(R u71 Z320 71),(R u60 Z1404 60),Z2376,Z3237⟩,⟨(R Z598 u80 80),Z1540,Z2639,Z3721⟩,⟨Z952,(R u101 Z1936 101),Z2786,Z3954⟩,⟨Z1220,Z2223,(R u121 Z2932 121),Z4045⟩⟩,⟨⟨Z452,Z1431,Z2424,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z688,Z1643,(R u60 Z2655 60),Z3792⟩,⟨Z1003,Z2057,Z2805,Z3975⟩,⟨(R u121 Z1268 121),(R u60 Z2240 60),(R u57 Z2952 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1331,Z2299,(R u57 Z3014 57)⟩,⟨Z488,Z1505,(R u121 Z2525 121),Z3564⟩,⟨(R u65 Z856 65),Z1799,Z2686,Z3888⟩,⟨Z1060,Z2148,Z2889,Z4001⟩⟩,⟨⟨⟨Z186,Z4158,Z186,Z186⟩,(R Z1392 u95 95),Z2359,Z3158⟩,⟨(R (R Z567 u4 4) u11 11),Z1528,Z2589,Z3656⟩,⟨Z905,Z1868,Z2753,(R u3 Z3935 3)⟩,⟨(R u71 Z1174 71),Z2203,(R u57 Z2918 57),Z4028⟩⟩,⟨⟨(R u71 Z363 71),Z1408,Z2380,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨Z628,Z1545,Z2643,Z3746⟩,⟨(R Z966 u67 67),(R u101 Z1940 101),Z2792,Z3959⟩,⟨Z1224,Z2227,(R u121 Z2937 121),Z4050⟩⟩,⟨⟨Z467,(R Z1442 u124 124),Z2462,Z3331⟩,⟨(R Z699 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2659,Z3840⟩,⟨Z1008,(R u57 Z2070 57),Z2833,Z3980⟩,⟨(R u121 Z1276 121),Z2250,(R u57 Z2956 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4143,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1338,(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨Z523,Z1509,Z2544,Z3570⟩,⟨Z877,(R Z1839 u35 35),(R Z2697 u124 124),(R u3 Z3901 3)⟩,⟨Z1076,Z2161,Z2898,Z4011⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4164,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1396,Z2367,Z3203⟩,⟨Z581,Z1532,Z2593,Z3707⟩,⟨Z910,(R u101 Z1891 101),Z2766,Z3942⟩,⟨Z1195,Z2213,(R u57 Z2923 57),Z4033⟩⟩,⟨⟨(R Z386 u80 80),(R u60 Z1413 60),(R (R Z2406 u15 15) u39 39),(R u64 Z3267 64)⟩,⟨Z635,Z1551,Z2647,Z3776⟩,⟨Z970,Z2048,Z2796,Z3963⟩,⟨Z1228,Z2232,(R u121 Z2944 121),Z4058⟩⟩,⟨⟨Z476,Z1469,(R Z2482 u128 128),Z3339⟩,⟨(R u71 Z742 71),Z1726,Z2663,Z3861⟩,⟨Z1018,(R u121 Z2102 121),Z2839,Z3984⟩,⟨Z1282,Z2256,(R u121 Z2980 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1363 u19 19),Z2336,(R u64 (R u60 Z3057 60) 64)⟩,⟨Z531,Z1514,Z2563,Z3577⟩,⟨Z892,Z1846,Z2722,(R u3 Z3909 3)⟩,⟨Z1122,Z2167,(R Z2907 u128 128),Z4016⟩⟩,⟨⟨Z290,Z1400,Z2371,(R (R Z3208 u125 125) u128 128)⟩,⟨(R Z594 u80 80),Z1536,(R (R Z2618 u19 19) u35 35),Z3713⟩,⟨Z945,(R u37 Z1910 37),Z2780,Z3948⟩,⟨Z1213,Z2219,(R u57 Z2927 57),Z4041⟩⟩,⟨⟨(R u65 Z424 65),Z1423,Z2414,(R u64 (R u60 Z3275 60) 64)⟩,⟨(R Z650 u69 69),Z1606,Z2651,Z3783⟩,⟨(R (R Z995 u4 4) u19 19),Z2053,Z2801,Z3971⟩,⟨(R u57 Z1239 57),Z2236,(R u60 (R u57 Z2948 57) 60),Z4064⟩⟩,⟨⟨Z480,(R (R Z1497 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3434⟩,⟨Z770,Z1752,(R u60 Z2667 60),Z3868⟩,⟨Z1022,Z2117,Z2847,Z3992⟩,⟨Z1311,Z2264,(R u60 (R u57 Z3000 57) 60),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1319,(R Z2274 u124 124),(R u57 Z3011 57)⟩,⟨Z485,Z1502,(R u121 Z2516 121),Z3512⟩,⟨(R u65 Z849 65),(R Z1760 u97 97),Z2680,Z3877⟩,⟨Z1054,Z2141,Z2859,Z3998⟩⟩,⟨⟨⟨Z183,Z4154,Z183,Z183⟩,(R Z1389 u95 95),Z2353,(R u57 Z3118 57)⟩,⟨(R Z543 u67 67),Z1519,Z2583,Z3616⟩,⟨Z902,Z1865,(R u101 Z2742 101),(R u3 Z3927 3)⟩,⟨(R u71 Z1165 71),(R Z2193 u11 11),(R u57 Z2915 57),Z4025⟩⟩,⟨⟨(R u71 Z321 71),Z1405,Z2377,(R (R Z3258 u125 125) u128 128)⟩,⟨Z599,Z1541,Z2640,Z3722⟩,⟨Z958,(R u101 Z1937 101),Z2788,Z3955⟩,⟨Z1221,Z2224,(R u121 Z2933 121),Z4046⟩⟩,⟨⟨Z453,Z1432,Z2427,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z696,(R (R Z1653 u80 80) u95 95),(R u60 Z2656 60),Z3805⟩,⟨Z1004,(R Z2059 u103 103),Z2806,Z3976⟩,⟨(R u121 Z1270 121),Z2241,(R u57 Z2953 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1335,(R u101 Z2304 101),(R u57 Z3015 57)⟩,⟨Z491,Z1506,(R u121 Z2529 121),Z3566⟩,⟨Z859,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2689,(R u3 Z3895 3)⟩,⟨Z1067,Z2150,Z2892,Z4002⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R Z1393 u95 95),Z2361,(R u64 Z3162 64)⟩,⟨(R Z569 u11 11),Z1529,Z2590,Z3658⟩,⟨Z906,Z1869,Z2757,(R u3 Z3937 3)⟩,⟨(R Z1177 u95 95),Z2205,(R u57 Z2920 57),Z4029⟩⟩,⟨⟨(R u71 Z366 71),(R u60 Z1409 60),Z2381,(R (R Z3262 u95 95) u128 128)⟩,⟨Z629,Z1546,Z2644,Z3752⟩,⟨(R Z967 u67 67),(R u101 Z1941 101),Z2793,Z3960⟩,⟨Z1225,(R u60 Z2229 60),(R u121 Z2938 121),Z4053⟩⟩,⟨⟨Z469,(R Z1444 u124 124),Z2463,Z3333⟩,⟨(R Z701 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2660,Z3858⟩,⟨Z1009,(R u121 Z2093 121),Z2834,Z3981⟩,⟨(R u121 Z1277 121),Z2251,(R u121 Z2977 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4145,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1339,(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨Z525,Z1511,Z2545,Z3572⟩,⟨Z879,(R (R Z1842 u4 4) u35 35),(R Z2698 u124 124),(R u3 Z3903 3)⟩,⟨Z1091,Z2164,Z2901,Z4012⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,Z1397,Z2368,(R (R Z3205 u125 125) u128 128)⟩,⟨Z587,Z1533,Z2594,Z3708⟩,⟨Z911,(R u101 Z1892 101),Z2768,Z3943⟩,⟨Z1200,Z2214,(R u57 Z2924 57),Z4034⟩⟩,⟨⟨(R u65 Z415 65),(R u60 Z1414 60),Z2409,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z638,Z1554,Z2648,Z3778⟩,⟨(R (R Z991 u4 4) u19 19),Z2049,Z2797,Z3964⟩,⟨Z1229,(R u60 Z2233 60),(R (R u121 Z2945 121) u125 125),Z4059⟩⟩,⟨⟨Z477,Z1470,(R (R Z2484 u80 80) u128 128),Z3341⟩,⟨(R u71 Z746 71),Z1749,(R u60 Z2664 60),Z3862⟩,⟨Z1019,(R u121 Z2106 121),Z2841,Z3987⟩,⟨Z1288,Z2258,(R u121 Z2981 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1364 u11 11),Z2341,(R u64 (R u60 Z3064 60) 64)⟩,⟨Z535,Z1515,Z2564,Z3578⟩,⟨Z894,Z1848,(R u101 Z2729 101),(R u3 Z3915 3)⟩,⟨Z1124,Z2168,(R Z2909 u128 128),Z4017⟩⟩,⟨⟨Z291,(R u60 Z1401 60),Z2372,(R Z3209 u125 125)⟩,⟨(R Z595 u80 80),Z1537,(R (R Z2619 u19 19) u35 35),Z3715⟩,⟨Z947,(R u101 Z1932 101),Z2781,Z3951⟩,⟨Z1215,Z2220,(R u57 Z2928 57),Z4042⟩⟩,⟨⟨(R u65 Z431 65),Z1425,Z2415,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R Z651 u69 69),(R u64 Z1616 64),(R u60 Z2652 60),Z3784⟩,⟨(R Z996 u4 4),Z2054,Z2802,Z3972⟩,⟨(R u57 Z1242 57),(R u60 Z2237 60),(R u60 (R u57 Z2949 57) 60),Z4067⟩⟩,⟨⟨Z481,(R Z1498 u125 125),Z2488,Z3437⟩,⟨Z771,Z1753,Z2674,Z3873⟩,⟨Z1023,Z2128,Z2850,Z3993⟩,⟨Z1312,Z2267,(R u60 (R u57 Z3001 57) 60),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1325,(R u37 Z2278 37),(R u57 Z3012 57)⟩,⟨Z486,Z1503,(R u121 Z2519 121),Z3515⟩,⟨(R u65 Z851 65),(R Z1761 u97 97),Z2683,Z3881⟩,⟨Z1056,Z2143,Z2886,Z3999⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,(R Z1390 u95 95),Z2356,(R u57 Z3123 57)⟩,⟨(R Z545 u67 67),Z1520,Z2586,Z3620⟩,⟨Z903,Z1866,(R u101 Z2745 101),(R u3 Z3929 3)⟩,⟨(R u71 Z1167 71),(R (R Z2194 u11 11) u35 35),(R u57 Z2916 57),Z4026⟩⟩,⟨⟨(R u71 Z330 71),Z1406,Z2378,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨Z609,Z1542,Z2641,Z3724⟩,⟨Z961,(R u101 Z1938 101),Z2790,Z3956⟩,⟨Z1222,Z2225,(R u121 Z2934 121),Z4048⟩⟩,⟨⟨Z456,Z1434,(R Z2434 u103 103),(R u64 Z3288 64)⟩,⟨Z697,(R (R Z1654 u95 95) u128 128),Z2657,Z3830⟩,⟨Z1005,(R Z2060 u103 103),Z2807,Z3978⟩,⟨(R u121 Z1271 121),(R u60 Z2242 60),(R u57 Z2954 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1336,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨Z520,Z1507,(R u121 Z2532 121),Z3568⟩,⟨Z864,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2692,(R u3 Z3897 3)⟩,⟨(R Z1070 u69 69),Z2156,Z2895,Z4009⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4161,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1394,Z2365,(R u64 Z3173 64)⟩,⟨(R (R Z570 u4 4) u11 11),Z1530,Z2591,Z3663⟩,⟨Z907,Z1870,Z2760,Z3939⟩,⟨Z1182,Z2207,(R u57 Z2921 57),Z4030⟩⟩,⟨⟨(R u71 Z367 71),(R u60 Z1410 60),Z2382,(R (R Z3263 u95 95) u125 125)⟩,⟨Z631,Z1547,Z2645,Z3763⟩,⟨(R Z968 u67 67),Z1957,Z2794,Z3961⟩,⟨Z1226,Z2230,(R u121 Z2942 121),Z4056⟩⟩,⟨⟨Z470,(R Z1445 u124 124),Z2466,Z3335⟩,⟨(R Z702 u80 80),(R (R Z1658 u80 80) u128 128),(R u60 Z2661 60),Z3859⟩,⟨Z1015,(R u121 Z2096 121),Z2836,Z3982⟩,⟨(R u121 Z1279 121),Z2253,(R u121 Z2978 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1340,(R Z2325 u125 125),(R u121 Z3040 121)⟩,⟨Z526,Z1512,Z2553,Z3574⟩,⟨Z882,(R Z1844 u4 4),(R Z2699 u124 124),(R u3 Z3905 3)⟩,⟨Z1113,Z2165,Z2904,Z4013⟩⟩,⟨⟨Z288,(R u60 Z1398 60),Z2369,(R (R Z3206 u125 125) u128 128)⟩,⟨Z588,Z1534,(R Z2615 u35 35),Z3710⟩,⟨Z913,(R u101 Z1901 101),Z2771,Z3944⟩,⟨Z1210,Z2217,(R u57 Z2925 57),Z4035⟩⟩,⟨⟨(R u65 Z418 65),Z1421,Z2411,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R Z646 u69 69),Z1560,(R u60 Z2649 60),Z3780⟩,⟨(R Z992 u19 19),Z2051,Z2798,Z3965⟩,⟨Z1231,Z2234,Z2946,Z4061⟩⟩,⟨⟨Z478,(R (R Z1495 u95 95) u125 125),(R (R Z2485 u80 80) u128 128),Z3432⟩,⟨(R u71 Z749 71),Z1750,(R u60 Z2665 60),Z3863⟩,⟨Z1020,(R u121 Z2109 121),Z2843,Z3990⟩,⟨Z1309,Z2260,(R u121 Z2982 121),Z4109⟩⟩⟩,⟨⟨⟨⟨Z179,Z4151,Z179,Z179⟩,(R (R Z1365 u11 11) u19 19),Z2342,(R u64 (R u60 Z3069 60) 64)⟩,⟨Z538,Z1516,Z2565,Z3579⟩,⟨Z895,Z1849,(R u101 Z2732 101),(R u3 Z3921 3)⟩,⟨Z1127,Z2169,(R Z2910 u128 128),Z4018⟩⟩,⟨⟨(R Z296 u69 69),Z1402,Z2374,Z3211⟩,⟨Z596,Z1538,Z2627,Z3716⟩,⟨Z948,(R u101 Z1933 101),Z2783,Z3952⟩,⟨Z1217,Z2221,(R u57 Z2929 57),Z4043⟩⟩,⟨⟨Z436,Z1426,Z2418,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z652,(R u64 Z1622 64),Z2653,Z3786⟩,⟨Z997,Z2055,Z2803,Z3973⟩,⟨(R u57 Z1248 57),Z2238,(R u60 (R u57 Z2950 57) 60),Z4070⟩⟩,⟨⟨Z482,(R (R Z1499 u95 95) u125 125),(R u57 Z2490 57),Z3439⟩,⟨Z777,Z1754,Z2676,Z3874⟩,⟨Z1032,Z2138,(R Z2855 u103 103),Z3994⟩,⟨Z1313,(R Z2270 u124 124),(R u60 (R u57 Z3002 57) 60),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4138,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1327,(R u37 Z2285 37),(R u57 Z3013 57)⟩,⟨Z487,Z1504,(R u121 Z2523 121),Z3563⟩,⟨(R u65 Z854 65),(R Z1763 u97 97),Z2685,Z3883⟩,⟨Z1058,Z2144,Z2888,Z4000⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,Z1391,Z2358,(R u57 Z3124 57)⟩,⟨Z546,Z1527,Z2588,Z3652⟩,⟨Z904,Z1867,(R Z2748 u125 125),(R u3 Z3931 3)⟩,⟨(R u71 Z1171 71),(R (R Z2195 u11 11) u35 35),(R u57 Z2917 57),Z4027⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u60 Z1407 60),Z2379,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨Z626,Z1544,Z2642,Z3733⟩,⟨(R Z964 u67 67),(R u101 Z1939 101),Z2791,Z3958⟩,⟨Z1223,(R u60 Z2226 60),(R u121 Z2936 121),Z4049⟩⟩,⟨⟨Z459,Z1437,Z2435,Z3324⟩,⟨Z698,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u60 Z2658 60),Z3833⟩,⟨Z1006,(R u57 Z2067 57),Z2811,Z3979⟩,⟨(R u121 Z1274 121),(R u60 Z2243 60),(R u57 Z2955 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1337,(R u101 Z2311 101),(R u121 Z3037 121)⟩,⟨Z522,Z1508,Z2541,Z3569⟩,⟨Z875,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2695 u124 124),(R u3 Z3899 3)⟩,⟨(R Z1072 u69 69),Z2158,Z2897,Z4010⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4163,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1395,Z2366,Z3183⟩,⟨(R Z572 u4 4),Z1531,Z2592,Z3666⟩,⟨Z909,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2764,Z3940⟩,⟨Z1193,Z2211,(R u57 Z2922 57),Z4032⟩⟩,⟨⟨(R u71 Z370 71),(R u60 Z1412 60),Z2388,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z632,Z1550,Z2646,Z3775⟩,⟨(R Z969 u67 67),Z2011,Z2795,Z3962⟩,⟨Z1227,(R u60 Z2231 60),(R u121 Z2943 121),Z4057⟩⟩,⟨⟨Z472,(R Z1446 u124 124),Z2472,Z3337⟩,⟨(R Z704 u80 80),Z1712,(R u60 Z2662 60),Z3860⟩,⟨Z1016,(R u121 Z2100 121),Z2837,Z3983⟩,⟨(R u121 Z1280 121),Z2254,(R u121 Z2979 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1341,Z2329,(R u121 Z3041 121)⟩,⟨Z529,Z1513,Z2562,Z3575⟩,⟨Z891,Z1845,(R u37 Z2719 37),(R u3 Z3907 3)⟩,⟨Z1120,Z2166,(R Z2906 u128 128),Z4015⟩⟩,⟨⟨Z289,Z1399,Z2370,(R (R Z3207 u125 125) u128 128)⟩,⟨(R Z593 u80 80),Z1535,(R Z2616 u19 19),Z3712⟩,⟨Z914,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2772,Z3945⟩,⟨Z1212,Z2218,(R u57 Z2926 57),Z4038⟩⟩,⟨⟨(R u65 Z421 65),Z1422,Z2412,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R Z647 u69 69),Z1566,Z2650,Z3782⟩,⟨(R (R Z994 u4 4) u19 19),Z2052,Z2799,Z3968⟩,⟨Z1235,(R u60 Z2235 60),(R u60 (R u57 Z2947 57) 60),Z4063⟩⟩,⟨⟨Z479,(R (R Z1496 u95 95) u125 125),(R (R Z2486 u80 80) u128 128),Z3433⟩,⟨(R (R Z754 u80 80) u95 95),Z1751,Z2666,Z3864⟩,⟨Z1021,(R Z2112 u97 97),Z2845,Z3991⟩,⟨Z1310,Z2262,Z2999,Z4110⟩⟩⟩,⟨⟨⟨⟨Z181,Z4152,Z181,Z181⟩,Z1381,Z2345,(R u60 Z3076 60)⟩,⟨(R Z540 u67 67),Z1517,Z2566,Z3589⟩,⟨Z899,Z1852,(R u101 Z2736 101),(R u3 Z3923 3)⟩,⟨(R u71 Z1158 71),Z2170,(R Z2911 u128 128),Z4019⟩⟩,⟨⟨(R Z298 u69 69),(R u60 Z1403 60),Z2375,(R u64 Z3220 64)⟩,⟨(R Z597 u80 80),Z1539,Z2630,Z3718⟩,⟨Z950,(R u101 Z1934 101),Z2784,Z3953⟩,⟨Z1219,Z2222,(R u121 Z2930 121),Z4044⟩⟩,⟨⟨Z440,Z1428,Z2420,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z685,Z1627,Z2654,Z3789⟩,⟨Z1002,Z2056,Z2804,Z3974⟩,⟨(R u121 Z1265 121),(R u60 Z2239 60),(R u57 Z2951 57),Z4071⟩⟩,⟨⟨Z483,Z1500,(R u57 Z2493 57),Z3508⟩,⟨(R u65 Z840 65),Z1755,Z2677,Z3875⟩,⟨Z1051,Z2139,(R Z2856 u103 103),Z3995⟩,⟨Z1314,(R Z2272 u124 124),(R u60 (R u57 Z3003 57) 60),Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447005 ok2447005)
