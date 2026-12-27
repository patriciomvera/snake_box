import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472573 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136349911810076) (lf 286739) (lf 286739)) (lf 130304812884139) (lf 123709622395033) (lf 8389615707)) (node (node (lf 2214731789) (lf 1695808) (lf 2214731789) (lf 2214731789)) (lf 12752183446) (lf 6778806307) (lf 3211529)) (node (node (lf 85837127663781805736230924) (lf 138554572243056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4362592305) (lf 136904835899593) (lf 3424599)) (node (lf 11611185315) (lf 15906480325) (lf 110621361578709332567638062) (lf 3506559))) (node (node (node (lf 73735) (lf 136350717116456) (lf 73735) (lf 73735)) (lf 11745452199) (lf 68725718491165) (lf 140754468831452)) (node (node (lf 1812127763) (lf 17046683715) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665754) (lf 1892455) (lf 3326235)) (node (lf 14966595743) (lf 13490495621) (lf 16040960235) (lf 3391845)) (node (lf 88859811120685952352403462) (lf 62127843418185) (lf 13577312605488242360368) (lf 13422362631))) (node (node (node (lf 110511187370117) (lf 138550008840236) (lf 110511187370117) (lf 110511187370117)) (lf 62125695672337) (lf 69825498701911) (lf 140754603065566)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 68723839311917) (lf 66527500755045) (lf 3522871)) (node (lf 53330676293661) (lf 99135754527523827993837576) (lf 68726792429613) (lf 3309935)) (node (lf 792726454291169416) (lf 1810629) (lf 1007735) (lf 85772107743256))) (node (node (node (lf 918820095555379332) (lf 12482773050) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691405347) (lf 106389051217826615441096736) (lf 1157564759124410592)) (node (node (lf 972861642219094152) (lf 125359358771296) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356211743) (lf 66528037642281) (lf 3227975)) (node (lf 2886000675) (lf 876623) (lf 130307497500845) (lf 3506553)) (node (lf 1053944579064422562) (lf 66526963769431) (lf 8523800631) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 6376104027) (lf 8523833403)) (node (node (lf 5436088337) (lf 15435874368) (lf 5436088337) (lf 5436088337)) (lf 4362526745) (lf 59930162274341) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 139654889193596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11806208975238779502624) (lf 136905372803241) (lf 3440987)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 140203907735783) (lf 10469212167))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 15101304989) (lf 1153060608667254972)) (node (node (lf 86321931657349) (lf 123158724870216) (lf 86321931657349) (lf 86321931657349)) (lf 104466222637226) (lf 108203214755541699262988326) (lf 3211559)) (node (lf 12819095703) (lf 1630279) (lf 1941613) (lf 3539301)) (node (lf 127005875314855) (lf 62127843385361) (lf 141303419363505) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 69825364418591) (lf 140203706269886)) (node (node (lf 1253401) (lf 16644694136) (lf 1253401) (lf 1253401)) (lf 12685107357) (lf 62129454243913) (lf 3326271)) (node (lf 87045020344130017658339344) (lf 119310502125705) (lf 132507057873069) (lf 3457393)) (node (lf 1044931881915941000) (lf 14832836757) (lf 1007667) (lf 102264782405656))) (node (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 12684927125) (lf 12986944727638820388896) (lf 3162371)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705591) (lf 136904835916005) (lf 3424585)) (node (lf 11476983971) (lf 1925325) (lf 9298240007368015970476) (lf 3375485)) (node (lf 59926403964965) (lf 66526426882073) (lf 2039929) (lf 100066027552796)))) (node (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 12765696389844770185242) (lf 14020088513050675347516)) (node (node (lf 10805715081) (lf 17046683712) (lf 10805715081) (lf 10805715081)) (lf 8120623129) (lf 107598678058756990325784612) (lf 3211535)) (node (lf 2080595991) (lf 1613893) (lf 9150666052579048063144) (lf 3375457)) (node (lf 11611185285) (lf 778319) (lf 8855513644349823500462) (lf 11543085063))) (node (node (node (lf 40133852274697) (lf 11543371820) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688749) (lf 14832738461) (lf 14093884496544902529118)) (node (node (lf 10268876933) (lf 136352864600136) (lf 10268876933) (lf 10268876933)) (lf 1548349) (lf 130857454854342) (lf 3408169)) (node (lf 18144022470681) (lf 126457663250566) (lf 68726792478821) (lf 3457383)) (node (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 8892402629997261095088) (lf 15301640199))) (node (node (node (lf 7379454313395251101828) (lf 12214517814) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390276241) (lf 139652943691934) (lf 141304358969585)) (node (node (lf 84122774184073) (lf 17047347326) (lf 84122774184073) (lf 84122774184073)) (lf 16980091037) (lf 57731273269289) (lf 3440961)) (node (lf 88521223381137) (lf 128107668906121) (lf 139104396091621) (lf 3359091)) (node (lf 10994736874783114616866) (lf 52232775721031) (lf 8121131109) (lf 10201194520))) (node (node (node (lf 1433745) (lf 126456320278586) (lf 1433745) (lf 1433745)) (lf 1343636) (lf 141302345474209) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 136354743648356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 96114251527134608588390430) (lf 132506789404873) (lf 3195211)) (node (lf 55528357404707) (lf 6241787981) (lf 62129856929895) (lf 3473789)) (node (lf 59927477723173) (lf 66526426767385) (lf 140754200363224) (lf 109961632350236)))) (node (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 68725718605853) (lf 14020088509751603462204)) (node (node (lf 14027071633) (lf 15301640259) (lf 14027071633) (lf 14027071633)) (lf 8120508441) (lf 129757943210148) (lf 3326223)) (node (lf 6375596055) (lf 11953940561512599404548) (lf 7449960547) (lf 3490145)) (node (lf 1368103) (lf 1827023) (lf 62129856946225) (lf 12482723847))) (node (node (node (lf 79791760533807327459983364) (lf 125355869110316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941055115281) (lf 1826911) (lf 14093884494345342271550)) (node (node (lf 1220741) (lf 1695830) (lf 1220741) (lf 1220741)) (lf 33539064438813) (lf 1071984270166769830) (lf 3326251)) (node (lf 35736342732825) (lf 48933703852101) (lf 62129722662957) (lf 3162479)) (node (lf 89464347790445215167578120) (lf 8855446076609906966672) (lf 974965) (lf 16643981319))) (node (node (node (lf 42334217805837) (lf 131953610063926) (lf 42334217805837) (lf 42334217805837)) (lf 1080961229026328744) (lf 53332555800657) (lf 141304224751841)) (node (node (lf 119307280507017) (lf 16107044950) (lf 119307280507017) (lf 119307280507017)) (lf 35738356244535) (lf 66527500738633) (lf 3547567)) (node (lf 1008894837821505680) (lf 8560262142083443769480) (lf 139104396091565) (lf 3408249)) (node (lf 129205167022243) (lf 103367511432038939215052822) (lf 8121147479) (lf 125354526933016))) (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 93696104730988573316399126) (lf 9445746397715736690848) (lf 3416479)) (node (node (lf 51129505521691) (lf 136354877866086) (lf 51129505521691) (lf 51129505521691)) (lf 140200551833759) (lf 128108608430249) (lf 3244369)) (node (lf 10773096719422698307588) (lf 7315628109) (lf 69826572574767) (lf 3383707)) (node (lf 90673421238059478307651596) (lf 16711885001) (lf 140754200363224) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304812916909) (lf 136904298930329) (lf 8389615675)) (node (node (lf 3288473613) (lf 704576) (lf 3288473613) (lf 3288473613)) (lf 12282282134) (lf 7181492323) (lf 3227913)) (node (node (lf 121506572230805) (lf 139654083887216) (lf 121506572230805) (lf 121506572230805)) (lf 4362592289) (lf 136904835899561) (lf 3473751)) (node (lf 15369281699) (lf 13758931085) (lf 110621361574202983892762670) (lf 3539327))) (node (node (node (lf 319495) (lf 138549740404776) (lf 319495) (lf 319495)) (lf 12819226795) (lf 12839492372788972978204) (lf 140754468831420)) (node (node (lf 10109040946669330530323) (lf 13422420040) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 94905178124558541550600218) (lf 56631493189671) (lf 3522845)) (node (lf 10671579287) (lf 15369609413) (lf 15906726059) (lf 3424613)) (node (lf 100616656707747) (lf 62128917192781) (lf 13577312604388730732592) (lf 13422878792))) (node (node (node (lf 110512261111941) (lf 139649520484396) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 53332690001951) (lf 140754603065534)) (node (node (lf 100615985504407) (lf 16107044943) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311901) (lf 57731273498697) (lf 3359035)) (node (lf 53328528744465) (lf 99135754527527676485877768) (lf 59930162339885) (lf 3375473)) (node (lf 1044931881915957412) (lf 1810581) (lf 974947) (lf 92369177608216))) (node (node (node (lf 253969) (lf 12482797626) (lf 253969) (lf 253969)) (lf 3691405331) (lf 12986944728738600517664) (lf 1157564759124345056)) (node (node (lf 972865490711134344) (lf 126458870415456) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956087) (lf 62129453998121) (lf 3342663)) (node (lf 3422871587) (lf 876635) (lf 139104127393965) (lf 3539321)) (node (lf 1417261) (lf 53332287348761) (lf 7986798679) (lf 139648178307096)))) (node (node (node (node (lf 10872733828) (lf 102265856147496) (lf 10872733828) (lf 10872733828)) (lf 3288719403) (lf 8255152219) (lf 8255135803)) (node (node (lf 82209907429036952849055752) (lf 16107044928) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8120705079) (lf 107598678076773038304280644) (lf 3195149)) (node (lf 8117414157133615890572) (lf 565315) (lf 132506789159081) (lf 3195229)) (node (lf 11342749829) (lf 1695823) (lf 132507192058031) (lf 10470088732))) (node (node (node (lf 1368199) (lf 11543248940) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 123709890863261) (lf 2089087)) (node (node (lf 10537345173) (lf 125357748158536) (lf 10537345173) (lf 10537345173)) (lf 104466222637210) (lf 108203214782563847118569510) (lf 3227943)) (node (lf 14966579351) (lf 56630687899719) (lf 62129722712165) (lf 3359079)) (node (lf 127005875298467) (lf 62128917192721) (lf 141303419347177) (lf 704519))) (node (node (node (lf 110512261243017) (lf 109963377180726) (lf 110512261243017) (lf 110512261243017)) (lf 91882494582086001678942224) (lf 105785658223678075989245982) (lf 141304359002361)) (node (node (lf 18143619768329) (lf 16912449615) (lf 18143619768329) (lf 18143619768329)) (lf 16980091067) (lf 62129454243881) (lf 3350935)) (node (lf 88521357631641) (lf 128106595147913) (lf 139104127639781) (lf 3482023)) (node (lf 1400875) (lf 14564237461) (lf 811059) (lf 10201071640))) (node (node (node (lf 9961593105864873607174) (lf 12482953274) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12617810068) (lf 123710025212121) (lf 3187075)) (node (node (lf 32437539397651) (lf 139653010145376) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705583) (lf 128108608659657) (lf 3457353)) (node (lf 93469629776035) (lf 1925327) (lf 9298226494919463764140) (lf 3391869)) (node (lf 26941055082509) (lf 66526963769417) (lf 8121147497) (lf 102265050841116)))) (node (node (node (node (lf 10000343173) (lf 11274936360) (lf 10000343173) (lf 10000343173)) (lf 7449468971) (lf 1810525) (lf 14020088513050675216444)) (node (node (lf 11879456905) (lf 13422362691) (lf 11879456905) (lf 11879456905)) (lf 4362412057) (lf 107598678076771388835266596) (lf 3244303)) (node (lf 4228112411) (lf 55530505183301) (lf 8855486620552901755048) (lf 3408225)) (node (lf 15369347237) (lf 909391) (lf 9372026984762365821102) (lf 11543830572))) (node (node (node (lf 40134926016521) (lf 13892943916) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 16980353181) (lf 14093884496544902529086)) (node (node (lf 1253525) (lf 138551887888456) (lf 1253525) (lf 1253525)) (lf 35738222026797) (lf 130857454854310) (lf 3424553)) (node (lf 53328528793629) (lf 1646665) (lf 59930565189677) (lf 3506535)) (node (lf 1384489) (lf 132506252353741) (lf 9445818464107209818288) (lf 15301927012))) (node (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (lf 132503030833321) (lf 1843297) (lf 141304358969569)) (node (node (lf 119307280507029) (lf 15033172054) (lf 119307280507029) (lf 119307280507029)) (lf 139100905906333) (lf 66528037642341) (lf 3473729)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 132507057823949) (lf 3424627)) (node (lf 10994736881380318601250) (lf 12618104422856315822150) (lf 8389566565) (lf 13892780056))) (node (node (node (lf 1695889) (lf 131953878499386) (lf 1695889) (lf 1695889)) (lf 12617810068) (lf 141302345375905) (lf 3293443)) (node (node (lf 10604478619) (lf 138553766936676) (lf 10604478619) (lf 10604478619)) (lf 105015911309487) (lf 132506789404841) (lf 3244363)) (node (lf 55528357437477) (lf 5436448781) (lf 69826572574827) (lf 3506557)) (node (lf 59926403915789) (lf 15101272265) (lf 17181909224) (lf 10469629980)))) (node (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 11879702699) (lf 68725987057741) (lf 141304224653533)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1531963) (lf 1062977070777794724) (lf 3490065)) (node (lf 6375858207) (lf 13758963909) (lf 8255299691) (lf 3514795)) (node (lf 56628003282983) (lf 1958095) (lf 62129722499121) (lf 12483354682))) (node (node (node (lf 84122371432581) (lf 126455380754476) (lf 84122371432581) (lf 84122371432581)) (lf 62125695672361) (lf 53332690034775) (lf 141304358887615)) (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 68723570860077) (lf 130857387475110) (lf 3457325)) (node (lf 53328528777241) (lf 44535120437257) (lf 68727060930637) (lf 3211631)) (node (lf 97318121824421) (lf 1810649) (lf 1007733) (lf 16644104312))) (node (node (node (lf 9887797112474236461060) (lf 136351656640566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1080961229026328720) (lf 53332555800609) (lf 141304224686305)) (node (node (lf 720660063086346376) (lf 16643981398) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356244527) (lf 66527500738601) (lf 3178821)) (node (lf 1008894837821472912) (lf 8560262142083443753096) (lf 132507057627309) (lf 3424633)) (node (lf 837765199746654370) (lf 12618104422856248573974) (lf 8121147447) (lf 126454038577176))) (node (node (node (lf 1695919) (lf 548928) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 9445746396616225063072) (lf 3449251)) (node (node (lf 85835946946058649289785356) (lf 138553901154406) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 860289795624386718) (lf 136905372803301) (lf 3342673)) (node (lf 95119098552483) (lf 100344827939109294114897932) (lf 69826438324327) (lf 3408255)) (node (lf 90673421238059478307602444) (lf 14564270233) (lf 140754200363224) (lf 125354795368476))))) (node (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 6936768500368374268044) (lf 136903761928345) (lf 8523833451)) (node (node (lf 5435957261) (lf 15033172032) (lf 5435957261) (lf 5435957261)) (lf 104465886920854) (lf 6913024035) (lf 3293449)) (node (node (lf 103914654638221) (lf 138555109113976) (lf 103914654638221) (lf 103914654638221)) (lf 4362575921) (lf 128108474212521) (lf 3490135)) (node (lf 11611218085) (lf 15906611405) (lf 132507192090855) (lf 10200743943))) (node (node (node (lf 581639) (lf 139649252048936) (lf 581639) (lf 581639)) (lf 16040452267) (lf 15101305037) (lf 140754468700348)) (node (node (lf 1220629) (lf 13893173320) (lf 1220629) (lf 1220629)) (lf 94905178115550791936065562) (lf 108203214782563847118798918) (lf 3178785)) (node (lf 12819095707) (lf 15369543813) (lf 16040943787) (lf 3457381)) (node (lf 127004935774371) (lf 62128917192777) (lf 132507192107241) (lf 1695751))) (node (node (node (lf 92919001391241) (lf 102266795671606) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 69825498701855) (lf 140754602934462)) (node (node (lf 86871620378758) (lf 16107823216) (lf 86871620378758) (lf 86871620378758)) (lf 68723570745373) (lf 57731273498665) (lf 3522875)) (node (lf 53330676293657) (lf 128106595147973) (lf 132507057873125) (lf 3408241)) (node (lf 1044928033423917192) (lf 1613973) (lf 974899) (lf 94568200896536))) (node (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 3959840803) (lf 12986944728738600452128) (lf 1157564758855909600)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823350956079) (lf 66527500509225) (lf 3375433)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 3187075)) (node (lf 26941055131685) (lf 66526426882121) (lf 7986798647) (lf 92369446043676)))) (node (node (node (node (lf 4630585349) (lf 11274813480) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 8255168603) (lf 2072701)) (node (node (lf 9731940489) (lf 16643981376) (lf 9731940489) (lf 9731940489)) (lf 3691323417) (lf 107598678076773038304280612) (lf 3244301)) (node (lf 4228128799) (lf 581699) (lf 136904835670185) (lf 3318163)) (node (lf 15369314469) (lf 663631) (lf 140203773485287) (lf 11274616839))) (node (node (node (lf 1630343) (lf 11543273516) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 139103322218653) (lf 69827243663423)) (node (node (lf 10537345173) (lf 126457259802696) (lf 10537345173) (lf 10537345173)) (lf 103366643761306) (lf 131407277777063) (lf 3309863)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 68727060930667) (lf 3408231)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 141303419347121) (lf 1106006))) (node (node (node (lf 6198790635083801870468) (lf 12214460470) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524526761) (lf 140202833862815) (lf 141304359002353)) (node (node (lf 1677910025) (lf 16913129596) (lf 1677910025) (lf 1677910025)) (lf 12684992669) (lf 66527500755017) (lf 3375425)) (node (lf 123705863954589) (lf 119310502109321) (lf 130307900350637) (lf 3506545)) (node (lf 32438747504683) (lf 14832672917) (lf 13651140118578578866226) (lf 10201096216))) (node (node (node (lf 1187975) (lf 123157785346106) (lf 1187975) (lf 1187975)) (lf 1540260) (lf 123710025212113) (lf 3195139)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705567) (lf 128108608659625) (lf 3490121)) (node (lf 1351717) (lf 15705161932) (lf 9298240007367613317292) (lf 3416479)) (node (lf 59926672416805) (lf 53332287234073) (lf 13872496543863466164312) (lf 10469507100)))) (node (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 68725987057755) (lf 14020088513050138345532)) (node (node (lf 14026940553) (lf 1695811) (lf 14026940553) (lf 14026940553)) (lf 8120705065) (lf 107598678076773038304034852) (lf 3260687)) (node (lf 6375596059) (lf 55530236715013) (lf 9150666052578913616040) (lf 3440993)) (node (lf 15369281669) (lf 1712335) (lf 1974385) (lf 12214255623))) (node (node (node (lf 40134926082057) (lf 11543429164) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 139103053652125) (lf 14093884496544902398014)) (node (node (lf 10537312389) (lf 139651399532616) (lf 10537312389) (lf 10537312389)) (lf 35738222026781) (lf 1071984270166769830) (lf 3522857)) (node (lf 53328528793625) (lf 44535120453701) (lf 68726792478765) (lf 3441003)) (node (lf 26940786663461) (lf 132506252353737) (lf 9445818464106941382832) (lf 15436144742))) (node (node (node (lf 24740957921293) (lf 125356540198966) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 53332690051153) (lf 141304358904033)) (node (node (lf 88520954929289) (lf 15301640278) (lf 88520954929289) (lf 88520954929289)) (lf 1135011022429847708) (lf 62129454227529) (lf 3506497)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 132507057823917) (lf 3252619)) (node (lf 102815948431523) (lf 12618104422856315822102) (lf 8523817079) (lf 10201251864))) (node (node (node (lf 1302663) (lf 136351925076026) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 9445746397716005191888) (lf 3326211)) (node (node (lf 12483543195) (lf 139653278580836) (lf 12483543195) (lf 12483543195)) (lf 140200551866551) (lf 136904835915977) (lf 3342667)) (node (lf 55528088969221) (lf 6241755205) (lf 69826572574823) (lf 3539325)) (node (lf 90671650296583557193433100) (lf 16711950553) (lf 17181909208) (lf 13892812828)))) (node (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 53332555702301) (lf 141304224653501)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 94902964506261946789871642) (lf 127558718357668) (lf 3490067)) (node (lf 10805829783) (lf 125907840344261) (lf 7449960491) (lf 3539297)) (node (lf 56628540153895) (lf 1712209) (lf 13577312605488510992464) (lf 524295))) (node (node (node (lf 92918464454789) (lf 131952938975276) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605713) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 47830433718291) (lf 15301640271) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860061) (lf 1908841) (lf 3522861)) (node (lf 35736342732817) (lf 99135754527527676485877828) (lf 68727060930605) (lf 3244399)) (node (lf 92919941079177) (lf 1777861) (lf 958563) (lf 16912539772))) (node (node (node (lf 9887797121270329483268) (lf 138550679928886) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1080961228892078224) (lf 53332555735073) (lf 141303956250849)) (node (node (lf 7969714099905612644488) (lf 16912449622) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356244511) (lf 57731139051561) (lf 3227973)) (node (lf 1335331) (lf 647245) (lf 139104127590605) (lf 3449251)) (node (lf 1053937981860438178) (lf 1777753) (lf 8523800679) (lf 131951596797976))) (node (node (node (lf 927837191354318982) (lf 13422362688) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465886920854) (lf 6913040483) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 139653412798566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1144019321196232862) (lf 132506789388489) (lf 3359063)) (node (lf 11342749859) (lf 14027432133) (lf 69826438291503) (lf 3441023)) (node (lf 103915728511147) (lf 16711884953) (lf 8523849851) (lf 126454307012636))))) (node (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 1117015867454455960) (lf 8523833435)) (node (node (lf 5435957257) (lf 15301640256) (lf 5435957257) (lf 5435957257)) (lf 4362526761) (lf 1876069) (lf 3326217)) (node (node (lf 121508719763613) (lf 139654620758136) (lf 121508719763613) (lf 121508719763613)) (lf 4362575905) (lf 136905372803273) (lf 3539287)) (node (lf 95119098552453) (lf 15906480269) (lf 140203907735787) (lf 10201653272))) (node (node (node (lf 1122439) (lf 100067101294636) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 16980386013) (lf 139104060407996)) (node (node (lf 1243006692703223812) (lf 13422477384) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 105016045559979) (lf 108203214782563847118798886) (lf 3309861)) (node (lf 14966579355) (lf 1026932878649892996) (lf 130857723322538) (lf 3506533)) (node (lf 100617059377319) (lf 53331750363153) (lf 141303419363565) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 12214337590) (lf 110511187435657) (lf 110511187435657)) (lf 62125695639569) (lf 69825364451415) (lf 1153061708313116862)) (node (node (lf 100066162565254) (lf 16643981391) (lf 100066162565254) (lf 100066162565254)) (lf 12685107373) (lf 66528037642343) (lf 3277119)) (node (lf 53330676293649) (lf 110514274869385) (lf 139104396091627) (lf 3441009)) (node (lf 1044931881915957384) (lf 14832836805) (lf 1007715) (lf 100065759117336))) (node (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 3959840787) (lf 12986944728738332016672) (lf 1157563659344281824)) (node (node (lf 17044376608787) (lf 136354475212896) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956063) (lf 132506789404901) (lf 3408201)) (node (lf 11476967587) (lf 1695949) (lf 8855504637150434525356) (lf 3219847)) (node (lf 33538124898341) (lf 48934106505241) (lf 7986667575) (lf 94568469331996)))) (node (node (node (node (lf 4630618117) (lf 11274838056) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 6376087579) (lf 14020088513050675347548)) (node (node (lf 10805715085) (lf 16912449600) (lf 10805715085) (lf 10805715085)) (lf 8120623145) (lf 107598382910851810972958756) (lf 3162383)) (node (lf 6375612447) (lf 811075) (lf 9150666052579048063176) (lf 3342687)) (node (lf 125905424130181) (lf 647239) (lf 140203773485231) (lf 11275395112))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (lf 35737416622125) (lf 16980353229) (lf 69826438225983)) (node (node (lf 10268876933) (lf 131954818023496) (lf 10268876933) (lf 10268876933)) (lf 104466155389082) (lf 128108608413863) (lf 3326247)) (node (lf 1318945) (lf 113263121064070) (lf 62129722712109) (lf 3424615)) (node (lf 6715398561535624495238) (lf 101553901283135817486237712) (lf 9445818464107210014928) (lf 15033491552))) (node (node (node (lf 7379382255801213173892) (lf 13893025846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849705) (lf 123160269275294) (lf 141304359002337)) (node (node (lf 88520954929301) (lf 17046683727) (lf 88520954929301) (lf 88520954929301)) (lf 16980091053) (lf 66527500754985) (lf 3408193)) (node (lf 123705863954585) (lf 128106595131529) (lf 139104127639725) (lf 3539313)) (node (lf 58827831877675) (lf 120960776175764) (lf 8389599349) (lf 109961363914776))) (node (node (node (lf 1302673) (lf 125356808634426) (lf 1302673) (lf 1302673)) (lf 1540244) (lf 123710025212065) (lf 3227907)) (node (node (lf 50031738707987) (lf 131956697071716) (lf 50031738707987) (lf 50031738707987)) (lf 96111964126363120197550110) (lf 136905372803303) (lf 3162443)) (node (lf 55528088969251) (lf 5436448837) (lf 1957999) (lf 3441021)) (node (lf 59926672416781) (lf 66526963769369) (lf 141303956185305) (lf 10469531676)))) (node (node (node (node (lf 11074117765) (lf 11274993704) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 53332555816989) (lf 114852565098911132447113276)) (node (node (lf 11879587985) (lf 704579) (lf 11879587985) (lf 11879587985)) (lf 8120705049) (lf 129757943210180) (lf 3293455)) (node (lf 4228112407) (lf 11953832472922519257092) (lf 7315742763) (lf 3473761)) (node (lf 8412490009117514285188) (lf 1695943) (lf 62129856946257) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 123156845821996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416605737) (lf 1135030266232406172) (lf 14093884496544365527102)) (node (node (lf 1286293) (lf 704591) (lf 1286293) (lf 1286293)) (lf 68723839311931) (lf 127558852591782) (lf 3195179)) (node (lf 53330676293663) (lf 40136939708425) (lf 68727060930661) (lf 3457387)) (node (lf 22542605918217) (lf 132505178546321) (lf 9445818463007429755056) (lf 16107233392))) (node (node (node (lf 24740957888517) (lf 126456051843126) (lf 24740957888517) (lf 24740957888517)) (lf 797232803100295312) (lf 53332690051105) (lf 141304224751857)) (node (node (lf 119307817394327) (lf 15435874390) (lf 119307817394327) (lf 119307817394327)) (lf 1564735) (lf 62129454227497) (lf 3522881)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 139104396091597) (lf 3375481)) (node (lf 102816082649251) (lf 12618104419557713690646) (lf 8121147495) (lf 123155503644696))) (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 4228309031) (lf 8302034753247350751392) (lf 3350935)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 140200551833775) (lf 136904835915945) (lf 3457357)) (node (lf 55528357404677) (lf 5167947789) (lf 62129856897071) (lf 3359103)) (node (lf 90673421238059478307651620) (lf 15101272217) (lf 16712007896) (lf 10469687324)))) (node (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 68725987057693) (lf 141304224522429)) (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (lf 94905178124558541550665770) (lf 129757741613220) (lf 3227925)) (node (lf 12819112095) (lf 15369576645) (lf 109412288176133265261609002) (lf 3375461)) (node (lf 88858040197222780681601030) (lf 53331750395977) (lf 13577312605488510992432) (lf 1105984))) (node (node (node (lf 92919001325701) (lf 136350985551916) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446957) (lf 53332690034719) (lf 140203773386943)) (node (node (lf 47830836387863) (lf 15302516836) (lf 47830836387863) (lf 47830836387863)) (lf 35738221912093) (lf 62129454243941) (lf 3178801)) (node (lf 53328528777233) (lf 99135164195684672269221896) (lf 68726792429645) (lf 3285391)) (node (lf 128104447402149) (lf 1777813) (lf 958515) (lf 17046757502))) (node (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 12986944728738600517712) (lf 1157564759124410608)) (node (node (lf 972865490711134356) (lf 17046683734) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823350956091) (lf 66528037642313) (lf 3342661)) (node (lf 2617548835) (lf 745551) (lf 139104127590573) (lf 3473785)) (node (lf 1053944579064430763) (lf 53332287348809) (lf 8523800663) (lf 136349643374616))) (node (node (node (lf 1187857) (lf 647232) (lf 1187857) (lf 1187857)) (lf 12752183462) (lf 7181475939) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 136355548954736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4362592317) (lf 132506789388457) (lf 3408215)) (node (lf 125905424130211) (lf 14832738501) (lf 110620845065368920025317422) (lf 3473791)) (node (lf 130303739125925) (lf 136904298930377) (lf 8389615723) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5c3cf828b0f75 0x21441f088529217 0xf841f787d4921b 0x234c1f288a8921f) (w 0xf841f588a69223 0x10ec23149119222 0x10742344913882e 0xf8c1eb49158746)) (q (w 0x2a48bc5e70182 0x59c00549198316 0x13cc0d481c69237 0x24660be8918923b) (w 0x136c45681a91021 0x614136491f8982 0x1a3c3b286be9243 0x1d62125c06b0496))) (q (q (w 0x248e3b586bf8eda 0x19d2492c2b10c21 0x184233ac0030cee 0x109c31049278c06) (w 0x19bc3aa86f29253 0xdb2495c00306ca 0x19f436b492d885e 0x24be2ab836c8daf)) (q (w 0x19ba498c74b0e49 0x3ac34680030ce2 0x19be08080fd00ba 0x1caa338c5090be5) (w 0x604005468d8ef2 0x24d613889338322 0xa5c3e749378166 0x24ee1fe85f49273)))) (q (q (q (w 0x1b3c49ec76d0ed5 0x25061498810927f 0x64c24c49438f9e 0x107c23149458aaa) (w 0x1ac33b8698928f 0x1a6616482728cef 0x19fe33f87510b99 0x9c23a8c15700f9)) (q (w 0x252e0c689498166 0x2a4a6c3e9114d 0x1b324a7c183032a 0x1d7438049518ef2) (w 0x25561ea89538efa 0x212a4abc1a9096d 0xcbc4ab89598512 0x22b42fb83fd0f9e))) (q (q (w 0x21f426b84bf1022 0x174c4598657115e 0x256e25e87a3114a 0x257624c861d04d9) (w 0x12ca4afc44108c5 0x1d743ad496189da 0x1cbc3ae877c92c7 0x15d4253863312cb)) (q (w 0x16e40cc81a9115a 0x9b24b3c5bd0b76 0x259c4a049699232 0x1c041ea80bb0506) (w 0x16e431a877d0cf6 0x259e144884b0b76 0x31416581230555 0xb5c16f828110ca))))) (q (q (q (q (w 0xf8c144884b12ce 0x229c22087a30192 0x25ae3bc877692cf 0xb7c24786350e3e) (w 0x20bc43283110a72 0xb3c165816d079e 0x2cc13782710c3e 0x11044b387cf07fa)) (q (w 0x22a443e895b114e 0x192c32c88af116a 0x22ac2e888b10cae 0x256e2de85bb0b72) (w 0x2cc4b3c94f04e1 0x25be4ad87a312db 0x1b024b8c5030931 0x1d7439746c18cfa))) (q (q (w 0x1dde4a887768e5f 0x1e8c4a7895d12b5 0x140c4a0495192b6 0x256c4b787cf12a2) (w 0x256e158826c92a3 0x22c24aec19304d9 0x25bc3e78951052e 0x25ac3a1495190fa)) (q (w 0x2044149887c92df 0x22c42e988ab0a06 0x25ce4a888b30b9e 0x127a4bac93d0e89) (w 0x25cc3e74977878a 0x17da4b9c2710166 0x9c44b9849d0796 0x173c45885d31156)))) (q (q (q (w 0x1c4a4b9c9511166 0x118c4bcc76b0eda 0x25f61fe85f692f7 0x25ca38cc71b0e31) (w 0x22cc2e988ab129e 0x17ca4a8c7a312a2 0x13ec2f8497389d2 0x26061de849c92ff)) (q (w 0x9fc14181290189 0x24ec48c89429307 0x21f44a887a304e2 0x1a443b386f09287) (w 0x15c44c2c06b06ca 0xefc2fa49878aee 0x18d24a1c94312a2 0x1de43a1495185d2))) (q (q (w 0xf261e486249313 0x1c424c5c12701e5 0x263e318898d92d6 0x17ea4c8c7770611) (w 0x13a42f849938a06 0x2cc1fd80e0932b 0x266605983ce932f 0x2a4cdc64f1109)) (q (w 0x1d74391499d8f36 0x267e3d189188e47 0x125a4d0c79f0015 0x19642fd49a3863e) (w 0x269e0c688aa934b 0x17ea1acc3b506b1 0xfe428685fb8cae 0x19e43a285a29353)))))) (q (q (q (q (q (w 0xc7c24e49ab8e42 0x1ade3b386b6935b 0x17da3c9c7930015 0x94c44549af8a02) (w 0x1eec00549b19056 0x26d6290836c9367 0x1c524dbc5590c45 0x10142fb467b8cf6)) (q (w 0x26ee28685f69373 0x5f413649bd880a 0x27063b68720937f 0x168c24a89c38e8a) (w 0x1afe35f8720938b 0x1aee3b8874b0d75 0x1f233ec67d0d45 0x271e10e86a3823e))) (q (q (w 0x2a4e4c1a304f9 0xe1c03049cb8056 0x2a030c205040e 0x130424842058346) (w 0xfe42fb438788fa 0x273e3a58770939b 0x1aee0fd86bb0c21 0x5624e8c1650015)) (q (w 0x180c30949d388e6 0x17f42a0861093ab 0x276648c827093af 0x1d642f649db8166) (w 0x190a33cc67913bb 0xb3c13649df8b12 0x278e0d481c493c3 0xdfe1c0837f0c41)))) (q (q (q (w 0x7221c0c2f90501 0x18824f2c18504a6 0x154424c49e78826 0xb3c2ac862893d3) (w 0x27ae0c089e08c53 0x12624f6c823100e 0x604139455f8abe 0xdb24f8c2cf13df)) (q (w 0x14dc4f649f38a8e 0x75410349ed8a72 0x27d605680e0840f 0x27d24fbc64b0be1) (w 0x69c03e49f587fa 0x27ee28689cc93f3 0x1da2395c9890e55 0x155c4f9498992d6))) (q (q (w 0x27f61f0888293e7 0x27624ffc2d70611 0x1e1c4b44a01816e 0x280e168862492d3) (w 0x18d2502c2f50501 0x5ec0e04a078882 0x28260c6827082f7 0x1892505c2b310ed)) (q (w 0x1bc41b24a0d8c96 0x284616b8280941f 0x274a2afc1890abd 0x24fc18449d3823a) (w 0x17142e486349427 0x2856304829e8b8b 0x18de31c85c10c6d 0x21e1a080870679))))) (q (q (q (q (w 0x184231cc75d0edd 0x13e41974a178bfa 0xeac2d144f98662 0x123250dc2491433) (w 0x18da50ec5d108fa 0xd9250fc5750882 0x125a335c66b0dde 0x93c03e46ef8a8a)) (q (w 0x288e2c284b09443 0x1882512c5470b5d 0xc9424e4a278aa2 0x13ac4d64a29831e) (w 0x17b449186109457 0x1b1a516c4d30a6e 0x1bf234ac6950e7e 0xf4c3a186c78ef2))) (q (q (w 0x178c2ba84410b42 0xabc09180f28dfb 0x275e2e989d68e7f 0x28be24685c70c21) (w 0x1c862e987210ed6 0xd0a518c4ed0385 0x1d42519c4e3074a 0xca425d4751829e)) (q (w 0x28d62d0833d0ade 0x28de30b85c70919 0x9fa51cc12301e9 0x142c2db4a3b8346) (w 0x28fe20185f4947b 0xd92520c5010be1 0xe9423446f38de6 0x291632c88ea9487)))) (q (q (q (w 0x9b2523c6570ce1 0x1d743594a49831a 0x17b435f8a1c8d67 0x29360d4827e9497) (w 0xc2210dc21b03bd 0x13d42f84a4f8dae 0x294e05b826e94a3 0x129252ac0b304dd)) (q (w 0x29661958a5788fa 0x1842348c69100d5 0x29762e98a5b8a6e 0x11a2392c9cf0e49) (w 0xcac25449cf8276 0x29860d1898294bf 0x1844531c9750b45 0x127a533c3a514cb))) (q (q (w 0x9b2534c3110a52 0x6641414a6b859a 0x141c1ff85f894db 0x29c6392848c94df) (w 0xa0c14082270d45 0x29ce1d383428d47 0x198a390c76d0e41 0x1db62fb85f50a0e)) (q (w 0xb1c1394a7587f2 0x29e6144885e94ef 0x184a37ac6f506c9 0x29f63018a7b883e) (w 0x17ea53fc2951049 0x14242fb45fb8a12 0x2a0e34687689503 0x2a1642f85e711bd))))))) (q (q (q (q (q (q (w 0x2a1e47e85e510bd 0x1b9233dc67b0e01 0xcf41e987018d8e 0x2a2e264832b1513) (w 0x1a0a546c5890961 0x2ec1eb46838eaa 0x1d6c3ae8746951f 0x176426985ec9523)) (q (w 0x1b763aa86dc9527 0x19a63b286690005 0x18d254ac5d90bd9 0x10ec1e94a978bfa) (w 0x2a6e29281dc9533 0x125a31cc6390c25 0xe942d14a9d89fa 0x150429e88ee953f))) (q (q (w 0x170c2f5848c9543 0xe6c1ca85b48bd7 0xbdc17c807c9547 0x204426788ac954b) (w 0x1394266881c954f 0x2ec1ea4aa7954e 0xb5c2b786329553 0x16dc1c289b49557)) (q (w 0x30c4fc45b78b6a 0x1daa4dac28104fe 0xe5c25c46798cf2 0x62424d476b8736) (w 0x161c2a485b28313 0x13c42c485b48937 0x21e4220886a93f3 0x1a540354aad90da)))) (q (q (q (w 0x2abe33586da8d2b 0x11e2558c5fd0c25 0x1a92559c399072a 0x1ac0a4868f0eca) (w 0x1a3e2b784ba8293 0x1a9622f833507a5 0x2ad622484471309 0x2ade2eb84c70bd9)) (q (w 0x2ae6014802b04f9 0x18e63ad85fd0c71 0x1cea3adc96b0ead 0xd942bf86f10ece) (w 0x1bc626685ec86cb 0x1b0a4e3c097138d 0x1b6436246c38ef2 0x136c27088ee8d8b))) (q (q (w 0xf601e81c089c3 0xbba336c66d0005 0x11f425342ef8d2a 0x40c07946958aea) (w 0x8961128a9a8207 0x1142227c399089d 0xe6c2c944518732 0x6be01581ae8b27)) (q (w 0x6c22c8c39b0b21 0xa406341b18056 0x31601480c4818f 0x13a1dcc3950771) (w 0x9c026404f804e 0x1460138050809b 0x19223bcc65d14dd 0xe341d84a6f85ea))))) (q (q (q (q (w 0xeb61c683ac8763 0xda196c0250659 0x8401c40378042 0xe618583168043) (w 0x112a18bc30b0631 0xe4c2c143198722 0x15fe1c9857e8897 0x16021d7c38d075d)) (q (w 0x8c0cf45818726 0x68601181a0833f 0xe1a2c1c4d9123d 0x2644e943878ba2) (w 0x274e2608a1c923f 0x2a5250ec5d11525 0x17442f54a9387c2 0xd961c983648bd7))) (q (q (w 0x2a2a516c5d31459 0x2a8c2db4a8b8bc6 0x1a961ef86a48b6f 0x1aa001c6730005) (w 0x1a5c03546738d26 0x22e34d808a80d7 0xdea051c69d0145 0x1c24208437b8dee)) (q (w 0x1a4e39b851e8823 0x173228fc7350a3d 0x1d2c37545cd8ea6 0x1a6e3a587308d2f) (w 0xdea34ec74b0e91 0x1d2c349437b8e96 0x1bae38d86ec8d27 0x22a376c71b0e09)))) (q (q (q (w 0x1c6c051408b8e36 0x1ba63ae86e88147 0x1af22e6c75d0b99 0x1b6435a46bd8db2) (w 0x1b663b287388d6b 0x1c2a345c7670d15 0x1d9c33646f78ece 0x1c163b38a0e8cdb)) (q (w 0x1a7a370c7550dc1 0x1d54355469f8eaa 0x1a1638686848d57 0x1aa001c70d0005) (w 0x1b2c343406b8e1a 0x1a8636586a08d0f 0x1ae2357c6cb0d5d 0x1b2c36446b98d96))) (q (q (w 0xe3c186832c8d93 0x1b2e3d4800a865b 0xcc2197c397065d 0xb40054331872e) (w 0x1c2e3d3800a8e13 0x2a27cc39709f1 0x1e3c005470d8f46 0x1cc63df800a8e37)) (q (w 0x2a39ac7b30015 0x1ed400547378f16 0x1d263d6800a8e73 0x2a3a5c7970015) (w 0x1ef400547538f0e 0x1d763d7800a8eab 0x2a4a3b2c7b70015 0x17fc37947678b9e)))))) (q (q (q (q (q (w 0x186430884190842 0x206c29b881e8843 0x1e8e17a82ae8f17 0x1e9e1f283f10fa9) (w 0x1e9e3d3894d0f9d 0x1eb645283eb1175 0x26124a6c58d0a4d 0x3f2507c2350a5a)) (q (w 0x22a549c41f0282 0x17c2045c055074e 0xafc4144a9589de 0xacc3f54a9b856a) (w 0x1f0a54dca9b0fce 0x168a55dc2870512 0x1acc3a34abd847e 0x8ec2d146b38b46))) (q (q (w 0x2b0637683d6957f 0x1912561c6591109 0xd92562c2d70872 0xfb45194ac7839e) (w 0x25ac3194a33806a 0x2b2e27785f29593 0x6041364acd8cae 0x1ac3a0857e959f)) (q (w 0x2b4605a89b28aff 0x7ea569c64b1121 0x261211cc23900aa 0x12a256ac43d088a) (w 0x1ba43a34ad788fa 0x19cc370832c95b3 0x17742ba86328dc3 0x2b7627a85f695b7)))) (q (q (q (w 0x2712503c5df140d 0x271611d8539074a 0x18c456fc95307a5 0x12dc114859295c3) (w 0x281c4284ae38962 0x2b9e3048ada95cb 0x1262574c2b104dd 0x18245034aeb89d2)) (q (w 0x2bbe4e1859e95db 0x2bc60b98539091a 0x89c579c1650361 0x27042464af58506) (w 0x51409c87f895ef 0x2bee09480c495f3 0x66457ec27f0506 0x2c060b9848c95ff))) (q (q (w 0x2c0e30482df140d 0x19ca582c9c10dcd 0x12c2583c2e505ce 0x2302584c3290ade) (w 0x22041b64b0b8976 0x73c3358688961b 0x16e0fd81f700b6 0x190a335caaf0071)) (q (w 0x2fc33b46898ade 0x25bc2cf4aaf8dea 0x2c462ef88da961f 0x123218ec31d1539) (w 0x18c2295c52b08fe 0x1d5254ec5750bba 0x2104589c1910302 0x2c5615882b304da))))) (q (q (q (q (w 0x2b9a56ec3ff15b9 0x17343be4b1785be 0x2c6640a836c8b9b 0x182417585790c65) (w 0xe4c1c886309637 0x4340878634963b 0x2244326888a821b 0xe341c88466821f)) (q (w 0xe341c985a0963f 0x266e4cd88909643 0x1fb2591c43f08c5 0x2d43a94b2585a2) (w 0x2ca605a899c964f 0x20aa595c16f0919 0xa02596c23b048a 0x24ba597c3d50176))) (q (q (w 0xdb2497c8ef117e 0x15442ae8b31918a 0x15642b18b309667 0x2c342ab888a8ab3) (w 0x24be599892e9663 0xf5a599c8cd06d9 0x155c58c4b358d8e 0x22643d88984966f)) (q (w 0x120459547b1917a 0xe341c9859c9657 0xe341c8845e9673 0x64c0c187929677) (w 0x4441504b3d832a 0x1fe416688368223 0x1ffc166883c967f 0x2d0e17486329683)))) (q (q (q (w 0x12ea5a2c1a10371 0x6ac2594b478356 0x26125a5c4f11693 0x9fa5a6c7890fde) (w 0x161c3204b4f8332 0x2d4e23f8b0096a3 0x26825aac93d0c25 0x9bc00d8b578302)) (q (w 0xe8c4c34b5984da 0x261e2d1859f0756 0x4c6074813101f9 0x211a28cc5190cfd) (w 0x2d625adc28d0526 0x2b641a14b59859a 0x2d761c6838f1642 0x2d7e3f480b50e95))) (q (q (w 0x29924c7c98f08bd 0x1bd25b0c53d0476 0xa8428b80f10d42 0x28615080a1053e) (w 0x2c020d7c229035d 0x64c53545178a82 0xf4c584863096c7 0x2c262ef86c712d6)) (q (w 0x2d9630889750b39 0x2d9e2ef84410c61 0x24c649887710c21 0x2ca25b4c5170a82) (w 0x2ca6136826f0302 0x9b40c881811339 0x2dae15882c11052 0x2db61e987010685)))))))) (q (q (q (q (q (q (q (w 0x285c5b7c9750b3d 0x163e2c7864296e3 0x2dce318896f0b39 0x2dd639986ed07a5) (w 0x98613082630cd9 0x2d4a0ecc1d902d5 0x2bd41404b538a66 0x1a2e345869095eb)) (q (w 0x3f4080811300ba 0x614163826c8227 0x119c38c873296ef 0x17741958441094a) (w 0x288612a8a2096f3 0x2dee110816903b9 0x2df611382290c85 0x20aa5bfc18d0939))) (q (q (w 0xaf415d87ed16b2 0x24fc3084b8190c2 0x24fe11f853d0612 0x168c369c69d0da5) (w 0x8fc29e8b838612 0x2dae15b8b6a970b 0x2e1e422860310b9 0x26725c4c5510c45)) (q (w 0x202a5c5c1950306 0x21bc43082951412 0x2e2c1384b8d8ba2 0x2e3e32585f49717) (w 0x17d238bc6970e2d 0x2e4e1378b918c3e 0x2e560c5817d1339 0x12ea5c8c3bb1721)))) (q (q (q (w 0x14841fc8513065e 0x18842fa85f30a8e 0x2e665878b66972f 0x149c26b85390ade) (w 0x187443c886d10e6 0x2e5c32586590cae 0x16ec3cd816702ca 0x21dc167882910d6)) (q (w 0x2e5e405886f0ba6 0xf3c1fe82930f91 0x1bac3a38a349737 0x1c9c39183df074a) (w 0xc6c24788650a26 0x21b4439836d0a72 0x195c25e8165172e 0x17d42fb899d0cb2))) (q (q (w 0x2e6c18883bd003a 0x2e5440582371722 0x9bc0b682cf1052 0x21ac2de886904e2) (w 0x21d42e9887710c2 0x28d65c5886f171a 0x2e2e21386590c49 0x24b25c6c6ed0e65)) (q (w 0xefc51a492d90d2 0x2de44354b978bee 0x21b42ba83ed074a 0x17d4325865910f2) (w 0x3341a14b798b7a 0x1d1c36386e907ae 0xcac1d285a30e86 0xf741fa886b10da))))) (q (q (q (q (w 0x218409c823f16f2 0x26744f588290a72 0x2cc05c87eb0f92 0x21942e98877016e) (w 0x1434438886f10e6 0x12f427b85030a12 0x2de651a85b9172e 0x2cc3e4829710c1)) (q (w 0x2de651a8b7910ea 0x17c25cbc3e710d5 0xa4c43045f187f2 0x2de65bc8b9b9016) (w 0x2de43e480b31469 0x18942a7892c946b 0xfd42fa492d8c46 0x2e7605c899c96f3))) (q (q (w 0x2cd25cfc3ff0be9 0x19645bc4ba18656 0x164611585909747 0x12925d2c3fd0f91) (w 0x6dc2544b7596ea 0x1a5c34d84910682 0x6de37f87031382 0x1f2237fc72b0949)) (q (w 0x1cae43082931276 0x9c2528c3f914a1 0xa1c4224ba782da 0x2eae29c859e9753) (w 0x2eb61d284e30b41 0x202c5d7c50d0be1 0x1bfc2d04bb18e56 0x2ed627b85f29767)))) (q (q (q (w 0x1904321812d089d 0x15bc2ba8879176f 0x202c5da88711746 0xcac2524bb98e56) (w 0x21bc435847d0bc6 0x2ed443885f30a06 0x2ee42d087430d1a 0x202c5da88710992)) (q (w 0x2ec443283a50e56 0x1642395cba310da 0x1b1c1e945918a42 0x24b25dcc7111763) (w 0x1cac11f8829059e 0x11f40db472b90c2 0x141c2f841b78986 0xa4c338880a8be3))) (q (q (w 0x21cc496c93b0f92 0x129a395c8610e56 0x2b7a5a7c68d169e 0x2ab450f8bbb8656) (w 0x2ef643c886d10d6 0x5b4017822d0381 0x2f06055826e977f 0x1b925e1c6071309)) (q (w 0xcf42528bc58d1a 0x2f0e3028bc2978f 0x2f2643283df10d5 0x26725e5c32f0961) (w 0x26764f0819113d6 0xc440598b93079d 0x26744148173138a 0x21bc40582930f92)))))) (q (q (q (q (q (w 0x17dc25e84e909ee 0x21845d1886d146a 0x2716395865710e6 0x21125e6c79b065d) (w 0xa4c144880b12ae 0x17bc5e68ba5179f 0x1cac4308333138a 0x87409482fc938b)) (q (w 0x6a40e3827f0506 0x2f3c40588450692 0x10143e482930512 0x271443284f50bee) (w 0x876395864b10c2 0x2ef419583010df9 0xe9443c85dd10d6 0x278237ec4c910da))) (q (q (w 0x2e8c37e49c5830a 0x21cc1ee864b10c2 0xfe4432872b0cae 0x2e9610e88710bee) (w 0x21ac43683df0df9 0x267457888288dfb 0x202c437824508fa 0x218451a850d0a02)) (q (w 0x21e410e88710aea 0x1cac32b88730c96 0x21924cecba5097a 0x874438899d0dfa) (w 0x195c43988611746 0x129210ec72b0c96 0x37237ecadb0b8e 0xe9423340dd868e)))) (q (q (q (w 0x1cae5c683d8868f 0x189a4cec16d04e5 0xa12578c6250b56 0x45c18442858356) (w 0x116422e83d5130e 0x186430884550816 0x219c368876f16d6 0x178c51a879910c6)) (q (w 0x44c18444558b46 0x18643ba86d70cfa 0xb343f58141083e 0x9c41368b6b014a) (w 0x1234414816d0022 0x1e64433848b0a2e 0x1b1c22a4459946a 0xe8c22c871f0e46))) (q (q (w 0x15dc2d1847d1436 0x2dc222ac2450b3e 0x194c43c84598aea 0x12f451a8b6b173e) (w 0x25243e446d1848a 0x13ec24e4b8d8512 0x5b45ce8270973f 0x254e4a983d8974b)) (q (w 0x18625dec12f01c5 0x5b4158848d0e4a 0x21925e6c27104de 0x202c2fb850d172e) (w 0x2e5e1ee88610526 0x442ff86010cd5 0x1234308861906ea 0x1d144e0893d0916))))) (q (q (q (q (w 0x21c429b847d08aa 0x143427a886f1016 0x21ac1ef88650a02 0x218c43385f7097a) (w 0x21845b583dd146a 0x1b42335c21d10ee 0x21c4437880b0a6e 0x21dc56e85010a1a)) (q (w 0x15d452c46d1843a 0x2d1c5d24a598bbe 0x29942b78339092a 0x13dc405824516e2) (w 0x12f42fe8a5910e2 0x1dbc39187690d1a 0x21dc5b58a35142e 0x91422c4b47843a))) (q (q (w 0x140c274880b10e2 0x2dac51a8b4710de 0x116625e821d10ee 0x2d1e059819304e1) (w 0x1f2429e8bcf9052 0x116429b886f172e 0x1b44432879b065e 0x19ac436865310f2)) (q (w 0xf742fb821d10ee 0x1a5222cc86b10c2 0x15d452b466b897e 0x2f2234ac4bf0bba) (w 0x197443685f70a0e 0x11661ee845910e6 0x1c64503830308c5 0x184c3b4877312d6)))) (q (q (q (w 0x6da52bc5fd146a 0x2b41e983cf0622 0x295c209841f0fd6 0x202c4378b6b0656) (w 0x218443c8aad10ca 0x1944283850909f6 0x116410e8877146a 0x21ac2f185f710da)) (q (w 0x37c0488aa4836f 0xf5c05d89f50502 0xcf433186e50d8e 0x21a43cd83a50656) (w 0x21cc2f184bd08b2 0x1fac05683cf0622 0x21b410e8877083e 0x25d422a4a578826))) (q (q (w 0x21bc40585370c22 0x28d443085010a1a 0x2ab625e821d10ee 0x11a405d802f1779) (w 0x1ba438c83d70686 0x1da43b787730d8e 0x28d452b8613172f 0x12f422c821d10ee)) (q (w 0x219419583a50bc6 0x17dc4368873155a 0x14f45e7886e94af 0x2ab610e88770a6e) (w 0x2a925cbcb970c31 0x15dc324867700fe 0x2f1c21c84430ade 0x2b41e783111516))))))) (q (q (q (q (q (q (w 0x106c20f86f50fd6 0x219c5568b970826 0x21a43cd879910c6 0x116410e8877146a) (w 0x21e42f185f7097a 0x2ca2545c32b074a 0x20a420f87eb059a 0x270449e85170c32)) (q (w 0x14dc22a8aad8e8a 0x1404286886f1016 0x18044308a8b10ca 0x295c2e385fd0bfe) (w 0x21b410e8877146a 0x115643985f7097a 0x115452bcb6b10c1 0x21ac10e8877036e))) (q (q (w 0x91455685a2836f 0x28d42e3886116d6 0x115610e88770a6e 0x28d4532824510c1) (w 0x21b41d2821d10ee 0xe9429b845514ae 0x21cc432886f1016 0x13bc27a84e909ee)) (q (w 0x87443b81b710e2 0x6de2fb84bd10da 0x1156264832b0685 0x132419585771765) (w 0x6de1fe81b694af 0x2ec24a82851749 0xb5c1e983d5066a 0x25ac3918ab5152e)))) (q (q (q (w 0x15cc1d483a10d8e 0x29943b4876f0af2 0x14dc1228a1716e2 0x13a427b886f1016) (w 0x28d43cc886310ce 0x21dc2fe8b6b08b2 0x1b4443284bd043a 0x197443984030bee)) (q (w 0x194c43c85df10c2 0x2a0c50b4285836e 0x2a2e29b8a591507 0x66c56d89650955) (w 0x16820cdc57505ca 0xcc1d4845515b2 0xcc55a8ae08067 0x2dc4296819b0a76))) (q (q (w 0x21bc281880b048a 0x21c419585751516 0x218c43385df050a 0x2dac22c8a350f32) (w 0x21dc32988790bfa 0x1b4443284bd043a 0x197443984030bee 0xce43581b710c2)) (q (w 0x66e29b84d514c9 0x9c20dbc1990955 0x1e6c5308b9d172a 0x1f24149880b0066) (w 0x8ac17e40338066 0x12e222cc63b050b 0x4ec4a344b989ee 0xce01988608a5b))))) (q (q (q (q (w 0x1b46009801b0389 0x26123ccc97b0c25 0x26124bdc5790ae6 0x183a556c2e505ce) (w 0x298c30c4ad98b8e 0x2ca628185f294c7 0x1e6e3cd8a611739 0x2e5e5b581451709)) (q (w 0x9fc41482d710c2 0x1e6c13881bf030a 0xfd43e4886d074a 0x17d410e88771276) (w 0x17cc2868865097a 0xcac1eb421d8066 0x21b6019893a8f37 0x21b43e4821d1735))) (q (q (w 0x21b620f8a62843b 0xa0a10ec21d10e5 0x24b410e48738176 0x2612019c8610066) (w 0x117a10ec4430876 0x1c041ec492d9772 0x2e6e32e893a8e03 0x2e7643080331751)) (q (w 0x24ea5d2c65d12fd 0x13a42fb4ba98ca6 0x2f1e331893a977b 0xf3a5e4c6010c25) (w 0x17da5e7c3110826 0x19443384bd18a06 0x122c582833c97a7 0x21845ca8b8c960b)))) (q (q (q (w 0x2e744058033108a 0x2b6c2ba8b0e8067 0x2c3e5878632971b 0x2e5631a898d08c5) (w 0x2a32383c6d70e0d 0x5b44ad4b9d89de 0x92429d8a0e97ab 0x2f5e3928a16941f)) (q (w 0x2f66414854110dd 0x18425edc4bf1719 0x13a29ac5ff0a6a 0x3925eec2710026) (w 0xcac1e94bdf8166 0x1904096864297c3 0x139c5464be38b12 0x2f9e006831697cb))) (q (q (w 0x10d621a85570c4d 0x277a5f4c4e7092d 0x83425349df8c9a 0x19343104beb8422) (w 0x39408e80e097db 0x2fc62c484b297df 0xe235fc6bf0919 0x1a92334c6690db6)) (q (w 0x10f422f443b8876 0x10645e44bf3882e 0x29c653889d68833 0x118a5e4c1a90505) (w 0x2a325fac417087a 0x14c43084bf7865e 0xae41504bf98bfe 0x2fee0c1826c8573)))))) (q (q (q (q (q (w 0x2ff6111822702d5 0x2b824f9c8c913e5 0xf7c2208b750b8e 0x17da570c32b0bbe) (w 0x2ad431a4b7589ee 0x1da41d083a912d6 0x15e42e986110336 0x14dc26a8b0f0ae6)) (q (w 0x2a5ffc5fd0bbe 0x1fd41b64c01803a 0x192c17a82d48feb 0x301627b84b69807) (w 0x1c2425b4c078352 0x29ea384c18f02fe 0x30262e98a7b8bfa 0x260a605c41f0f31))) (q (q (w 0x12dc016832f080a 0x303627b85f70352 0x303e0e180930389 0x2dc43b483011591) (w 0x17f42ee8575142e 0x30460d582829593 0x304e05683fb079d 0x2232091c1230189)) (q (w 0x3056165887505be 0x21620e4c04b0391 0x129a60bc827047e 0x2a0a60cc47d097e) (w 0x15d41368c190562 0x223c44485d30a6e 0x97c17482789507 0x1da43468c189837)))) (q (q (q (w 0x275a60fc575183b 0xe643204c21927a 0xffc3314c238736 0x307e2ee8c1e984b) (w 0x17ca613c53d104d 0x19aa612c5f7184a 0x9dc56d4c298bba 0x11f425f848c84ef)) (q (w 0x1f644eb87c49857 0x30aa616c18d030a 0x17ca617c5d30a6e 0x29e44484c318c96) (w 0x305e1448c1694f3 0x222a619c65d1115 0x223a61ac8910ca2 0x30ba61bc88b0cae))) (q (q (w 0x20e25ebc53717ae 0x20ea61cc887047e 0x210a61dc889047e 0x223a61ec8410c96) (w 0x30fe61e823f15a6 0x3106480864b1205 0x310432b8bd31211 0x310e14488509883)) (q (w 0x1f02622c6c71551 0xb044eb4c47883e 0xc0e18187989893 0x1d92625ca610ea9) (w 0x27a2626c17d0316 0x97c2e649e9831a 0x2d7a2e6c6091606 0xb44136826f02fa))))) (q (q (q (q (w 0xb7c4c84c4f8fd2 0xac416580331606 0x314e164826e98a3 0x2dc25ebc5d317ad) (w 0x1cc262ac5d30a6e 0xca62bc17d0316 0x6344d64c598c06 0x17f429b8bda98b7)) (q (w 0x31760a087c097b7 0x1d4a4d2c3ff1349 0x6243ec4c5f8316 0x14a429e85370f8a) (w 0xb942be863298c3 0x15d45cc457d8bba 0x66460c4b99897e 0xb5c3a1827f0d1a))) (q (q (w 0x14dc25f8bdb0b3e 0xc2260cc5dd0aea 0x2222631c2df028a 0x16ec30a4b099612) (w 0x24c461746158c32 0x2b0439946198a6e 0x24c62f185c70952 0x319632887b71305)) (q (w 0x2a8405b8b4104dd 0x180c53e86110ffe 0x1842633c03316d6 0xb042a080bb1262) (w 0x2ddc17a883d0502 0x12a4396893d18ce 0x178c1958c650332 0x255c47b847d0986)))) (q (q (q (w 0x121c2e9832f11b2 0x30d462085f707ba 0x1edc32988e50c56 0x1d92498c651115e) (w 0x9c43db80b914c2 0x24c4477818d1883 0x27ec61a828910b2 0x9fa498c6510c56)) (q (w 0x96a632c1a705ee 0x712633c1c3181e 0x8124c1c983004e 0x9c405c89830056) (w 0x238c61d8a66840b 0x260e29b861909aa 0xe9429e84c914c9 0x238441c88ed1872))) (q (q (w 0x186445649839306 0x62c0be89ca94cf 0xe942648b969397 0x221c470883911da) (w 0x2a4c1c9830ba6 0x272c61dc2830052 0x816102817d0316 0x2e124acc95910f9)) (q (w 0x51426a89cb8582 0x214c42a8827074a 0xa244474b858512 0x26ac6174c6990ba) (w 0x215c1d2853709aa 0xa2460b885310aa 0x5b44fd89591342 0x6140c6818b02fa))))))))) (q (q (q (q (q (q (q (q (w 0x11a44bc86149357 0x31ae09d841f12f3 0x2bde3a285c715ed 0x14dc26a85a30336) (w 0x214c42a83a50ba6 0xa2460b8b8505fe 0x62c0c681851342 0x27ec4ac816d02fa)) (q (w 0x2e1c60b819a970b 0x174c14482c9059a 0x9ac4df8b5e98db 0xa2463587e918da) (w 0x21525afc537074a 0x214c4ad8b5f1302 0x221a636c3dd0512 0x1fb4635849d0a6e))) (q (q (w 0xe941ee80b70796 0x22144ad85f704e2 0x25646348b8518da 0x27ec2fb8931040a) (w 0x81632986510c96 0x1fb4498c0b704e1 0x14dc13682b118d6 0x221444383a507da)) (q (w 0x2d7a5c2c9fb12b2 0x256c429885507da 0x25644d58b850512 0x21625c2cc6913f6) (w 0x18ac5c28c350512 0x140c32986510c96 0x31025c2c20509ee 0x31063288c4d0ca2)))) (q (q (q (w 0x6fc0be818b1875 0x313605c870c9877 0xb5c17a8c59127d 0x9c44178c4d1476) (w 0x5144a1826d0562 0x313643e86531152 0x261c02e82350d15 0x286c0768377001e)) (q (w 0x2a4c08081310916 0x1dc433e87230d3a 0x29f420f87750ede 0x2ddc16680330fe2) (w 0x11f429b8c4d03c6 0x22a445688ab028a 0x228c43e87a11126 0x9b415886531286))) (q (q (w 0x1fda02ec271014a 0x15c42bb8789043a 0x286c5b28c6b068e 0x1dcc38c83a507da) (w 0xc2c3b8869d1672 0x1c8c23e848b0626 0x174c29b86110ede 0x2e4530875c8d17)) (q (w 0x1fb457c868a8f13 0x1e241d283ed18d6 0x31aa345c5370ca6 0x1ff43c4c3a507da) (w 0x194c29b868b11c6 0x2e453087348d17 0xcc301868b0f43 0x1a2e1588b77059a))))) (q (q (q (q (w 0x28ec3fbc0b90015 0x17434589311806 0x312a02ec27104da 0x192c02e868b8172) (w 0x9c427b8503097a 0xa0a02ecc411876 0x174449c0290056 0x17610289fb170a)) (q (w 0x1d4a102cc590c21 0xc44630494394c2 0x24f43748615067a 0x1f5438987150656) (w 0xe942fb83dd08d2 0xf7c3ea4a1b8992 0x107c0a089789527 0x2dc3e08a9312f3))) (q (q (w 0x14dc1d2878713b2 0xb045bb87c495f3 0x1f3c57c8b8596d6 0x24c416a4af993f6) (w 0x286c3ed4c03831a 0x5044bc852915d6 0x6345c283a5083e 0x286e5e883dd0a06)) (q (w 0x1f0416682c91805 0x2be43ec8a491436 0x1f843e587dd0fae 0x1944329805d0f9e) (w 0x2efa02ec9fb0c96 0xd0c61785a30332 0x1ba4391869d0952 0x1da43b787710d1a)))) (q (q (q (w 0x1f2a50dc53708fa 0x17459487d915f2 0x1f742fa83f50fae 0x2eda524c05d0ce2) (w 0x1bfc2ce4af98ade 0x178c1958af9176f 0x17cc25e8bbf8faa 0x1f5c1d287d908fa)) (q (w 0x190a601c7cf0fba 0x12942b7859913fe 0x1b5c3ea85e30656 0x11a4388871d0d1a) (w 0x104c16987c10282 0x14a429c86210f8a 0x2de43eb83a51806 0x1f742f984bd0f9e))) (q (q (w 0x1f6423e85f507ba 0xe945df42d38f96 0x19022ccc47d08a6 0x1f5c23586450b22) (w 0x189431185290b32 0x1f3c52487e105a6 0x12f459487d913f6 0x17d433887dd0be6)) (q (w 0xb4e02e8bb50fb6 0x25a22c8c0b90ea5 0x31aa169c2d30562 0x1cac2524599874a) (w 0x17962f2832b0182 0x1c7619586ed122d 0x245e0a283a51705 0x14e448b83f511d1)))))) (q (q (q (q (q (w 0x1ef43454969847e 0x6144b488408d17 0x2c5425e868b04e2 0x25a616b82f50066) (w 0x9fc0df868b04e1 0x22cc4478c6912d2 0x17cc2fa82d313f6 0x4ac062468b80ba)) (q (w 0x1fda4b4c2810c8a 0x314141802b0346 0x3124ffc96905f2 0x9fc524c28305f2) (w 0x17cc4ff8271037e 0x2e0e06683d893ff 0x22125dfc05d13fd 0x1182601c8530512))) (q (q (w 0x310c44144618e2a 0x310616786229877 0x2edc5d98529182e 0x300c1d28af90b2a) (w 0x11f42f1832b07ea 0x12f42fa828910ae 0x2be65da8c3b0be6 0x113c2f2812d0d11)) (q (w 0x1c7444445e58872 0x19042b784a50e66 0x11f41ee84530bca 0x1796444832b0bc6) (w 0x211c2f283f51109 0x2efc4ac8c3b15f2 0x2ed416989fb0d16 0x1742fa85f3097a)))) (q (q (q (w 0xa244ff88548bcb 0x2ca42f282d3110e 0xa2442b45e580ba 0x812345c8890d13) (w 0x25a2102c2b10592 0x17cc13681bf1492 0x1c342cc875c8e3b 0x31414181a30e6e)) (q (w 0x25a405b80b905f2 0x180c4c18a6692d3 0x9fc16b82f50066 0x9c40b681bf030a) (w 0x2ed42f98b2912d2 0xfd429b85d307ba 0x286c10249698bea 0x22243f685e30656))) (q (q (w 0x300c5af8599074a 0x25a44d589591876 0x2ed42ca82d313f6 0x18341ee85f3097a) (w 0x17d41fa85370ba6 0x25a615885e500ba 0x1c724c1c2f50c85 0x166238ec96900ba)) (q (w 0x2e439b89a10586 0x26ac4df826b016e 0x25a438e89591806 0x165416989fb07ea) (w 0x1742fa83dd176a 0x1e822ccc5e50a6e 0xbd45cb471d8f66 0x61413f883905ae))))) (q (q (q (q (w 0xe9438e8271037e 0xfd445584bd11c2 0x1664443828910aa 0x27ec2f985f50bca) (w 0x1666169805d1652 0x222c14489ff10b1 0x2f4c02e859905a6 0xb4e2fe863080bb)) (q (w 0x1666443828910a9 0x1796141812904fd 0xf4a38ecbdd0389 0xa2442747a18882) (w 0x281a4b4c8810fa6 0x1f541ef84411776 0x19743eb89fb0f9e 0x19c432b87e10bfa))) (q (q (w 0x1f1c2f087cb05c6 0x2f2a4d5c05d0fc6 0x14240c68aeb0b4e 0x286e1668a5293ff) (w 0x184c3e2841f0f82 0x281c3bd893d13ae 0x174c5c285fd0faa 0x26ac3ed89ff0fb2)) (q (w 0x27ec3c387c705c6 0x1f8432e87d70f96 0x1743f186710cae 0x27fe50387d49357) (w 0x1f842fe865d0fae 0x2e41384a498cae 0x28ec3a98a678316 0x2e44a14af985ae)))) (q (q (q (w 0x1dec49e8c2d04e2 0x1e1c5c28af91492 0x19c432b87e10f96 0x1e1e4d5805d0fc6) (w 0x250e261847d14bd 0x119a33dc67b07b1 0x51c23449ab874e 0x303c38e4a49874e)) (q (w 0x2a38ec17d0346 0x1c745338a5f9126 0x70a38ec50913f6 0x16a60d484b50b52) (w 0x268256bc4c315ad 0x166257cc74b0512 0x18542e985290932 0x14b4389893d0f32))) (q (q (w 0x1fb25afc13b083e 0x2d7a5c2c7e90512 0x62c57c4b5f92b6 0x2d7e5af8af982fa) (w 0x9c25cbcc210ef5 0x2d7c5c280b715f2 0xfb42fe8c3b0882 0x256453c8c691806)) (q (w 0x195c32e87870e3a 0x1744fd85090ce2 0x2164144888a8e3b 0xa240be874a8f0f) (w 0x2d7e1fa85f695f3 0x174c564885709ee 0x2e1614484d50a6e 0x16645afc50316bd))))))) (q (q (q (q (q (q (w 0x1964634895b170a 0x1ddc631495b92b2 0x305c019868b162e 0x187416782cb15d6) (w 0x2e163c3826d0562 0x1d2c01982cb137d 0x14e415f891705be 0x13544e28c17104e)) (q (w 0x300c6278b850b32 0xa2457c895b0cc6 0x256e3c38a7912b2 0x13dc57cc1a50965) (w 0x2c3c5c2c68b0ade 0x2ece26a8539171a 0x2ecc5dfc9710b31 0xb2c019860905d2))) (q (q (w 0x17844df817d0c3a 0xba45768c3a9767 0x2ecc4d04bcb908e 0x1744ad8a79108e) (w 0x27ec4ac871d0f0e 0x1c444b58bca9767 0x18cc349877e9797 0x2b542b981cf08fe)) (q (w 0x14e45e58915068e 0x178443f879d10f6 0xba4304813b07da 0x2c940198bbf108e) (w 0x26fc0be861d0596 0x2ecc11882411342 0x256456189c51056 0x1c744ad878714f2)))) (q (q (q (w 0x2a0a561c9fb00ba 0x17dc27b868b04ee 0x275c3b483f512d6 0x26844df817d0562) (w 0x1c743c38b771056 0x31a42fe88470bc2 0x2d7c2cc805d14f2 0x2b9c5c2863284ef)) (q (w 0xac4308876912d6 0xba44d085fd137e 0x14dc2e982770066 0x31a43318b5f0b32) (w 0x256c42385e11586 0x1e1c02e8a7913f6 0x2b8213bca670e3a 0x30ec4adc4c90aea))) (q (q (w 0x2ed43458b791806 0x256453c878704ee 0x9de38e805d13f6 0x2732345c3f90be9) (w 0x13c0e247878a02 0xb41974959981e 0x2a0e29e88f2865f 0x12da561c54b0c45)) (q (w 0x8c42cf4b8589da 0x61c01e4bb38a72 0x61e0d48b84807b 0x12325c2c3df11b5) (w 0x23525dfc47d0986 0xdb25e5c8ab12b6 0x19742fc4bdd91a2 0x1c9430b4c038a12))))) (q (q (q (q (w 0xe94264833c8c2f 0x30b62a78622982f 0x9c261dcbef018d 0x312e0578c438316) (w 0x21d24dbc657136d 0xb419848758066 0x13e601684f88663 0xdb2626c8c906d9)) (q (w 0x153c2ac4c5990d2 0x2c9e0558b268ab3 0x22125f4c55117d1 0xadc58a4c619866) (w 0xc762a9831c962b 0x9da5c0cb6b1701 0x178460d42778192 0x2fe62e98bf89837))) (q (q (w 0x145a01ec2510079 0x12fc52c45178ba6 0x14162828c5a94b3 0x298253ec2bd14f9) (w 0x13b43844a618012 0x1a8e44986a28e13 0x2d32045c13f0115 0xc2c3344b4d8fe6)) (q (w 0x25e616189788cd3 0x2cd230cc5d30c31 0xe4456a4b358bc6 0x2da62e98b6895ab) (w 0x295a55ac3911569 0xe4410e4a578bc6 0x66e2e9819a843b 0x1e824bdc39312f5)))) (q (q (q (w 0x177c2e647a18bbe 0x2f362e98bcc8b9b 0x9724c3cb21130d 0x15b212cc25900e2) (w 0x24fa12ec56506d2 0x152459945658582 0x141c4e6455b8ab6 0x24fe0558c528adb)) (q (w 0x9fc0b5822305f9 0xf7c5ca42238bca 0x2cce20f81410882 0x2152629c41b0c29) (w 0x126262dc8f505c6 0x1ac3a044998a8a 0x18d410c86308e83 0x15040b986ba98c7))) (q (q (w 0xb5c54b46bb8ba6 0x31b649189d698d7 0x1d2a577c57515dd 0x117a637c1950306) (w 0x181c21e86310b2e 0x181e1b484368b2f 0x31c640f895b1049 0x241c473865511fd)) (q (w 0x2244329888498e7 0x16e42e0861098eb 0x188c1c2862498ef 0xcba63dc64b18f3) (w 0x14dc24a4c7d880a 0x23bc26e88ae98ff 0x135c27188aa9903 0x12fc40e4c819902)))))) (q (q (q (q (q (w 0x23da641c81b103e 0x23ba642c4c509ae 0x320c64288ed0996 0x2b9657288529907) (w 0x204440b8c711039 0x15841b64c719032 0x29ae0c08a6a8ac3 0x21f4448895b1111)) (q (w 0x23ea642c8851116 0xa1c4424c8792b6 0x15362a685609913 0x66a2b0c5fd140d) (w 0x194c2fa4c8b874a 0x13d41984c8d87ea 0x223a647c35b06aa 0x3152648c823052a))) (q (q (w 0x100c23b4c938aea 0x325e0d5827e992b 0x23fa577caef1855 0x2082270c81f09c2) (w 0x203464cc8090516 0x32761ff832e9937 0x113a64fc9cd065d 0x192c3204ca18ca6)) (q (w 0x328e1cd839911a2 0x2f2e4768bcb11c1 0x77c0b3820104d9 0x78603d836b03c2) (w 0x12c2652cc2311a1 0x1b2a653c39b072e 0x8041398ca98172 0x7fe0f081d503fe)))) (q (q (q (w 0x80645287ad0de1 0x13ec0e185ad1651 0xa1c13f884e8de3 0x1bc440a8bfb054e) (w 0x7745bd81671102 0x1f4a153c36b00f6 0x232414b86f19292 0x15ac0b38881054e)) (q (w 0xd9c0f081ff03ba 0x786462807b06d6 0x1daa0ffc2cb04d9 0xa5446442a789e6) (w 0x7740b381fe8f5b 0xdac0f0855903be 0x62c36541e180f6 0x9b40be826d1957))) (q (q (w 0x32be081826e995b 0x2202656c2cb1959 0xbf413f4cb18516 0x32d600d86ca9967) (w 0x32cc65bc64d1845 0x2322659c07b00f2 0x32cc4278a471962 0x70a656c8c5195a)) (q (w 0x1922659c6710b5a 0xa5c3e94cb985ae 0xa0c13880d11977 0x23240e2828b109e) (w 0x15ac44084ff1966 0x1b2a659c36b06ce 0x15ac659817f031e 0x23141b58367195a))))) (q (q (q (q (w 0x9c41e58bd082ff 0x15ac0c7c18d173e 0x32b61b583670c1a 0x23146568a471199) (w 0x32ce0d18ca8995b 0x6ec138828b109e 0x32a41384cbd9546 0x6fc658884f0346)) (q (w 0x5fc65688c9197a 0x213a0bfc881118a 0x213a2d4c8c10b52 0x32ea654c8c10352) (w 0x175c10081c98392 0x114c3308be51182 0x183444088c9072e 0xfc43784201831a))) (q (q (w 0x133414585a88de3 0x6341cb86f10bda 0x23442ea81c9114a 0x232410088bb0caa) (w 0x213a0e4c18d1102 0x316453782018516 0x285c30888d10c06 0x15ac0e48759127a)) (q (w 0xd9c1cd860d0582 0x20cc294836b0732 0x22042d585ad1192 0xa5c52a87d28393) (w 0x22040e488cd0c3a 0x231465688c902fe 0x174449788cc82ff 0x23240bf836b0b9e)))) (q (q (q (w 0x32a20bfc815195a 0x1b2a0e4c5d70bb6 0x68c4f282710026 0x32c442745a9830a) (w 0x23140bf85ab0b52 0xf9445c45a9902a 0x12f40e485ad8bda 0xe542da850b114a)) (q (w 0x9b20e4c2530736 0x2ddc4348603124a 0x174c0e48759127a 0xe6c1ca85b5037e) (w 0x17f465241c984a6 0x14a42d481c88bb7 0x22fc2ac855b102a 0x726462817f0aaa))) (q (q (w 0x4c02780ab00c1 0xac40c2826b0382 0x258c2d6401380e6 0x229400986110ede) (w 0xe6c2da85db0a16 0x175c2e98253072a 0x4e15388c10982 0x17f462c8a6f11a1)) (q (w 0xe641b3839b0c06 0x6140e1406186d6 0x14a400985ab04a6 0x1b2a009c555117e) (w 0x4c40a42a782d6 0x15642ad81e10392 0x22e2009c8c502fe 0x2ddc43481c99606)))))))) (q (q (q (q (q (q (q (w 0x1944468865d1176 0x94c2848aa31102 0xac450b876912d6 0x2a8c32888d11242) (w 0x174c00988c90a12 0x15642ad8253117e 0x231440a817f0aaa 0x72444040138a52)) (q (w 0x1da44b582c710d2 0x5fe15885d3142e 0x4bc0e4c2430611 0xfd445c8ab3156a) (w 0x18cc245857b0626 0x1b5c391857d152e 0x1da43ba876f12d6 0x21a444082df142e))) (q (q (w 0x229423e85dd058e 0x12f427785071182 0x5fc45d865d0b6a 0x1e941ca839b0bfa) (w 0x5fe15885d3112a 0x5fc46886511845 0x5fe2ad85290406 0x80e3d4893304d9)) (q (w 0x4c462855902fe 0x15ac32b85f282ff 0x90e243836b06ce 0x213c2aac2871101) (w 0x2bc465782ac8ab3 0xefc138455b8596 0x9fc0d885a982ca 0x15642fa855b05fa)))) (q (q (q (w 0x195c12184ef196e 0xd9c243817f0ad6 0x231403d807906d6 0x5fe00981b303c2) (w 0x786149897d0fa5 0x5fc45f84fb1102 0x32d20bfc013118a 0x90e137826d17f6)) (q (w 0x232400982951101 0x109c23a401382fe 0x6040c886ca82ff 0x156e0a386768ab3) (w 0x32e22b5c0b70d31 0x25222d5c3990736 0x64c53b45ad82da 0x1a66165826e8bb7))) (q (q (w 0x2cc138817d1955 0xa5414b88150fa6 0x1c72378c8c91102 0x63c378489592fa) (w 0x251412b418f918a 0x13ec2d8807b031e 0x23141ca839b0de2 0x20520c7c0730026)) (q (w 0x1bc446281e1112a 0x22561608b6883c3 0x2cca490c93b0de1 0xb3443487f505be) (w 0x22ec10188b9058e 0xdac1b389210cba 0x23042ee86f1118a 0x18444a883300c2))))) (q (q (q (q (w 0x11f428388a5097a 0x63c45f84ef1182 0xa1c42782930fa6 0x1bc40f08509102a) (w 0x310412b418f918a 0xe541cd86570b66 0x4c462807b00e6 0x194449d40138de2)) (q (w 0x23340c788d104af 0x205414987d30026 0x1bc446281e10a12 0x13a465340139102) (w 0x7860628280831f 0x2202462c2d11781 0x248649d87d30526 0x2bca492c16515f9))) (q (q (w 0x5b430c492f89ea 0x2a8e057826a928b 0x65c30c81651615 0x4c1cb839b117e) (w 0x2fec3654ab382da 0x2ace137801b1566 0x189a578c287109d 0x9fc17e82ad0206)) (q (w 0x6c0cb816702ca 0x1ec03c826d04de 0xd9c00985950ace 0x22040d98af106d6) (w 0x90c490864b0406 0x9b40308ab28207 0x40c46682c115e2 0x22040d982031066)))) (q (q (q (w 0x6e419d88a48207 0x12c424a819909ea 0x1dbc35a87230976 0x1843088b610eea) (w 0xe6c2e98555109e 0xac44408245072e 0x4c29c84d70206 0x63e0c788bf02e6)) (q (w 0x23440a08c511171 0x196432587f51176 0xd9c0c788cd05a2 0x2204122892106d6) (w 0x9c20c7c1030026 0xa4c3e980b30ab2 0x63e440818f1066 0xe641cd8a6f15e1))) (q (q (w 0x44c05282708407 0x107c0a085770612 0x19f434e87f50b3e 0xeac1d182cd0dae) (w 0x5b40ba87750ee2 0x18643088a651066 0x80c434860316d2 0x324c46886531176)) (q (w 0xd9c23e85370ba6 0x24843d2838b06d6 0x40c1588881048a 0x4c0c788c10996) (w 0xa4c4b687d28227 0x22043d48113117e 0x80e4c88ae68227 0x2344434814105be)))))) (q (q (q (q (q (w 0x192c16587f51176 0x44c46682d10cb2 0x40c158818f1182 0xdac1b38881048a) (w 0xf3a081c9210026 0x40c3d6411387fa 0x63e07b80f28207 0x19aa081c1031101)) (q (w 0x14f4308419d833a 0xcee1668bc08487 0x1daa1c5c53b18a5 0x40c40a81a909ee) (w 0x15560d484ba8747 0x40c40a83970736 0x2e453086ca8ab3 0x9c408188150166))) (q (q (w 0xe8c460861902da 0x23021d1c01300c2 0x2e9c30c4567928a 0x1f4c05985591182) (w 0x4c1d188c9052e 0x3440e0406180c2 0x68c0b5828303fa 0x2bc05582d50d96)) (q (w 0x20540c6827104da 0x13c0e043a38206 0x1b2c0b5850503fa 0x20540c6826d00e6) (w 0x9b416a80b90206 0x40c40a818d04e2 0x2d40ef82a680e7 0x1ec1b58073059a)))) (q (q (q (w 0x20540c6827104da 0x9c465983a30206 0x22fc0818815031a 0x186306829b00c2) (w 0x1ce11f853d16e1 0x173c0c689711191 0x15d460c8b71117e 0xe6c1cc8a6f11a2)) (q (w 0x8fc30685950ad2 0x31645bb88330a7a 0x20541b5836700c2 0x23020fec0130206) (w 0xe5c1cd81fd0aaa 0x1daa0fec103102a 0xa9e08188150352 0x13244648c251149))) (q (q (w 0x12f415388c1098e 0x1834009859503fa 0xd9c0308c5914de 0x1861cd839906d6) (w 0x13dc2fb84031175 0x15944b488c90282 0x40c40a82e30516 0x4c2e98061109e)) (q (w 0x22ec5d488c883fb 0x15940a089690516 0x1fd40fe88d10b56 0x9bc5bb82c91066) (w 0x40c40a836b06ce 0x4c2e98061109e 0x7f600982710ace 0x20540fe8a09117d))))) (q (q (q (q (w 0x282440a41fd8206 0x18410042a78206 0x50450986148403 0x8fc16487f5083e) (w 0x194c419826f1176 0x14dc10088c916ee 0x308c2d582a7117e 0xd9c0fe85fd11a2)) (q (w 0x4c081881506d6 0x198c201896883fb 0x230427b8bb50bee 0x232432488d1162e) (w 0x18443b4896b0516 0xe641cd85d30a6e 0x183408188150b2a 0x1ec17d884f0026))) (q (q (w 0x21a4301807900c2 0xa9c45f407983fa 0x40c40a407980f2 0xb045bb883280f7) (w 0x5e2081c07b16d6 0x12c2001c0030d4e 0x25a20bcc8c109ee 0x40c03080790166)) (q (w 0x5f400540619102 0x62c551407984e2 0x7f633a86e28207 0x1a4a100c01d064d) (w 0xcac60b42a78ae6 0xd9e3558b0685f7 0xdae0308ca31199 0x17d21d1c9fb1149)))) (q (q (q (w 0x159e20185598cb2 0x1ec009895b0745 0x25f2009c8b906d6 0x4c0bc436b89ee) (w 0x4e03d83970736 0x22ec32c83f502fd 0x23341ca83990026 0x119a009c6f100c2)) (q (w 0x2c02030c46306e2 0x170c2dc853909ae 0x17842ef885080f7 0x5fe2ef888282f3) (w 0xdc627b84f51021 0xe5626a853716c9 0x28c21cbc42f1899 0x4c1b643998e12))) (q (q (w 0x23f42f188de86db 0x1f6009807c8737 0x1a8a1d1c0130ea1 0x4c4da45698026) (w 0x19d60098aa48b57 0x2882349c013138d 0x4c2a646a38026 0xc8e191836c8027)) (q (w 0xdb22a6c70f0631 0xf1c24b46a7885e 0x137426288ac8d97 0x2044261881c8dc7) (w 0xf9c46b46e38dc6 0x4ec23046f1915a 0xe941f68a330dd2 0x220c2f1888888c3))))))) (q (q (q (q (q (q (w 0x1dae2178b0c8ea3 0x220a2aec55d1619 0x194c47447a58bc6 0x291448447a98c96) (w 0xb5c13e47a98f52 0x1f4e5be81b08f5b 0x2cc23fac64d144d 0x236a40ac88b0a8e)) (q (w 0xf3a419c8f90bc6 0x6ac57e484f8642 0xebe1d7845e90d3 0x220627284db1155) (w 0x22aa452c4f317e1 0x22ba45cc4df09a6 0x22e645c88ef09b2 0x20cc2eb85d911ad))) (q (q (w 0x22ee2c684ba9067 0x22fe27985890969 0x230625d84f90965 0x23263f185df0fa9) (w 0xe6c2ee85df11ad 0x5fe0bf88908737 0xa82466c5df11b9 0x2c4448340f981f2)) (q (w 0x2dd463e84b691a3 0x5e60bc8a849243 0x211a1dcc0710771 0x215a4a2c8910bc2) (w 0x25a654385dd0bc2 0x18424b8c2451759 0x54407249b596de 0x284e023807c938f)))) (q (q (q (w 0x1f24e3c047138d 0x9fc14081ad0186 0x24ea510c8930cea 0x1c40ac4a318c96) (w 0x6a427b8920948b 0x224c33a85aa9243 0x2a160d584b68b57 0xf4128817b1365)) (q (w 0x5ee1e280e4807b 0x39248ec6a31239 0x194c4724a8787ee 0x54403e4aa38ca2) (w 0x154c2a28c4c954b 0x233646689088aa7 0x2ace48185df11b1 0x26ca578cc971365))) (q (q (w 0x21c01b4af38036 0x6a445240378682 0x229614988168683 0x2bcc1364b0b9106) (w 0x88a579c9bf04de 0x198a588c1a902fa 0x2cc62fb85f509de 0x26ca050c1110141)) (q (w 0x15a2088c17d0316 0x27cc3134b6f82a2 0x1ddc5814b7d8cca 0x318c1b286308eef) (w 0x6a463e8c04975b 0x3016037805097f7 0x3012611c5fd1665 0x24fc13882fd002a))))) (q (q (q (q (w 0x6544d94c058156 0x314e4788c258306 0x1dec49e8c599892 0xb3443a883f1606) (w 0x294c49f827111b6 0x2ac44688e7120e 0x31f61fe88c5120a 0x142649c0af1365)) (q (w 0x1bc08f80db002a 0x8dc4c88b02992f 0xb3c165883f10ea 0xa02651c2b1182a) (w 0xb5c3888c45988a 0x24142fe8b33128e 0x9bc46d84411946 0x20841ee88b10166))) (q (q (w 0x31f44008141120e 0xfec1fe88e7111a 0x31f608882709667 0x6a45fd828301a6) (w 0x25ac5814b339666 0x20d4581882897f7 0x2eb629e8bac994b 0x21de46e8b0310ed)) (q (w 0x2eb620a841b1759 0x1b1c18687a1112d 0x1b861c786e0994f 0x26aa06bc0d716dd) (w 0x45c1ea49ab827e 0x14f421e8364822f 0x82429a863306f2 0x17f450b8a971562)))) (q (q (q (w 0xb3443b82fd194a 0xb5c529893f0562 0x1d644b58ca7127a 0x231425083dd0eae) (w 0xa12104c27f0bca 0xf6419484b5127e 0x11042b087810dda 0xa5425e8823102e)) (q (w 0x23141ee82090bda 0xa0c05d85e51666 0x1d52104c27f05ae 0x9c44798183032a) (w 0x29fa142c5cf0ba2 0x2ac46282850412 0xa5440c42099666 0x82659982090653))) (q (q (w 0x17b414a85831035 0x2354581886e86cb 0x24f443b8ca51892 0x12d63ab875912d6) (w 0x65425a828506c9 0x9c449f82cd0016 0x2ac44983dd14a6 0x8240d58b33118a)) (q (w 0xca45998a7f07f6 0xfec43e42099666 0x258c3b3836589ca 0x9fc16b85610efa) (w 0x1d646108886896b 0x20ac4d085ed032a 0x21f415882cd09ca 0x6ac1fd8a5304e2)))))) (q (q (q (q (q (w 0x223c2e78883096a 0x824448880d110a 0x2ccc1ee80ab118a 0x9bc057800a8413) (w 0x9c225ac8930596 0xa5438d4583992e 0x12d417e8583015e 0x30440d683fb0502)) (q (w 0x255458148778506 0xa5440b880b0882 0x2ec069826f0596 0x302a43bc3dd10ee) (w 0x11044aac1410586 0x1f942fe85cf16df 0x21dc14a8823102e 0x29fc599820907ba))) (q (q (w 0x21de59983291666 0x218253fc0af1341 0x304416b84b515da 0x1104610caa90502) (w 0x221444883dd1106 0x325e4b586c710ee 0x318c099813f05dd 0x220c2208561128e)) (q (w 0x223c2fe85cf14fa 0x25ac49e8719192e 0x9d43ab87590ec2 0x1fb43ce887f07ba) (w 0x21dc44288910412 0x164c25841339666 0x65c24b8be90a96 0xd241a88041069a)))) (q (q (q (w 0x9c42c180db059e 0xa0c0d68c1104de 0xbf453f8281023e 0xa0460881ad096a) (w 0x136c2f6413f8506 0x6544d042098ba2 0x34c13882ef8306 0xd942f6413f827e)) (q (w 0x221c09f888f0b9e 0x21dc40681330412 0x9c2099cb3307ba 0x24640d4828301a6) (w 0x284a099c8930266 0x151c1b6413f804e 0xd3619587a08693 0x5221a8c8dd1166))) (q (q (w 0x118c22f810d0112 0xff446d414998c6 0x12d61fe880086cb 0x22322c9c3fd1041) (w 0xa5446d487787fa 0x504651826e9427 0x284c14a84b50166 0x2b7c5814b33918a)) (q (w 0x325e22082c910ea 0x12d40a08bb9128d 0x2cc195826f192e 0x23e448283fb1162) (w 0x2ccc5098441052a 0x284e1fe813307ba 0x173c599c1411815 0xb2441187e50bfa))))) (q (q (w 0x2b7c581880b0596 0x9bc220832b0562 0xfec05988171022 0x4cc509881d07ba) (w 0x239a2c9ca130b26 0x164c509c819052a 0x2ec43ab459387fa 0x824177888695bf)) (q (w 0x11041958adf192f 0x173c31c8766994b 0x9c2653c41f0c73 0x2cc441887d194a) (w 0x221440683dd07f6 0x21dc09985931112 0x5938b26 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163421384845592134983488684036),(9,15906676909),(16,9740205143287027277828),(25,16711630906),(27,54503702640835042062978554688285376516),(28,1459208065542299652),(30,74959784150756118559260792),(38,756688309946753156),(39,900803498022609028),(40,900812294115631236),(45,224496517633718386492145986908729745885438107503951876),(46,140204444033176),(48,12986944728738331992096),(53,14942214005766452543494),(57,2576175539736601717348068097490989),(60,92918665756804),(61,13134617770966043172905),(62,95668115996806),(67,99135754527523827993837585),(69,1062181872851422762905601449992),(80,28683330126454147512456834814838543505086860197911),(81,15827531609519291531283),(98,10604445847),(99,12215107735),(107,977381735259152537),(110,534850852836411352306643288212),(124,6368978701026023118460197177401373),(129,103365435662469),(134,14093884496544901898271),(135,1157564200911765568),(136,136350784594040),(137,1121517266648899732),(139,103367511432038939214995487),(145,10403119255),(152,703177749821822150881258446868),(153,76775312950216632231469174),(159,905319193217540233),(164,285878490688011993727982527165588757307594104149049350),(188,17047142519),(189,972885832146034824),(191,17046626368),(195,1040457421293019305),(196,8707908163811694452905),(199,10604470301),(205,309521886228262383120697229360),(206,886403455877045606089044189225),(207,10846928735012546469922),(208,10847144912193109418018),(215,1076460377775333538),(216,1035923583082487970),(219,108205022599515166275854406),(228,96716463925156081215733777),(236,1058448727910678691),(240,104465886855320),(254,12064467880474358890500),(255,16980074660),(256,1026932878649893029),(257,2576145825244878850845877811413024),(258,114857140193205128579154028),(259,71333560175304735051776163),(260,13872496543862459400233),(269,1053944579265757355),(270,2150175607069896720337866078683142),(273,9371783759591598489763),(274,131403183644834),(284,742796666782169733297973993489),(289,114852565098911132782395437),(293,2271823009066154195719340926566406),(299,140204444623001),(300,131953275011240),(302,1135039063399366828),(304,14499438109751106387972),(315,136901412855833),(322,138548398202997),(339,1052287421288860518264385323050),(348,777463219196379063835288641562),(361,14093884498194169970782),(375,15369281600),(381,812122821726079750340384202820),(385,20771662175342365051649850821608726588),(395,1459221259950268420),(396,12913288357382577635358),(398,132506520756425),(401,15705350341),(404,1008898683628683329),(406,179227241021511),(407,1638599),(408,1884359),(413,11611119769),(416,1148550411634270377),(419,106389641527148872540430368),(420,139104396091596),(422,103367843513969610502889545),(424,846827156577105484482138087512),(428,72846340934460285912662152),(434,119307280253014),(435,89162965020890133151481862),(437,136904701190297),(438,1917132),(440,1121524415822626856),(445,128452353245149422426816524),(447,140754468577477),(448,140200014766230),(451,13134626772667739963428),(453,14020088508101597700156),(458,2535603292889062664216875939471420),(459,1139547060871864440),(460,1040457419816509606),(461,17047535735),(465,1013405584475758726),(470,12396644407632368042000),(471,58492846981491014088483058670383988752),(472,12396716473473078755344),(476,1080987069898653871),(484,1153060607391924373),(520,15495814512753783824410),(524,14020088509750462349341),(528,8032775075259130370905942308388893),(538,1139543210634739869),(541,7140254967139149950700523096711237),(549,13503584176538450182190),(551,15034212510),(552,17047478430),(554,812122821726039217393512292360),(556,1157556508693053598),(560,2292152473993411412333976445231129),(588,1085496718383685796),(589,77380661380310575825158317),(602,977366891315003420),(604,9187550532425552830630),(624,9150666049826107293801),(636,15637995689),(642,15369576617),(651,107599010100150317097525289),(652,124826092412252982573097010),(655,126941712560545388294848554),(661,107598678099292685909925924),(662,106390084249006641569308697),(666,14020088509751536091181),(678,15053110669932885622814),(681,1117025214645706872),(682,1071983718196240553),(684,139104932864216),(685,1012664271464551554390421651462),(686,1139541013557977152),(687,1139538264442904745),(688,14093884498192760496190),(690,309521886338996882511407456288),(691,139104932864153),(692,100616119697552),(693,12550701213),(694,16712081609),(702,14093884496543895527471),(703,2271904730338006148787891343589382),(704,13503584177088541573166),(705,60453338393659774625562772),(711,1153061708111528111),(712,89070643617816),(713,628941247809582777973538283638),(715,63477776521382655778766344296101273688),(716,125356540198937),(724,14563991715),(725,1148518521636069520),(726,1253413),(731,9445818460807668302000),(738,1720444882952634419),(742,314471832443254149514489454647),(749,125906632155284),(754,12282282143),(757,13134626781464303018020),(760,140754200436937),(765,1139547611097399465),(771,1135036313747824796),(778,1711436585126035516),(779,107901241636127014692552764),(780,37783433377474536360345636),(788,1153060609002799277),(795,1720444884026638398),(796,314474553374930040517533818940),(820,22972247214591635689095172),(821,108203546859990918712041510),(822,14499438098204019703812),(823,212522434562944746281378621978594027842483066687766532),(824,140754200436905),(825,14610172612439680614406),(826,1148522920622030982),(827,15089787958356128956422),(828,14056963984600561680472),(829,106692057435979169445494806),(830,3547421),(831,15237560108917600305202),(833,3252489),(834,3318025),(835,3350793),(836,1035927976698978329),(837,17181909193),(838,3383655),(839,127006881923183),(840,14462598659850004201478),(841,105015240040582),(842,13208440776058035019846),(843,3481929),(844,16980074644),(845,3481959),(846,3481969),(847,3252501),(848,3350811),(849,1085464828318040198),(850,7140254967139149959708272107266117),(851,16980459741),(853,3252519),(855,3350823),(857,10957874945921974403120),(858,3547433),(859,3219755),(860,3350827),(861,309521885785355860172880551948),(862,3547437),(863,113945538629749841471488036),(864,3547447),(865,3383611),(866,3547451),(867,3383639),(868,3350847),(869,1062977070777999577),(872,1044928033423794309),(873,3023169),(875,3547457),(876,3187055),(878,3252549),(880,30830265051100522454581254),(881,1035937876733141093),(884,3449161),(885,3514697),(886,3514711),(887,1085496718383685828),(888,1035937872303824921),(889,14610298737421724516418),(890,15053020595190753755202),(891,3219805),(894,63477898215840277688793395428265082942),(895,111527760786504077349240902),(896,99438502518291394397257750),(898,14499618272979467206722),(899,2810177),(900,1040457419346722981),(901,10872717391),(902,109962035494984),(907,2892105),(908,3514721),(909,92369849450536),(910,136905372278936),(912,126035128867289459990167588),(913,3449189),(914,3121509),(917,108505446165401113207554070),(919,3449191),(920,139648849444990),(922,125355198283876),(923,89070911914012),(924,126454709911654),(927,855786744947376279),(928,13540261456164526620678),(932,10872717398),(933,100066430844982),(936,15436013632),(937,89070643478552),(938,138549337817212),(941,3137913),(942,123156175028320),(946,131952268050544),(947,13872514559910437724247),(949,139103926198336),(950,9372081033454781399241),(955,11843381705806361141307),(956,136905372737737),(963,16711983305),(964,309519165960682791220285775897),(965,8855464068462991482920),(969,94568872706092),(972,2535603292888472296343975930331168),(973,103367511472571335861411862),(976,12618144956902229598278),(977,1148520721598988442),(978,7986798656),(979,109961364316249),(980,1157562001888608352),(982,100616455241791),(984,564532698138107373520033136656),(1001,9445881510099382755490),(1018,1148557009375502556),(1019,10872856710),(1034,139104126632000),(1049,16644882551),(1063,990910678767403141),(1076,127005875265688),(1078,20771540473460427820876360792882413597),(1081,12282282007),(1082,12483231802),(1088,1026930674324283433),(1097,1499271),(1098,309521885896220999688992956457),(1106,92364748627993),(1116,1080989268317249641),(1117,1148547113099509926),(1119,9408924972108949561510),(1120,130857387237542),(1122,16979828889),(1124,139648178249752),(1126,139654889177207),(1128,139654620708983),(1157,16644489351),(1158,1008906380210020406),(1159,83571004678233),(1160,123158725075033),(1161,106389051204313617468227613),(1162,106389641527145573267013661),(1163,18777536198219978401174215792364224537),(1164,11342749830),(1165,94019318235268),(1166,72846303851795112734556294),(1167,1157540014005125271),(1168,1121523313090568345),(1169,3121529),(1170,100616388239512),(1171,14020088509751603200059),(1172,140754468831457),(1173,2150158270771006118228631549427716),(1174,292183169190877665041144479814),(1175,75264229359068208665256101),(1176,1343645),(1177,11611185286),(1178,11611046022),(1179,11611086982),(1180,900803496478572609),(1181,17181909145),(1182,3416445),(1183,12550643865),(1184,900812289283203097),(1185,108203214751036999385817126),(1186,139650191515712),(1187,106390084249006641569333277),(1188,1343641),(1189,15369314457),(1190,1148547663124029610),(1191,15369281670),(1192,115457101795695840444506167),(1193,115759001083088888255791126),(1194,309521886338924840862033125405),(1195,1044962120432017577),(1196,70125076996477583451422852),(1197,4685981958111478079561),(1198,15369470125),(1199,106390158035981836896362528),(1200,1071983720276500646),(1201,3449209),(1202,3137895),(1203,15369142406),(1204,139653413257335),(1205,3383679),(1206,15369183366),(1207,3137905),(1208,111225344864155832655814697),(1209,140754200355045),(1210,3121521),(1211,129757741351061),(1212,37782916796574630708518941),(1213,2576145827663652890332513010057222),(1214,16712007833),(1215,1153058409979617496),(1216,127558718529700),(1217,1153061708312830135),(1218,2150158270771006118235229424582662),(1219,500914421643819640010762882085025894088710),(1220,3137917),(1221,14966554779),(1222,3137889),(1223,2576168112700718175857000131002448),(1224,14130498728526183006240),(1225,1153058409174204585),(1226,1153058409308528856),(1227,110511187476616),(1228,120960776175769),(1229,1157564200911634496),(1230,12617678885),(1231,109962505527368),(1232,10872717376),(1233,129757943210185),(1234,1139547610493493449),(1235,900812845280428104),(1236,1139547611097276585),(1237,106389051217824415410790417),(1238,127558718398628),(1239,136904567357641),(1240,797230050293841964),(1241,136350314561656),(1242,2535603292889062664220725840674864),(1243,1139547611097170093),(1244,136904768561305),(1245,136903694819497),(1246,136902687924377),(1247,12617851043),(1248,3416421),(1249,3023205),(1250,16979959977),(1251,7969898749689559416977),(1252,855784545857069206),(1253,309519165813032273039031902240),(1254,16712007881),(1255,106389051208817216625811481),(1256,91820294979716),(1257,13134626775416653520932),(1258,14020088509750529458235),(1259,14020097521898190503981),(1260,11342610566),(1261,11342651526),(1262,15348236069760230293592),(1263,1148557009375518910),(1264,16979959972),(1265,8560329682331811217544),(1266,1085495065156329608),(1267,140754468831325),(1268,1139543212447015081),(1269,16979959971),(1270,6198840157635393396776),(1271,103365704179860),(1272,139099832082580),(1273,1139547061341757560),(1274,1121482629146919048),(1275,1148557009912398040),(1276,77380661380308376802107568),(1277,16711753897),(1278,66526963769408),(1279,115458024155419723283546136),(1280,11342684294),(1281,140754468700317),(1282,140200283398294),(1283,14093884496543493054526),(1284,15369314452),(1285,9297996750854388424749),(1286,1148557009912299708),(1287,20771479616322655426023469252228661254),(1288,12282150975),(1289,1117015864165269569),(1290,94905362591999278646181930),(1291,14020097521899197530172),(1292,111225344855152483302244369),(1293,1417373),(1294,13872496541113680330839),(1295,115457101755155197662519358),(1296,1148544910854660240),(1297,1085496718383702214),(1298,77380587593335932066791632),(1299,1153060609002873052),(1300,127558718136453),(1301,127008962584740),(1302,309521886523486867637536489532),(1303,7708197100478817945883887129821220),(1304,140204713123993),(1305,99136086609449551411879961),(1306,12483207226),(1307,63145550647122476612680803369643114532),(1308,12483518615),(1309,104465886945443),(1310,77380144848943669944123561),(1311,140754200305817),(1312,1153058409174204617),(1313,106389641527147773028802592),(1314,1008902534604243100),(1315,139104932995241),(1316,106389051208817216156344337),(1317,2454463750953957205017653802631204),(1318,127006345191593),(1319,15975173135897138167840),(1320,140754200355017),(1321,1540253),(1322,1540249),(1323,279805582334304714428468559919),(1324,108203546837467422882717769),(1325,114852565098911132782731324),(1326,14020088513050473963580),(1327,12282249348),(1328,100616656674968),(1329,2535588436701712380475322606780464),(1330,2535603292889062655211325952065584),(1331,1384581),(1332,125905088127045),(1333,11611168925),(1334,12282150951),(1335,1148548761762881719),(1336,21104030021520729889866434026722926628),(1337,812120101421584147896101642248),(1338,1144052860529148105),(1339,102815948374164),(1340,139650191573017),(1341,114852638899398225428971549),(1342,14020088509750864994333),(1343,89070710726720),(1344,136905372663977),(1345,9298185895994377142317),(1346,1044962120432017571),(1347,1013397887357452424),(1348,2393581853172072248880866102132804),(1349,21104030021522241047149961163525660732),(1350,1148550411701772486),(1351,12618253054838158581830),(1352,3088753),(1353,684600475647549464),(1354,1153058409979633880),(1355,14093884498194169839678),(1356,103367511445551387431854150),(1357,837764099160416317),(1358,14093884496544566927454),(1359,111225344855152483302449200),(1360,1080989263283986477),(1361,1157565308677783648),(1362,6420192104062886551686),(1363,1035937876733272169),(1364,12618253054838561243223),(1365,14094388937636923261046),(1366,21103644591356310488466182758950109190),(1367,144294679154193265947890597661805279051782),(1368,14020097521899197399100),(1369,139654083829872),(1370,2576128491667288936085706539925510),(1371,13872496542763753201752),(1372,12752183431),(1373,92369177813047),(1374,111225344855152482161532973),(1375,111225344855152482161369129),(1376,15827837888383175671830),(1377,1153060608600219836),(1378,140754601893951),(1379,18611443541021799205431631442608496683),(1380,2576175539736601708340871392927804),(1381,140754200436967),(1382,139104932995303),(1383,12617883811),(1384,1116981778567045240),(1385,1157564209166270528),(1386,2576128492272046993798200480104454),(1387,108203214751036998446268454),(1388,14020088509751603519580),(1389,14093884496544566927422),(1390,136904701649097),(1391,13909376508015984435270),(1392,38387453524891685003911241),(1393,9372026982013452738758),(1394,115460680734267067421147190),(1395,14093884491596093177915),(1396,1212477),(1397,1121526065091354788),(1398,14093884482798926413883),(1399,2576153255909015721329265832493092),(1400,9150625496539746828408),(1401,136352059695224),(1402,1035928530884796566),(1403,111527945280968611299368996),(1404,1071984270166532259),(1405,12819038359),(1406,12282282136),(1407,12282167335),(1408,881448370804924729788666847273),(1409,14093884482798926438459),(1410,19275996696640531701773554442528407620),(1411,119688341966159519812812806),(1412,8377209608874264539275074346868800),(1413,11274993689),(1414,15705145408),(1415,2576168112700828914875934930616368),(1416,9371986423225238495395),(1417,138550076285052),(1418,138542827675707),(1419,14093884491596093202491),(1420,128656552034344),(1421,14093884494345543311407),(1422,1720444884832141391),(1423,1585320401054588960),(1424,1657386792259280944),(1425,106389051208818866430148639),(1426,139100905013276),(1427,89070979162136),(1428,140754200338601),(1429,107598678076773038303813667),(1430,94565583691817),(1431,103370168164022413370785879),(1432,9372081033455251226840),(1433,2535603292888472296341775363571741),(1434,15237474524030059462678),(1435,9335137999115062149160),(1436,1657386792527921231),(1437,1585320401323098191),(1438,15369281580),(1439,1008910226822627356),(1440,1080967821934297116),(1441,115457101795695841518247991),(1442,402943173672859391269022351191967659212808),(1443,15369347225),(1444,1071984270166646947),(1445,8892402627246401446051),(1446,386269332112014665571836854288),(1447,1022595903178195618166320455778),(1448,1153061708514549982),(1449,107598678072269438676475945),(1450,15385147574505182036028),(1451,95118829846592),(1452,11611119680),(1453,12214149145),(1454,34155991723240808589426696),(1455,136904567431337),(1456,2535603292889062637183731960750121),(1457,15369347229),(1458,2535603292889062664220725840838716),(1459,14093884496544365551703),(1460,309521885896220999688657412137),(1461,102262970523709),(1462,2393581853172072248880866102132744),(1463,2576175541550101068678864344457245),(1464,2576175539736601717350269737992240),(1465,2576168112700828914875934930878544),(1466,136904701575337),(1467,12550774953),(1468,17181909217),(1469,128654404575399),(1470,636377956317400507415432495224),(1471,127558718357673),(1472,12483272765),(1473,846786653651262990049712742409),(1474,1116958684795838537),(1475,1135009372893569078),(1476,1153060609002873020),(1477,139104932864188),(1478,314473646385435442613838135344),(1479,140204713124056),(1480,139104932831421),(1481,1139547609755222164),(1482,2576168112700238546999185020272672),(1483,14130777986340447813677),(1484,2576168111189487141387865214869552),(1485,136905372737689),(1486,1148554810352263366),(1487,1121528813735936164),(1488,124825944770731003712446486),(1489,16980582625),(1490,1121528813736173784),(1491,1212453),(1492,140204444491929),(1493,111225344864159682825420845),(1494,34894767858756870447681650797719772444055082385453),(1495,140754200109225),(1496,15237542081323072151622),(1497,111225344864159682825412653),(1498,140754200354985),(1499,2393604140929220610521119094079558),(1500,13023932792477925957702),(1501,115759001123624583504257097),(1502,136904701681880),(1503,107598678076772488548261924),(1504,12617752729),(1505,2576170576490284032236265043787782),(1506,2941257),(1507,9372081033455855206553),(1508,127005875314838),(1509,69521647352055065318662244),(1510,44734867498205647991488604),(1511,118757188673605),(1512,136904567357609),(1513,140204444623017),(1514,499749),(1515,38388006967746293205008420),(1516,8412553061708635938874),(1517,38388006967746293205024816),(1518,139653681873022),(1519,118757994471560),(1520,103367511472574634463518793),(1521,1153061708514517151),(1522,1148550411634647238),(1523,1459221259950268425),(1524,1139543212379906244),(1525,108203214755541699262816303),(1526,1148557009375559900),(1527,972864940955304072),(1528,1148550411701772454),(1529,106390158035981287140491293),(1530,106390158035981287140098077),(1531,9408924972660920221830),(1532,1711436585059000380),(1533,15237582615368918638651),(1534,105015105847459),(1535,1416267480067549217976298903756539765817999366),(1536,108312969625734),(1537,1121528813467664553),(1538,628933993295393865969215676553),(1539,1121523314097316009),(1540,114852638899389979091763229),(1541,2535603292888472296341775027798045),(1542,136904701305001),(1543,1044928033423917201),(1544,127005875265686),(1545,990902432094724249),(1546,9335169497916993634367),(1547,812122821726079750339444654148),(1548,55313042283376089710239792),(1549,11437553315291882373142),(1550,115154538258862062290378790),(1551,14056991003448674394150),(1552,34897165363108396403097997967716735327102613250112),(1553,2576175540340474227745190119456797),(1554,136354811125880),(1555,6715389530693245444150),(1556,13208440776058035019814),(1557,107598678099293235598630948),(1558,1153060608599883949),(1559,13134644792563942072356),(1560,140204713124072),(1561,1157562008532287552),(1562,1157562001888510016),(1563,1157562001754292288),(1564,1026915280624582705),(1565,7969813179097481904264),(1566,9482747944760381505580),(1567,77682671163477045294276657),(1568,140754468831405),(1569,11342610565),(1570,124828601462182081221820503),(1571,5756068766866727477272),(1572,14020097521898190544941),(1573,11342651525),(1574,136355146989688),(1575,1139510772624703516),(1576,5132066180989867623318502043418656),(1577,136350515789924),(1578,314474553079809160784839671856),(1579,139649319477374),(1580,940909389345702686136524611629),(1581,9371972910221762240575),(1582,5756068751471416713240),(1583,761199057607786520),(1584,1157562000948854848),(1585,14093884496544902397999),(1586,140200014897321),(1587,72544109249848856219533476),(1588,138550679928857),(1589,14094172729670303137886),(1590,13909417057455933194285),(1591,125906296545334),(1592,76775645018635406199291944),(1593,9482743415871583944800),(1594,1157562001888378944),(1595,1711436585864364092),(1596,140754468577468),(1597,1148557009912176828),(1598,136350784454776),(1599,881451091183207301929778053156),(1600,1080989268317118505),(1601,1080990369708310633),(1602,76775645018635406198628416),(1603,623991297720491002931641507913),(1604,123151745212457),(1605,309521886228262392466546065456),(1606,17114800353),(1607,9187451440589568508040),(1608,138549740404857),(1609,1116981778298609784),(1610,75263934305763912938946713),(1611,113645115014319898578386985),(1612,1116992774420832296),(1613,136351657033768),(1614,136904298930375),(1615,16712007879),(1616,1157565308678693022),(1617,42041865872259392767150020275116253216),(1619,314474553374930040517198053405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472573,get4 s2472573 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472573 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20944488295120d 0x2b522c9c3fd0b26 0x21de319857d0af6 0x21aa0a5c14b1549) (w 0x18d43048865069a 0x2a962ab8348869b 0x13341958adf0bd9 0x220a654c87d194b)) (q (w 0x2bc1384cab8882 0x133426089a6995b 0x173c2e888f2995f 0x22b426c88ec9963) (w 0x2a5c1a84caf995e 0xb2c508896b0d8e 0xf743ab80b304de 0x21bc0cc894286a3))) (q (q (w 0xb7c13e886b10ca 0x25ac1a8834d05ae 0xf743ab86c70d1a 0x164c0598271031a) (w 0x2eec5818a3484fb 0x32c44d388d50596 0xf7413e85ed0ba2 0x9c40c68caf04de)) (q (w 0x9f609985930166 0x312443882cb11f5 0x1d644b5893d1606 0x23b42e885ed0eae) (w 0x1d221a6c8d71076 0x32bc1a6827d0882 0x5f40c2818b031a 0xf74059826f04e2)))) (q (q (q (w 0x9f61fd85930266 0x164c13e80b318f9 0x5f40c5874884fb 0xd462608678869b) (w 0x9f401480d313b1 0xf7465440d38b26 0x11041fd8883111a 0x34c09988891106)) (q (w 0x17444a5888684fb 0x5f40c589a090cb 0x2234432827c90df 0x67a069c59301a6) (w 0x1d7213ec66d0d52 0x9c4432c17d0316 0x34e06985930166 0xbf2438cbcb11dd))) (q (q (w 0x34a4a5c11f148a 0x1cec2c040d387fa 0x14e42998705134f 0x12444e982170626) (w 0x270454c8943094a 0x1d5c3ac86c70d1a 0x23d42e8847d0bda 0x5b40c2818d1086)) (q (w 0x133419580b304e2 0x233c45083dd116a 0x228648388df11d6 0x228233cc6790c25) (w 0x4cc2c988fd07f6 0x268a069c3fd01a6 0x2442b4413389fa 0x1f92048c0e101be))))) (q (q (q (q (w 0x9bc49f82b11666 0x11041f085fd0b9e 0x1a6414a88171046 0x14a409988b08b27) (w 0x2a7430a832b11fe 0x25ac49e83d311e2 0x1c4438985d30d8e 0x17f422089470f32)) (q (w 0x13f41a94713883e 0x131428b48a1863e 0x22844788a1188fa 0x2a7423288ff073a) (w 0x1dcc4b587230e32 0x22862fe87690ede 0x14a429e813311fd 0x2284624861511e2))) (q (q (w 0x107c3898b851162 0xb1c400883f0282 0x2414137893f0562 0x208446d84410d32) (w 0x128406983310b26 0xe1c40d45938166 0x20441e78311063e 0x1dec5dd84131382)) (q (w 0x11041f08141172a 0x1f9430482df1606 0x5b414a880b102e 0x164c06988c504e2) (w 0x13044d1881a8e27 0x285c2f68529097a 0x2eec49e89631022 0xf842e7877b0efa)))) (q (q (q (w 0x205c4118b030882 0x9bc15882951016 0x1c4e05985930e26 0x231465181411001) (w 0x23c42e98a7c9143 0x20fc16681931002 0x9c4450890518b2 0x2c0c3bd893d04de)) (q (w 0x2084059887511b6 0x1fb22c9c5930e26 0x24fc44782b1194e 0x133c441869904de) (w 0x1c4e2c9888d101a 0x244e03089131309 0x2bb451ac2d7165d 0x8243ab86c712d6))) (q (q (w 0xf8413882ef110e 0x1c4c43088830882 0x2cc2c9888d101a 0x164e509888485df) (w 0x15141b642ef85de 0x2a18ec133063a 0x2ec60847138306 0xf3c00e800b07aa)) (q (w 0x1e045ca86ed0826 0x182416f8b030282 0x231440582710fca 0x205c22088930d32) (w 0xc9619287129427 0x275c209881b079e 0x2c0c3bd893d1562 0xb24166880b100e)))))) (q (q (q (q (q (w 0x9bc1588b330fca 0x208c2fe85cf04e2 0x205c22083e11426 0x34c14a881d1126) (w 0x15bc31b471385de 0x1c4e05987129427 0xe7447f84e70b5d 0x15bc294853d11e2)) (q (w 0xb4c30a89d708ca 0x1b544b5893d0e32 0x1cfa36ac6cd0d9e 0x741e7860703ba) (w 0x9fc0d681ab1366 0x1b5418482d70502 0x20fc0a0841f046e 0x110449f82c71002))) (q (q (w 0x228448282b104e2 0x181e46d80b304de 0x2d1c4008c0911e1 0x24f462c883f059a) (w 0x21d416f8aed0ef6 0x228433089050c0e 0x2cc138826f0562 0x1c4c47c882111b6)) (q (w 0x3082303c2ef01a6 0x198622086c712d6 0xf843308757192d 0x2eb2330c0b304e2) (w 0x1c640a48a170a6a 0x1d643b0896b127a 0x325a0a4c5fd0eae 0xb3441546d587c2)))) (q (q (q (w 0x24f453d87ed0292 0x223c2e786d50eb2 0x9c413782b10cc2 0x220c22083e10166) (w 0x1e744068889111a 0x324303887f10f6 0x6543ae414985de 0x5260a4859285df)) (q (w 0x20d4417895b1079 0x198633185f48c0f 0x322a36ac2451831 0xcac4a94713848a) (w 0x20ec417856107be 0x1caa450c4411082 0x1cae4a183df0656 0x158e2b1854f1619))) (q (q (w 0x1424a9cbb10ed1 0x252c03880e5069e 0x5942f2827f05fa 0x9c41e7801d0016) (w 0x17dc0598b930d32 0x34c4a5c8c51126 0x11f45b44a458292 0x235c46a883514f7)) (q (w 0x21ca558c8dd102e 0xf7c1ec88738332 0x23cc459832b1286 0xf7c1e94b3391f6) (w 0x23b44558bad8656 0x228443989429813 0x3024624882f1076 0x24f4376869b1666))))) (q (q (q (q (w 0x2c0c3bd87810efe 0x182416f8ab10882 0x12f449f82cd0066 0x2cc13782b10bee) (w 0x23742fe8ab090e7 0xf4c38383089143 0x66439547078c5a 0x1cae140827f0176)) (q (w 0x1cac16b89910c69 0xf7c0a082370e0e 0x200c4208ae10656 0x208c47d88f31166) (w 0x1c444a346358882 0x30241ef81410d8e 0x1f9a383c8ab0ff6 0x26463f287fd14f6))) (q (q (w 0x20444568a7b105d 0x174c4c8895507be 0x21cc31a85fd0e0e 0x9bc15888a10882) (w 0x18d62fb84bd0166 0x222444385fd14f5 0x18d4415880d186e 0x9bc13882b11266)) (q (w 0x165427d85070166 0x12f45228b310cc6 0x34c2fb88930bea 0x24dc41b46358292) (w 0x13ec470847d112a 0x2cc425e866111c6 0x291447485fd0bee 0x18d440c88850f5e)))) (q (q (q (w 0x20ea0a4c0d30292 0x1c244f146078c0e 0x38a31ac1a909da 0xa448c40e382b2) (w 0x198605980e104e2 0x1e2383c6970ebd 0x198401f80270166 0x1e60698149007f)) (q (w 0x107c3b782051009 0x15042468bcd0e46 0x24cc47e884308fa 0x23d44848b310ba6) (w 0x25f44b6894b097a 0x9bc0b68295120e 0x34c41280b304e2 0x1e444888eb0f7e))) (q (q (w 0x2112069c0d3007e 0x1c6a0a4c2e305be 0x15fa330c1950306 0x5940d747af8726) (w 0xcb20d7c4b70962 0x64438d41fd83fa 0xa1c14a885a865b 0x211c147888c90e7)) (q (w 0x264664d88a190e6 0x294a00cc019064d 0x228464c49e385a2 0xff4558c0d3148b) (w 0x2ccc450880c9667 0x156a599c3fd01a6 0x65439c455b826e 0x6041034c098306))))))) (q (q (q (q (q (q (w 0x2e2632b8b88840f 0x2e543bd830716a9 0xc0a183c5fd152e 0xc0e2fe830705fe) (w 0x1cda183c4f51371 0x195c4bf47378302 0x3ce09280f296ab 0x6bc571854b15d5)) (q (w 0x2bc5ab412589d2 0x210415b8828835f 0x10cc5be8a029053 0x34c4504a0385a2) (w 0xaa407982ac95c7 0xab6059869881e7 0x209c42c82cf136d 0x1b5c1848237048a))) (q (q (w 0x1fa43c18141056a 0xcc0a488c51606 0x34c1438851055a 0x141c40849b79562) (w 0x244c32b83df0bf2 0x8fc0e7823d103e 0x5043c6880f1026 0xcb4135420b8416)) (q (w 0x82c40389eb059e 0xc2414f82a101d2 0x23143f28141056a 0x1e0436b86c50e32) (w 0x1824581825f0f06 0xab440b80330882 0x26dc40482e30166 0x82e5588b3301a6)))) (q (q (q (w 0x312442a8c6f04e1 0x286c413432d8166 0x2b943bd893d065a 0x21742fe893f0292) (w 0x1db4425432d81a6 0x217420f830307be 0x2152181c2870882 0xc0c2e9876d98de)) (q (w 0xcb43f4885104e2 0x34c143885d0166 0xc0e1058ab11666 0x173459884a31039) (w 0x1054050827907b6 0x204c30986110836 0x110412f85fd101e 0x24f43c186c50d82))) (q (q (w 0x15843c086ed0ef6 0x9c2050c82305c6 0xcb640d82798cc2 0x2dac40b80a10ba6) (w 0x2ccc07b893f0066 0x202410588231562 0x28618180d30166 0x166c40d8133103d)) (q (w 0x185423285d30a52 0x24f438c83090c26 0x1dec3c088110dae 0x11042b08c230f06) (w 0x50420f82c3102e 0xb8c2fe80a10fca 0x82c18188091046 0x205431340a181a6))))) (q (q (q (q (w 0x284571880c8267 0x222c61b897e8417 0x268c30d83ce8607 0x11962a5855c87b7) (w 0x290418f850107b5 0xcbc0928c8487b7 0x1834181859507b6 0x16f424a43039106)) (q (w 0xc444e083db891e 0x20ac1e7877b0a72 0x2e440b682e915da 0x30dc25e8887059e) (w 0xc0c137827110c2 0x2cc15685f512fa 0x82c06988471666 0xc0e05088830c1a))) (q (q (w 0x24cc23e8b691055 0xac44b684bd110e 0x1e7c137827112fa 0x2eb2247c0b3111e) (w 0x222224ac7810dda 0x17f4105880d091e 0x2cc40508303111e 0x286599820b0606)) (q (w 0x2064069828710a5 0x1d2a050c0a1110a 0x82e16589bf1896 0x18da181c1a5096d) (w 0x9ba247c3930722 0x15764df84a39926 0x26822cdc4d90bd9 0x2af2081c9bf0206)))) (q (q (q (w 0x173626a8539074a 0x27a230dc5391719 0x17442cd474b89e6 0xd1c42c874b10aa) (w 0x2eec38c896310ae 0x50458187810efa 0x82c2208c4f108a 0x166e42d88511096)) (q (w 0x2aa23a5c2b114a9 0x1e0402589970dda 0x243457284410b36 0x524422860910a2) (w 0x306a105c85b0416 0x142c05d81c70332 0xf7c458804b132e 0x73c07488ff1226))) (q (q (w 0x8b411e823f045e 0x1c641848a150542 0x1e0436b86c10d8a 0x97c581883f0f06) (w 0x11040a082cf0c12 0x236c400855d10ea 0x231c44e87b91406 0x82c17186990516)) (q (w 0x284069874b0166 0x82e1fe803e838f 0x25f20e3c0a1038e 0x166e5e3855d8a12) (w 0x1b06059879713b1 0x1b04059828b18f9 0x28406981c70b36 0x71c3cf89da838f)))))) (q (q (q (q (q (w 0x128419841c78142 0x1a344b586fc8d83 0xa2c44246fd8aea 0x211606981c710a6) (w 0x284422820b11cd 0x13dc18141c7838e 0x21164a78a2a8607 0x217c448828b120d)) (q (w 0xf6a486c1c701a6 0x9c44e0891382da 0x14e418483110d9e 0x187c4218c3f079e) (w 0x23d40a08a55059e 0x201416c82b51206 0x12f443c865712da 0x2cc156893b118a))) (q (q (w 0x183448683fd12fa 0x217c44888eb0f7e 0x217a156c0d3038e 0x71c44880d30516) (w 0x2ba40558804921b 0xa1c41249978586 0x2434483859b136f 0x71c42f8891055a)) (q (w 0xde41ed40d381a6 0xd2431141c786ea 0x3ea156c657086a 0x1a1c37d41ef83de) (w 0xdd610a84a68693 0x19dc56a86fb075d 0xb444df8b2686f3 0x1f121d7c2d104de)))) (q (q (q (w 0x5f462f4435846e 0xab616882ac8b37 0xc3c18584931131 0x29ac05a871a8d0f) (w 0x1d9237dc7e5100e 0x6c48d40b5816a 0x2266137826d1126 0x702486c2771011)) (q (w 0xaa248dc5e50d46 0xaa601982cb1132 0x2c9a44cc9890c1d 0x29ac56849db94d6) (w 0x2ba44ed87c493d3 0x276e16187c10582 0x6c5bb89bf0f25 0x2ba45b5826d0df6))) (q (q (w 0x1bee15882c10586 0x20024aec2c712b9 0x1f7a4f4c83f13d2 0x2412501c293052a) (w 0xd1a50dc7e1052e 0x60438d4a41931a 0x1e4a558c8070322 0x62e0c2817d0316)) (q (w 0xb1c3e24ab19562 0x2cac0e94abd8f92 0x8601081b883a7 0x65c289801d191d) (w 0x11f42628b0095a3 0x19860c6866095c7 0x2b9640582c90fc9 0x275c2a0872513a5))))) (q (q (q (q (w 0x2c9e088882095d7 0x13a435b81d310a9 0x7dc42b85730d22 0x14f45648b710472) (w 0x17dc32e84bd10b2 0xb9c17282df147e 0x21343ca82ff0602 0x228449f87e90806)) (q (w 0x2bba0e9c2e30292 0x2b42172c1730a72 0x39423983a3035a 0x1d540578195002a) (w 0x17dc0b2865d037e 0x100c13f8a3f0ab2 0x12fc62a41bf9572 0x197456542e78aea))) (q (q (w 0x2dd464e895685ff 0x6a457e447389ee 0x1d56589826c8d6f 0x255e186830f0949) (w 0x17f456483051719 0x4f609e81c8860b 0x128a0e4c50b06b1 0x7fa1acc2cf13d6)) (q (w 0x301413f44a38cc2 0x14400580710356 0x100c0a980e5002a 0x17da55cc9491126) (w 0x2cce41083710806 0x2d5e0c881811365 0x2ef2527ca4f0ec5 0x19742894b6b8806)))) (q (q (q (w 0x2b5a5bec5f70bea 0x2302536c68d14da 0x8fc5d548c18352 0x2eee55d87c69723) (w 0x207a5e3c8a11041 0x2172602c859050e 0x30864118c1b850e 0x30fe42b82871039)) (q (w 0x313e5dd871d0fb9 0x65c62cc01501c9 0x317e0d681ab0746 0x70a368c6d112b1) (w 0xad41014c6f8346 0x1b543ec420385be 0x1b563f087dd0fb6 0x32160c881810ec9))) (q (q (w 0x1ca1b3c367033d 0xffc4d740738582 0x322e23e8894935f 0x9b264bcc8311de) (w 0x201c1668c999562 0x2c744b78b209937 0x327649f87fa92df 0x9b40c881810e69)) (q (w 0x328e41c87fb059a 0xc3e185830f0915 0x25240df82c70ea9 0xb7c171803310ba) (w 0x1bc063403385ae 0x1d560c88a76818f 0x296242ec2870f8d 0x296a4b2cadb12ca)))))))) (q (q (q (q (q (q (q (w 0x9ba52cc7e113b6 0x1ffc5a089bf016a 0x296e355819e816b 0x8c0af82e306cd) (w 0x1a344b5866b0c66 0x1da41248235071a 0x285c5eb82e716ca 0x12fc2ba85370bfa)) (q (w 0x1b1c5478a6c86cf 0x14344d2466b8656 0x29b632c8b28934b 0x9b405787370fcd) (w 0xac44ed826f1782 0x176a39bc2c30582 0xb0c41f887513d2 0x27a6126807c8bb7))) (q (q (w 0x6253bc359107d 0xfac5c240198706 0x81e16382068707 0x1b824a1c5e31285) (w 0x2d6c48646e1804a 0x2d062e98c7e921b 0x2e820cec5dd0339 0x178c24a4b858bc6)) (q (w 0x1bf62ee86fc892b 0x28ba5d0c2cb15e5 0x177c6114a2f8ba6 0x2eb62f18bac9847) (w 0xb9248dc8931235 0x12fc57742e5898a 0x2a2e2648a8a95df 0x1442094c1290b05)))) (q (q (q (w 0x2cec1bc451195a2 0xb9611d82e486f3 0x27822c1c5d31515 0x23143f249e19562) (w 0x157e276855e9517 0x11ce23986631769 0x2b464b98b6b0cc5 0x2dae25e89b91901)) (q (w 0xaa616b82df0551 0x2e8616f8ba110e9 0x9601280230951 0x2c3c3a182d7169d) (w 0x1cc29e85bd0b3e 0x2d3e2ba85dd0bfa 0x16f42e580f90c25 0x24f434d8199094e))) (q (q (w 0x1dec3bf82230d8a 0x2b9c10187530f06 0x9c43e480b905be 0x2d3c3e2819312ba) (w 0x1f742658575048a 0x17f4306862b0daa 0x3e64ed85dd0942 0x2b3a36ac65d16f1)) (q (w 0x2e7a573c7c5157a 0x13ec2fb83cb0306 0xb7c4b589fe96f3 0x322c3098ae70ed2) (w 0x1d4c5bc87d90ba6 0x118a4ffc5fd0172 0x1f5419584411772 0x2b9e2ee85f707ba))))) (q (q (q (q (w 0x1b5c54b813d10ed 0x1da43ba82df12d6 0x322c309853f157a 0x1f642e9847d179a) (w 0x27fc1378ae709f6 0x1b543eb8141083e 0x3e42b687cf09a2 0x1f343c285dd0bfa)) (q (w 0x132c5a740f993b6 0x110424a413d846e 0x1f3c3eb87d5140e 0x4f43ee856d0daa) (w 0xb343e487c505be 0x3e43e08a530592 0x325a07cc5fd0fbe 0x12842fe81b3027a))) (q (q (w 0x20f46428270892b 0x315449a883890ef 0x125443b8575048a 0xb0c25081b31906) (w 0x259c07c80b31126 0x259e07c88930166 0x21dc1228c191945 0x3e40598967092a)) (q (w 0x1d9409e8792892b 0x9c40c18193032a 0x4f607c80b3092a 0x322a24ac893126d) (w 0x20fc6298793898a 0x2e6c0598271092a 0x177407c80d3027a 0x1d4a07cc5fd0c56)))) (q (q (q (w 0xf4a09ec0b910d2 0x232419c8335156a 0x9c40b68b410faa 0x1dbc3638723027a) (w 0x15e41d083a90ed2 0x31540cd8a590ae6 0x2ef427187d90ba6 0x18ac56e83f50f9e)) (q (w 0x1f343c285fd0c1a 0x1f6209ec24513b6 0xfe44b987cf0e26 0x4f459887d70cc6) (w 0x17f4306862b0fba 0x2e5c581413d93b6 0xb2416687c90f8a 0x174c4aa87c114a6))) (q (q (w 0xe8622089db0bfa 0x169c2c28323092d 0xe843ec84b10753 0x327c2f983dd0faa) (w 0xbfc2778b310fae 0x18ac3ef87db027a 0x149a09ec0f90c1a 0xdb40c0871384ba)) (q (w 0x104212873902ce 0xf6c1888c8f079e 0x15bc1ce876f0e46 0x14dc62a8a650c22) (w 0x6cc47b8b7d048a 0x17dc25e85fd0c1a 0x2cc138816d0806 0x1ec41a48778ba6)))))) (q (q (q (q (q (w 0x1c8c31985df1566 0x184c3b4876f12d6 0x39404a8c950826 0x1f4228856f0746) (w 0x179425d82d705e6 0xcbc62f82d504fe 0x21dc56e8ab91266 0x18340d9862b0ba6)) (q (w 0x9c413788930bfa 0x2c3a1d1c4030166 0x9fc25d82d70ade 0xcbc41c8c5f0a7a) (w 0x91456e85df1266 0xe8c47788ed11aa 0x17dc25e80b304e2 0x17f40d984030e6e))) (q (q (w 0x2ad463543a39126 0x2142bc827f12d6 0x234423f876906e6 0x1cc5b08c5f11b6) (w 0x9c444a89d70d76 0x20fc2e984d70e6e 0x23c412280b307ee 0x23fc3dc88f9092a)) (q (w 0x6cc31583a3113a 0x224c09e80f90bfa 0xe8c449896c8747 0xd942fa43a3827a) (w 0x28433185df11a2 0x18340d9862b0746 0xd9459843a3827a 0x2e6c05085df0736)))) (q (q (q (w 0x2042bf43658c56 0x7dc109851d0892 0x1af43198a970612 0x1dd416b896b0dae) (w 0x275c35d827f0ed2 0x6cc4788c5f0a82 0x231c3dc88930bfa 0x20fc11b816d11f2)) (q (w 0xfdc46d88d1184a 0x2cc138862b092a 0x112646880a08103 0x16541b287370102) (w 0x183407c813d0746 0x1f3a040c1b30c56 0xfe43ea80f992b6 0x1a6c57f8c28827b))) (q (q (w 0xaa43ea8a1f0efe 0x1f6428087ce8747 0x17dc3ea83a312b6 0x4f65d187d7027a) (w 0x9bc167843518a1 0x1f043ea8141077e 0x1f7432b82ad0bea 0x4f65d187d7027a)) (q (w 0x9bc1688c5d18a1 0x1f5c3ea88690b22 0x2b343ee82451746 0x1f7c3f0813d0fb6) (w 0x16ec5c6413d8102 0x6fc172853905ae 0x9c44798b131082 0x12f4059896d048a))))) (q (q (q (q (w 0x100c2b385f71202 0x18ac2ee80d31736 0x270458041bf9126 0x2c3c3a285bb0b8e) (w 0x14e425d856f1722 0x24cc019884118be 0x23cc12288cd065e 0x9c433184bd09ea)) (q (w 0x25f41fe896d1202 0xd9447d80b31276 0x6fc44981b30c56 0x252a019c081027a) (w 0x18ac019856707fa 0x1882019c13d0366 0x186c47f865b13e6 0x109c61288f1098a))) (q (q (w 0x8dc31585dd01a6 0x18ac1fb8448837f 0x12cc1a2832e855b 0x179417e822b0976) (w 0x309400e8c5f15e2 0x23440698427079e 0x18240df88f9055a 0x9c434c8c1510ea)) (q (w 0x2cc1ac8a7704de 0x4f401987bb120a 0xce31581b30102 0x1644040ca090fb1) (w 0x1f5c3ea8a610742 0xd9a09ec3dd07ea 0x1f6a0dfc5d30bba 0x1f643ee81bf16ea)))) (q (q (q (w 0x4f42fb8bd10a12 0x1f5209ec7c313b6 0x30343eb87db12b6 0x1f845238ba30fba) (w 0x1f0c4fd87cf027a 0x1ca09ec0330fbe 0xcbc4038c5f0d1e 0x6fc40e84f51266)) (q (w 0xd942e9881f0cc6 0x25b401f84bd1036 0x24ec1fe897d04e2 0x18ac30686fb0166) (w 0xab6449813d0066 0xfc4118ba31295 0xcc31582ad07fa 0x234403c42ad827a))) (q (q (w 0xab4410803f07ee 0xce3158033027a 0x20203cc9e30f81 0x9bc16687c513ae) (w 0x1dec3e0893d016e 0x1f544ed85611846 0xfd43eb83f90f9e 0x4f62cd81fe8103)) (q (w 0x1f245818a41189d 0xebc3e08141027a 0x1f3c22080810fc2 0xfd41fc87d70faa) (w 0x1f0c3e382e307ba 0x2f443ec408190ba 0x1f0c5ba87db037e 0x2a043ee42ad93b6))))))) (q (q (q (q (q (q (w 0x20442e87c3055a 0x1f3c4b287d4855b 0xd6653689a50fb2 0x1f5c3ea89fb01f1) (w 0x1f743e4860906b2 0xab43f085fb027a 0x1f0c0408b750fb6 0x1f7c3e382e310ba)) (q (w 0xb9c3b640818066 0xb8c42c8271048a 0x215207cc0b315d2 0x3014143824517b6) (w 0x309a09ec1b30066 0x9142658b8d168e 0x4f460285fd050e 0x2040d9803301f2))) (q (q (w 0x1af439181d281f3 0x5b43ba876f104e 0x9bc1388611058e 0x316c42c85d30a6e) (w 0x17f4315814905c6 0x2ffc428413d95d2 0x215442b8add1096 0xa1c42688490f2a)) (q (w 0x1b5409e8ae9048a 0x1b540d98c050166 0x2b446048270827b 0x18ac36a80f9027a) (w 0x204059860d0066 0x4f6598896881f3 0x18ac30680f90142 0x6cc04083fd0066)))) (q (q (q (w 0x6cc2b38c2081f3 0x5240bc80a08293 0xcc31581b301f2 0xdac42b40a18102) (w 0xb8c62d8809037e 0x1ecc4ec40f98c56 0x2ba40df881b0293 0x2ffc40b41798166)) (q (w 0x1da44b5848f047e 0x174c2fe85370c22 0x201a0e9c80f0f1a 0x207459981d3126a) (w 0x5e40598ae90f1e 0xdac3da89d883a7 0x74c40d42ad8166 0x2ba407c8179055a))) (q (q (w 0x2cc13c40f98166 0x3e61fe80f917a2 0x1b5407c803f103d 0x4f406940f987fa) (w 0xff4315860d01f2 0x1ef44ec882281f3 0x202209ec0b30ace 0x34c2f0896906d6)) (q (w 0x18ac05080f9027a 0x21ca050c0810066 0x2082019c0a10066 0xcc05987bb13b2) (w 0x24a2019c0810142 0x1bca040c65b13e6 0x18bc25240a194b6 0x20604088fe81f3))))) (q (q (q (q (w 0x216a058c0b1109d 0x1504538413d850e 0xf9c46941798ba6 0x2cfc52941d387da) (w 0x30041e743598ff2 0x21a405b842904e2 0xd9e2fe8b6e86cb 0x1d921d0c2930065)) (q (w 0x29841d1c9d90172 0xfd44498b7d0daa 0x23941b388d8875f 0x32438e8818886b) (w 0x1c7440b44498066 0x10d4064844906ce 0x174c0df803303a6 0x11264a98c48886b))) (q (q (w 0x236405a832b0882 0x2d62ee881f11ca 0x1fe40bc80b7174d 0x112464d435986b2) (w 0x2c2c3f2832b0882 0xd642ee80c90e3a 0x130c23e81bf016a 0x6fc1d7843503a6)) (q (w 0x2d601980c90942 0x159416b862f165d 0x1da436385fd00e6 0x13542e98537142e) (w 0x24d405c873880e7 0x235c53080731076 0x1bc440e839b0f6a 0x1c6a1acc0c90c56)))) (q (q (q (w 0x21a440389350172 0x205c2ef83e700e6 0x3241ac86b70f1e 0x1adc17f881e80e7) (w 0x28043fe42ff875e 0x1f921acc81d0f6a 0xd6435b878f06ca 0xfd417f80730272)) (q (w 0xd9c47140738192 0xd9c40b435991ae 0xd661ac8c0d1032 0x2c0c1b2c9891891) (w 0xb2416688751076 0x235c3fe88e314a6 0x2b945fd8768875f 0x1f9464d8a531892))) (q (q (w 0xebc6068819102e 0x2d403981d306b2 0x1ce1d085d30066 0x3240df871d115d) (w 0x22b205ac8110066 0x1cc40880b5181a 0xa2440440738742 0xb2452940b584ee)) (q (w 0xe8405a803286b3 0x1c5c1a1407380e6 0xe8437d40b588ce 0x30e45a7407380e6) (w 0x1fdc49a43af9072 0x13243d98a61075e 0x23b44558c0311de 0x1e021d7c3f516ea)))))) (q (q (q (q (q (w 0x316c0608adb1582 0x23b419583af10aa 0xfd46018b7511de 0x177c2fe80c90c56) (w 0xebe45588d507ce 0x18ac38e847310e1 0xe8440d83af0192 0x1cc01985990066)) (q (w 0x21045bb887480e7 0x1d0c3be8b91162e 0x15d434a868d0e5e 0x1adc26a88fb0656) (w 0x23cc01980c905fe 0xe8441188dd1166 0x11cc64342ff80e6 0x23a438e862b1202))) (q (q (w 0x22cc01980c905fe 0x1cc1d0882311ba 0x1ce039803318d2 0x1b1c34680f907a5) (w 0x24045da8c8681f3 0x23a4459862b0cc6 0x201c11f8b4e85ff 0x257425e83af903a)) (q (w 0xa4c2fb8bbd103e 0xebe1d7881e886b 0xcc1fa8ba50869 0xa24486443580e6) (w 0x10d601984350893 0x106415080e9141d 0x129c2de85cb060a 0x1c6c18482230332)))) (q (q (q (w 0x1b1449e869b0272 0x1dfc3f280b90dae 0x64c49a87830ef6 0x17742ba8adb16c6) (w 0x203c40e881f075e 0x12f41d088130f1a 0x18ac2fb8893177a 0xb7c2fe80730066)) (q (w 0x1cc5d28875056e 0x2e92111c43507ea 0x88c224430587ea 0xfd40398bd10066) (w 0x2ec33d852c8447 0x206440e84410656 0xa4c58582811022 0x20621cdc62b0736))) (q (q (w 0xb5c1cd43af8526 0x106614987e48737 0x294a1cdc3dd0736 0x10d607b829315ca) (w 0x20621cdc3590735 0xa4c58588111846 0xa6c21a839b0832 0x2d9c4c6852c8737)) (q (w 0xebc45285fd0882 0x11cc21a841888e7 0x12c42b7829b07ba 0xe6e197839b09d2) (w 0x112221ac4830949 0x2dc13c439b8736 0x206440b8c230fca 0x21d416f82931022))))) (q (q (q (q (w 0x88c03980330736 0x74c1f188a684f3 0x198a0e9c1d31152 0x13a44ca84b10752) (w 0x31c427d85f68737 0x18ac197839b0526 0x88c039803304f2 0x17dc0c6898084f3)) (q (w 0x1c74331439b8a06 0x9e4064862b1652 0x88e03980330446 0x9e611183a11045) (w 0xbfa039c07316be 0x9e446e80c90e3a 0x1ce019822300e6 0xcc111c2931041))) (q (q (w 0x1da217fc07304f3 0x2ddc41f8c4901f2 0x177401983e70656 0x293447c84c308fa) (w 0x241445888db05ae 0xc4c05040f980e6 0x2efc2bd848b02e2 0x11f4261857d1286)) (q (w 0x2842aa88f88143 0x2a5c31984470ade 0x1dbc346896b0e46 0x20fc2a08c490ed2) (w 0x236c468832f16ee 0x22c4463889d0c56 0x1cc48285d30bfa 0x23c407c82750366)))) (q (q (q (w 0x216a050c2ff00e6 0xe8601980f98512 0x26ca050c0730142 0x9c41d4c0b914c2) (w 0x2dc63e4473830a 0x216c2398af305aa 0x32405082ff0512 0x15a2050c0730066)) (q (w 0xb042ed415582aa 0x13c12d81c08907 0x31427f81d700de 0x68c4e486d102d6) (w 0x257413880b91366 0x1cc01980c9031a 0x21d416b82ff0142 0x11cc41f41d785be))) (q (q (w 0x1bf43668309047e 0x1b4425e84ff11fe 0x26cc40081a30272 0x63413880b9016e) (w 0x23e419580330192 0x75c46d832f030e 0x28403988b105fe 0x2b6c2be824a83af)) (q (w 0x96e15b84828497 0x75a17fc0b91365 0x1cc48280a104b6 0x1122039c0730742) (w 0x181c41b40a18552 0x1cc050803283af 0x2bf40b287f68143 0x96e136826f1126))))))))) (q (q (q (q (q (q (q (q (w 0xaa616580c90892 0xe8605b82d104e5 0x110458181451481 0xa4c40b881f1032) (w 0x2aba239cba303a6 0x2b8454c83d90af6 0x2b3440e86e30656 0xe9c1598309045e)) (q (w 0x18a42338061100e 0x104c36b86ed0e32 0x2c0c5ca87830f02 0x20642ef81450882) (w 0x204c3c6880f102e 0x11cc32b82931036 0x25043048ba303a6 0x1cc01982a910ea))) (q (q (w 0x25ac50940618142 0x96c0928c708553 0xcbc1658b891716 0x12c41548710824b) (w 0x207c638834709d2 0x1104408832f0c56 0x492154c8171032 0x496064862b0526)) (q (w 0xf9c40c81450551 0xa4c5d188171022 0x2e542098a268553 0xc1440c81450882) (w 0xf9c2ef82a90cae 0x18241498811102e 0xcc030812510ea 0x9da030c0a100e6)))) (q (q (q (w 0x49606482cb04b6 0x8fc30d891711c5 0x75c26a82b30a72 0x271460386091796) (w 0x75e5d18277065e 0x20bc159823f0611 0x5143c186d7138a 0x75c45388a91606)) (q (w 0x284019812510ea 0x28603980611746 0x112453088930745 0xcc03080c90142) (w 0xb2c1e486988143 0x18452380a0824b 0x186030839b00e6 0xea44ec407384f2))) (q (q (w 0xcc06480f90f76 0x2082030c07300c2 0xae2039c29315e6 0x182407484450b8a) (w 0x3a603980328143 0x75e16482c70fcd 0x207464185d31591 0x206c411878b103e)) (q (w 0xcc14989fb15ba 0x1843bc82b100c2 0x156213cc061135e 0x9e6030827907fe) (w 0x182154c5fd14b9 0xae6315827914ea 0x3144182c23f103d 0xb3c0a2856d100e))))) (q (q (q (q (w 0xcc1498b0b1032 0x27ec15c827900c2 0x89c0f0427980c2 0x26b203bcafd00ee) (w 0xd4c04a804d002a 0x24ba026c31f06ae 0x9b42fb8afd00ee 0xfe4280804c83c3)) (q (w 0x3240f08448809b 0x1841fc82790066 0x7844fd806083c3 0x31340d181d883c3) (w 0xc6c249816d1366 0xd4c02187230622 0xed428581c90ede 0x20fc47f854113ae))) (q (q (w 0xcc4163847d037e 0xb7c526887511f2 0x174c03083f305ae 0xac41498821120a) (w 0xcc144885b00e6 0x68c4d9404383c2 0x9c40e180b90393 0x142c088c11103b3)) (q (w 0x159418488ff045a 0x17f41ac88010272 0xa2442d85d300c2 0x1b5c02182931042) (w 0x1cc15889d70eea 0xb540f089050066 0x2084500807303c6 0x7843dd80330526)))) (q (q (q (w 0x142c12981d88087 0x2c4447c81bf11fe 0x61413880b91366 0xac4021883f16ee) (w 0xa4c039885b1042 0x184019862b0512 0x18ca021c1e1120a 0x9b20dfc62b11a2)) (q (w 0x23c20ecc2c716ae 0x88a021c1e10086 0x184113c0330a0a 0xd9a021c1e10086) (w 0xd6440088db07c6 0x239c2e982df10ea 0x78401989050086 0x9e42b088da84f3))) (q (q (w 0xb044eb876912d6 0x784482804311ce 0x2c4412588f88573 0x26cc18481310106) (w 0x25ac36b867d0202 0x1da43ba80a50172 0x200453e8271083e 0x20841668875030a)) (q (w 0x18ac149807303b2 0x24142fe88c70f72 0xcc02188e7028a 0x174c13c81e1107e) (w 0x10e0f082b9120a 0x21d44008b570ad5 0x20fc02182b70586 0x3e40f089050572)))))) (q (q (q (q (q (w 0x78447881e10066 0x10c0f082268087 0x2e84111404380c2 0x20e02181e10066) (w 0x20fa098c2cb0c4d 0x91411f8821138a 0x23e42b788c083b3 0x1824101896b037e)) (q (w 0xb2c18488750d9a 0xa4c03988210562 0x4e40f0808303b2 0x10c04080430066) (w 0x1ddc43a408183c2 0x78460a82cb0612 0x4e446d80838086 0x23fc02181d90066))) (q (q (w 0xafc07481e111ce 0x30b41cb41bf83c2 0x6fc41f82cf0c4a 0x10c0f0862b0cca) (w 0x20c1168110837f 0x1cc410850b11b6 0x78403080330526 0x20e1f1895e80e7)) (q (w 0xcc09c82bf00e5 0x1ce0df81e111ce 0x1cc41f82cf01d1 0x1ce04081e10086) (w 0x200407482d10085 0xcc07c81e100e6 0x12c4f2407383c2 0x13641f285ec8103)))) (q (q (q (w 0x142c04040e98ba2 0x20a41608a0a8103 0x2c742fe88ca81f3 0xa24224885a8223) (w 0x14945bd4139852e 0x7661128642837f 0x22dc44b87ab1309 0x1fe03f86e083c3)) (q (w 0x6c2101c2f504fd 0xedc51e407780ee 0x89631d87128447 0x167a113c013093d) (w 0x8b611f8b911506 0x2352125c6ed0f35 0x1fd213cc6110ba6 0x22fa15cc5510d96))) (q (q (w 0x14dc3c443318352 0xe8e3e98afc86af 0x70a1d4c5a915f9 0x1e8a1ffcc0f13d2) (w 0x107c52144739316 0x4e00989768907 0x9aa0c9c19304e2 0x6141678b8f0792)) (q (w 0x7643d143c98c96 0xe4c3a0858083b3 0x124e6508648891f 0x223a24ac15701a5) (w 0x149617a890900e6 0x2a1a296c16504fd 0x6f404d45518166 0x19d40b281970376))))) (q (q (q (q (w 0xb3414082831126 0x42e084810b1472 0x6ee44989d10505 0x6f605b889313b1) (w 0x9741c4894d06d9 0x2640d881db173a 0x4742b4438980e2 0x2c00e838902b6)) (q (w 0xb441668107020a 0x9bc138889315fa 0x4160de80b706b2 0x223459382930fbd) (w 0xa5c14a87c282b7 0x203414c87ca8713 0x180c3c943898712 0x18543018bd88aab))) (q (q (w 0xee40d845598c26 0x6b40ed43b98a22 0x97457e83b9129a 0x540ca865101ca) (w 0x310c13885f50bee 0x54072815a83b7 0x76e52f81db04e2 0x1e4c19788bb11f1)) (q (w 0x2c9c33a88f1138e 0x14b40b2818302b6 0x20fc482860304e2 0x76c0048875111a) (w 0xb3408383bb06da 0x10a42188a530592 0x89212ec0b70866 0x14b40b381830ca2)))) (q (q (q (w 0x76c12e82710bea 0xb242148433016e 0xeec5298107059a 0x15620edc43106da) (w 0x20cc64885ed1246 0xcbc48888bb154e 0x59433a8afd138e 0xa1444985e90a5a)) (q (w 0x540728388844b 0x253c44982250016 0x2dc138889313b2 0xac421484330826) (w 0x294c08382cd0592 0x76c218836d0776 0x2fe429a883883b7 0x20ac15d8860844b))) (q (q (w 0xc1207cc0f9111e 0x28e4084425d846e 0x56e1c4815a850b 0x65c29682f70296) (w 0xc9c1be810b037a 0xb2444981db0032 0x9c400e826f059a 0x271c0624305816e)) (q (w 0xbe433a8283077a 0x2dc138852d02ca 0xc1460083b99126 0xc1605b82711126) (w 0xb344fd83b9032d 0x2dc138801d04de 0xbdc0a54305860a 0x6ec296811d018a))))))) (q (q (q (q (q (q (w 0xdf408581bd032e 0x76c1828019064e 0x9bc16682c91126 0xc9405b8271003a) (w 0x6644980b704e2 0x424091838101e9 0xb2464683fd020a 0xb340cb8017079e)) (q (w 0x644a789d904de 0x2dc138889303b6 0xe040918108803b 0x5540844105829a) (w 0x101c08280f5018a 0x35c14280da820b 0xcbc00e810481af 0x65c00a801701ae))) (q (q (w 0x224c4a789d9059a 0xb2400c83cf04e2 0x7605b81db04de 0x35c00e83f902b5) (w 0xb240cb8015002e 0xf3c4ec826f059a 0x224c0ed8019129e 0x1d5a00ec0b704e2)) (q (w 0x204440b881d0cd6 0x32c414a85ed1036 0x180c53d40db954e 0x2184443880d1112) (w 0x2a9c06d888f1056 0x180c11b86ba81b7 0x21d441f88f11042 0x20cc06d888d120a)))) (q (q (q (w 0x14c02f836d1176 0x304c1fe80d7065e 0x19d41418afd01b2 0x253c00e852d02ca) (w 0x641e789d907ba 0xac416482d1059a 0x76c13782711126 0x242c4ec4019816e)) (q (w 0x162428a401d9322 0x203202fc4b70976 0x35e443882b02e6 0x28ba06dcc3b01c1) (w 0x1cc41540e18a82 0x42e20f8678820b 0x2f0a041c0831105 0x52e3188637041e))) (q (q (w 0x2d6a0a6c3891119 0x59440687cb15fa 0x2cc437801b1342 0x56e4ad888282ab) (w 0xbac14f82130c65 0x2a741e885ec8377 0x1c7c4b5868d0d2a 0x220a0dec9c10eb2)) (q (w 0x3ac33441db8656 0x1de03b8afc841f 0x622109c4650c41 0xc6c1b641898a06) (w 0xa7e2698b40850b 0x1bca182c5710869 0x17b218dc6150836 0x11041ec43259522))))) (q (q (q (q (w 0x77e0ef816a86fb 0xe0629e82c50c29 0xb1c13781af04d9 0xee649f87ec835f) (w 0x20ac30682c501f2 0x107c1dc8860877b 0xee630886150c06 0x218415e8bc10fd9)) (q (w 0x6be15883bd035e 0x25b444343b98772 0x22121dec79f0ba6 0x285c1dc88911752) (w 0x34a1dcc3bd035e 0x6d460e43d182fe 0x2f5c17385750552 0x1de4448888b0bba))) (q (q (w 0x6bc18388891752 0x91c119898485cf 0x91e4a280d28467 0x101e518856707a1) (w 0x20ac43e83a516c1 0x22242e38181060e 0x54617848d1342 0x9c406d880d02da)) (q (w 0x22140d783fd13b2 0x1c8c4be84bd077a 0x30d429b83b90ede 0x24ec4b688870c56) (w 0x223c05983d10f3e 0x110c1194431880e 0x10ec352831314c6 0x170c183887d074a)))) (q (q (q (w 0x2d04246852b1112 0x5b4406841f185e 0x9c401f87ed1106 0x1c8c38c84310032) (w 0x1da43b787730d8e 0x12f444385370772 0x24ec4be896d186a 0x22141e8862b077a)) (q (w 0x1e7c3ce887f10f6 0x223c0d783fd0166 0xb5c5ff43b9880e 0x24d462f8b2d04fe) (w 0x2f5c173888910fa 0x220c0b6880d110e 0x9c401f888b12da 0x1e7443f887b1736))) (q (q (w 0x6bc1fe80b30f3e 0x2ea44488407111e 0x31c02842e78772 0x11c42a880df002a) (w 0x31e0598271079e 0x31c1888ba71681 0xff4059836b060e 0x6744ec880c818f)) (q (w 0x25f425e80c71112 0x1dbc3468723147e 0x2cc3cf82a90ed2 0x223c1738847035e) (w 0xee45d48891080e 0x15d41de89b4818f 0x222429e823b0996 0x2f445de882b101a)))))) (q (q (q (q (q (w 0x17f40d783fd168e 0x2ea44488407111e 0x31c443419d8772 0x1b5444540c7833a) (w 0x1fb2063c3b9018e 0x16543c486630032 0x1da20cec8850c1a 0x5e44eb847d1612)) (q (w 0x67461a85fd0882 0x26840c8882b0a82 0x2034443816509ba 0x221443e894f15fa) (w 0x1e7c1fa83f913b2 0x9c40b680c70f96 0x17bc1ee826f0562 0x25ac51a8560833b))) (q (q (w 0x1f2c1f687690d8e 0x2e7a0d7c441018e 0x220a173c1550796 0x17dc61b82e7033a) (w 0x6ba0cec88b09f6 0x221c4eb888302fe 0x30dc2b6819d10fa 0x20ac3288c3518c2)) (q (w 0x5fe445865701f2 0x211c14682771019 0x31c3e5817f035f 0x91c0d787ca82ff) (w 0x9b40aa826e848f 0xb9e16487ec84ef 0x275c3b987190105 0x67406387cb110e)))) (q (q (q (w 0xd643f6841f0276 0x20ac61a8c61186e 0x6bc06387cb02fe 0x1fb2041c0c70f96) (w 0x20c15882c514a6 0x9da041cc371056 0x2d64041417f8562 0xfb465587988107)) (q (w 0x15b4443887d0ba6 0x4ec20f85fd033a 0x30d40bf80830fda 0x31c3e58c3718c2) (w 0x327c02640839116 0x20c328824682ff 0x17d4041c88b1866 0x1604253419d877e))) (q (q (w 0x13ec15c897e848f 0xdae565888a8573 0x2bea1dcc5f11115 0x191c44843bd818e) (w 0x6c421c84410452 0xef4296872b04fe 0x222c27d8887110a 0x6741388af50ea2)) (q (w 0x1f2c441828d108e 0x17cc4068889018e 0x17d41fa836b10fa 0x67644586710772) (w 0x672146c5891305 0x18245a140838106 0x20c0ad8888833b 0x1404442889110fa))))) (q (q (q (q (w 0xdae5c785f709d2 0xdac21386590425 0x167c2de86fe8427 0xa0a1b5c57516e2) (w 0x15bc24943b9951e 0x80c0618199094e 0xf6a1dec2f5140a 0xf2e2a181fb06ee)) (q (w 0x20aa1e8ca910b45 0x150430b44078ac6 0x10d65cb85608863 0x10c62e984311421) (w 0xa9a1c0c41f0701 0x2232153c609039e 0x136426a84658106 0x34c00c801c8a23))) (q (q (w 0x114c2f488830bb2 0x760d98389016e 0x28da069c9230c29 0x7f22a8c9c1127a) (w 0x7f61ea83d3017a 0x174c29b84d50915 0x27040b980e087ab 0x17440e4559927a)) (q (w 0x6440c087388ac3 0x159614a88f88ac7 0xb5c0fb81cb0e7d 0xc2441d82d50d7a) (w 0x185436785630eea 0x174c12285370aa2 0x23b447b816d15ea 0x25b425e865104e2)))) (q (q (q (w 0x1ed44be893b0166 0x107c0a0881d0562 0x1cc47e80190ffa 0x1f6a2b1c8fb0bd2) (w 0x222440e85630526 0x23f403988888ac7 0x23da2b4c0190acf 0xe6c47683570e3a)) (q (w 0x27ec456820b0fb6 0x1ff415888fb0ac6 0xe8a2b1c5e90ad2 0x2e3c2b083a90366) (w 0x1cc47e864b1462 0x15862f485631112 0x159a050c2ed0141 0x17a42b088e3191a))) (q (q (w 0x2cc49287388ac3 0x1584136826f0036 0x2cc14b87da8ac3 0x1ed44ec856111f2) (w 0x15842b245639112 0x15864448563103a 0x17d42f984050a25 0x90e15d82428ac7)) (q (w 0x2afa2b2c60912a1 0x105430745678a7a 0x158434445698c02 0x30fa2b5c8890fb6) (w 0x2cc4ec88890ac2 0x167a2b0c7b50ad6 0x120a0a5c97b0296 0xf3407244838282)))))))) (q (q (q (q (q (q (w 0x90e3018242879b 0x1e5a2b5c72514b9 0x14dc2ce45719126 0x9d42f4890a8afb) (w 0x2f4c3dd457f8ae2 0x1cc3df45998afe 0x2400285991342 0x323439845998afe)) (q (w 0x2400289a100e6 0x11222cdc57f0f76 0x15fc3dd857104ea 0x15fc4be87ba8893) (w 0xff44fa80e28b53 0x1d403680270052 0x1582013c57f0f76 0x13bc2b0402992e6))) (q (q (w 0x1d6273856080db 0x1582071c4a10a1d 0x12c42b044e78b12 0x12de25b85608963) (w 0x1582259c4b30ac1 0x12840d844bb8976 0x13be27885608363 0x1582275c4eb0ac1)) (q (w 0x13dc2b044f189ea 0x13b6276856089eb 0x1582279c4f30ac1 0x128428944e989d2) (w 0x6a60d4856089ef 0x1582287c5850ac1 0x12b42b045138b1a 0x16162c58560895b)))) (q (q (q (w 0x15820d5c1ab0ac1 0x12bc2b041a5834a 0x6b60d68560895f 0x15822c4ca2b0ac1) (w 0x27e42b0458b951a 0x16f65a485608b1b 0x15822e2cb4b0ac1 0x2e742b045cb97ca)) (q (w 0x17c65de85608bb7 0x15822fdcbe30ac1 0x12e42b04601976a 0x181e5f485608973) (w 0x1582307c9df0ac1 0x2fdc2b0461394a2 0x186e38485608c2f 0x1582314c4a11905))) (q (q (w 0xe642b0466596ea 0xdc61b885608733 0x1582335cbc90ac1 0x22ec2b04689950a) (w 0x1a5648e85608d1f 0x158234dca4d0ac1 0x128441946a592c2 0x1b1651085608d6f)) (q (w 0x1582365c8690ac1 0x18d42b046cd9822 0xc0e18185608c6b 0x158236ac8450ac1) (w 0x61c2b0455f8abe 0x1b8e4908560830f 0x1582378caf90ac1 0x288c2b046fb952a))))) (q (q (q (q (w 0xcc619885608dff 0x15821d1c4a10745 0xd042b0470997e2 0x17e02f85608683) (w 0x158203bc4a100ed 0x2b2c2b04307860e 0xa3614685608e27 0x1ca250c4a10ac5)) (q (w 0x16643db45618baa 0x15fe2bf87ba8ac7 0x1438d82870ae1 0x1400489a10012) (w 0x16a422487528ae3 0x13d425b44499342 0x15c42bf802d0056 0x2400284488057))) (q (q (w 0x11264ad8748805b 0x1cc2013c59b004d 0x142b8802700ba 0xac224857f0012) (w 0x158c016850d0e1a 0x24002859b0eba 0x2c002c5710afe 0x2ec3d686fc8013)) (q (w 0x2e19584cd170a 0x118a013c23b0b3d 0x1f2015c445021a 0x1433a402d800a) (w 0x436002869280fb 0x185a224c0050d45 0x1448c44b7800a 0x15c6002896c8ac7)))) (q (q (q (w 0x1a522bfc0050fed 0x144ec4599800a 0x167e00286d48b37 0x30021ffc00507fd) (w 0x144a745a9800a 0x75453580f2800b 0x7560188a7281e7 0x9fa013c56f004d)) (q (w 0x185e0d585bd1556 0x131c19581b70015 0x2e12005c68d0aea 0x6a41cc41b78176) (w 0x13ae27589a28733 0x252444282970fad 0x8fc52785ec8aeb 0x15d643285748ceb))) (q (q (w 0xca2349c4e70c81 0xeba194c8850aea 0x1f5c47583af80ba 0x221403987a91276) (w 0xe8a194c32911ce 0x3241d743a38752 0x1cc44243af910a 0xebc2f488eb0d2b)) (q (w 0x1a8e0028980875f 0x1cc47546d589d2 0x1c3636383b88dfb 0x17a46308aa30df9) (w 0xebc3eb893b0dfb 0x12841438c748e2f 0x16541d787d71032 0x23840b68bd710ca)))))) (q (q (q (q (q (w 0xef416a471d8652 0x1d741028c770322 0x1c7442988650942 0x1c7c391868d0ede) (w 0x12fc5eb8c2f11d6 0xebc3eb860d08fa 0x16542e9816d0562 0x238419487170a6e)) (q (w 0x124c4c1420585de 0x54418482d505ae 0x15bc1ce809b025e 0x1b3c3a2822d0ace) (w 0x183444282590ab2 0x165447082b10652 0x206441b823b00de 0x13540c88017002a))) (q (q (w 0x238438b83071152 0x23ac36286e305de 0x1a5410283af0fae 0x206200bc5e90eba) (w 0xab400b88531912 0x5e1d787d7040a 0x1f5c00b8cad0eb9 0x6416a4017875e)) (q (w 0x2f5c13f88eb05ea 0x59438e88e110a6 0x9c40b681830302 0xca430687170166) (w 0x5c15883af0fae 0x239437e871280df 0x12ec3a280268137 0x14dc41b832f0ab2)))) (q (q (q (w 0x2384640818102ca 0xfc2b882711032 0x26c2ca80b307fa 0xac400b806f060e) (w 0x29541d787d70652 0x18ca00bc3af0fae 0x8642c040278bfa 0x1e8c0918a0480df)) (q (w 0x81627885f68137 0x1d62116cc6d01d1 0x166a12cc2090ab2 0x179406242ef8166) (w 0x17b2062c1a90cd6 0xca62e085c70d7e 0x239a1d7c0450b55 0x93401643bd802e))) (q (q (w 0x15d41de424d84a2 0x115200bc0170b26 0x2e43aa425187ce 0xf1c3778bdc877b) (w 0x2d5451384fb085e 0xe7c20d8468878f 0xc6e5fc831a89f7 0x12922bac613065d)) (q (w 0x22da2c9c38f0726 0xf945f0463387a6 0xfbc0a28b1e8d2b 0x1b8e1f58ab68d7f) (w 0xe3c1f08adf0ecd 0x2db237ec8b70722 0xe3c1c6803509a2 0x130c2c944d18722))))) (q (q (w 0x1cc43f471388fa 0x194c38ec8cf0e2f 0x11f45db471f918e 0x230c45e87258a6e) (w 0xe3425e85090a06 0x21fa395c393071e 0x1c4439bcb1f028a 0x17a438f80170d8e)) (w 0xe73 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163421384845592134983488684036),(2,1876133),(4,1327236),(5,68625107277827094532817118974972715081),(9,125905692557461),(11,1835104),(12,17114259613),(14,707131668460732457),(16,402938189067800919618494819228475361198084),(18,13208400238713586335751),(19,14093884498194169970750),(20,140754200338534),(21,7748752016770491319457928920629279),(22,11678236816),(25,69827041959960),(27,54503702640835042062978554688285376516),(28,1459208065542299652),(30,74959784150756118559260792),(31,14496899225),(33,138546988908609),(38,9187509983536232071320),(39,900803498022609028),(40,900812294115631236),(45,224496517633718386492145986908729745885438107503951876),(46,140204444033176),(47,631424381848976173607341572198),(48,109959686586433),(53,14942214005766452543494),(54,136905372803174),(55,13503584177088541573183),(57,8523808833),(58,132506789388390),(59,824251101658415207),(60,139098421690392),(61,13134617770966043172905),(62,140200551833744),(63,5350015188124945465374),(64,1085478022726099097),(65,16711024704),(67,99135754527523827993837585),(69,1062181872851422762905601449992),(72,972878135094853780),(77,1148520721598988440),(80,945881095376780154737839562781),(81,15827531609519291531283),(88,990910678767444101),(90,2109610787560398836092710112460808),(98,100616656584806),(99,16711360576),(105,1697925786243924028),(107,1026915284315275301),(109,972877585339023496),(110,534850852836411352306643288212),(112,940942028866989159237881798692),(113,9150666052578913615975),(116,13872496543862459392073),(121,103366643785891),(124,138550948757565),(129,103365435662400),(130,94566523797548),(133,20771662187728113116767417761861697565),(134,12819243169),(135,1157564200911765568),(136,1720513604644421711),(137,1121517266648899732),(139,103367511432038939214995487),(145,10403119255),(146,140754468675771),(148,7379557909382296707220),(152,139104060407995),(153,1139531664621174848),(156,12214345753),(158,1116992771199606825),(159,905319193217540233),(164,125355668176996),(165,2341928568337562659082122278784853031412322843911262437382),(166,136350717378624),(170,11074183232),(173,4685981958111477964864),(188,314474552747727231760134938660),(189,972885832146034824),(191,9187523509728478298264),(195,1031433178601300070),(196,9187541524126652276905),(197,11342749740),(199,10604470301),(201,1876141),(205,309521886228262383120697229360),(206,14093884494345341984823),(207,10846928735012546469922),(208,10847144912193109418018),(210,92919941062758),(212,100616656707686),(213,100616522457190),(214,100617059360870),(215,136901411995673),(216,783718705347706983),(219,15237690705058577702985),(221,7748657933327505630536693407170607),(222,485944323932286800167783973318337881743447),(223,131403183644839),(227,13134550210374026240036),(228,9150409312211687211128),(233,123158724812825),(234,812120101421584147896101707793),(235,103916398542876),(236,633902376145720155115045011610),(237,56629748359232),(239,70729023419972130977382563),(240,32039855021072293331976208),(247,5760474216501333891119185895047188),(254,3813588059175486950821526881412918122066788356),(255,16980074660),(256,1026932878649893029),(257,140200283398310),(258,136903694819430),(259,1062952328209211555),(260,13872496543862459400233),(261,16711491737),(263,1541641414099331304270959623585796),(265,1139547610292092992),(269,1053944579265757355),(270,2150175607069896720337866078683142),(273,77380144848939819975647377),(274,114856365353375246322589756),(275,125907236135076),(278,2576175541247943418765349703090221),(281,18777495598732707710884511605890203654),(284,742796666782169733297973993489),(289,14020088509751938736173),(291,498232870680941083258908821192522051469350),(293,129661648049189520411271190),(294,97318390276254),(296,812122821726034709945124069384),(299,140204444623001),(300,2535600817613114921330769142325289),(301,12617965720),(302,1080956273908129837),(304,14499438109751106387972),(315,1540160),(316,114856365141704414031691836),(318,1338772745269375909803418336673796),(322,15705120965),(326,9445881516147971907686),(335,107599010176718108034105380),(339,1052287420956796606389116428333),(340,14020097521898996146236),(342,136900540309606),(348,9445881522749202899173),(361,14093884498194169970782),(370,38387674926352966432956457),(371,103916398706716),(375,1384601),(381,812122821726079750340384202820),(383,136350314700920),(385,1121505170209136742),(386,108203214796076295335501894),(387,136902687793254),(391,13134604257418583777347),(395,1459221259950268420),(396,12913288357382577635358),(397,65804493416520377888653414688306511932),(398,16175112393),(401,15705350341),(402,13614242126831532441688),(404,304569823950377961199474769956),(406,92368909664296),(407,1638599),(408,9408924953966001070182),(413,11611119769),(416,1148550408412930150),(419,106389641527148872540430368),(420,2760969),(422,11342749782),(424,115154648961847801219424344),(427,309519165702428374188352053273),(428,1532061),(434,14130777986340447854637),(435,314474553190431069634908659741),(437,21104030026474001351869939550796611632),(438,1917132),(440,1121524407165583400),(442,886400735498763035597200678959),(444,263409273004556988532299159350387844598478189591920646),(445,128452353245149422426816524),(446,846789374619841371450957676566),(447,140754468577477),(448,14020088508101597437981),(449,136345952133193),(451,13134626772667739963428),(452,11275534457),(453,14020088508101597700156),(458,2535603292889062664216875939471420),(459,1139547060871864440),(460,1031424931794329702),(461,16711983273),(464,16979886237),(465,77380661272195594781392999),(468,119309293871256),(470,12396644407632368042000),(471,1148518521636069513),(472,12396716473473078755344),(476,103369909833044187369103430),(478,12550774917),(483,77380624540873322730922110),(484,1148557009911914665),(485,7221280614359363798183568682098724),(486,8154433766411767849096),(488,13909353997715502661680),(490,107599010140682713744089156),(493,13134568226422339960868),(511,8560068465856641007774),(515,139104126238764),(520,15495814512753783824410),(524,756690503667515417),(528,8032775075259130370905942308388893),(536,309521885859327508242703425577),(538,314474552637028746872188534829),(541,7140254967139149950700523096711237),(548,132503030800542),(549,13503584176538450182190),(551,15034212510),(552,17047478430),(554,812122821726039217393512292360),(556,1157556508693053598),(560,2292152473993411412333976445231129),(562,8053981248),(569,9408843883125394456732),(577,871547570758171728896317726749),(583,311994743918519630106273644550),(585,9482775008696860131486),(586,1144002826306986102),(588,1085496718383685796),(589,77380661380310575825158317),(592,77380440014874240707928167),(593,139103590375464),(598,131407277252710),(599,128106460668006),(600,130857454583910),(601,130857454321766),(602,977366891315003420),(603,1148550411701518438),(604,9187550514281664790630),(605,130855172620390),(616,292184982358223635153512898585),(624,9150666049826107293801),(627,140203907735654),(628,136904835899494),(629,129757741654118),(630,128108473950310),(631,132506789159014),(632,136904835670118),(633,132506788896870),(634,136904835407974),(635,8855486619451510816871),(636,15637995689),(637,106390084249003342296588320),(642,15369576617),(647,132507192090726),(648,57731139051584),(649,140203773485158),(651,107599010100150317097525289),(652,124826092412252982573097010),(655,126941712560545388294848554),(658,9298019303495060914296),(661,107598678099292685909925924),(662,104465886912675),(666,14020088509751536091181),(678,15053110669932885622814),(680,8458074324795401645828788655194148),(681,1117025214645706872),(682,37782732347135646329315369),(684,126035128849273409461657641),(685,123616244075262640916799494),(686,136905372278937),(687,1139536611417333862),(688,8523800641),(689,1384613),(690,14093884494344268242999),(691,111225787599528249327460393),(692,14020088509751603503195),(693,13171538285659834589244),(694,16712081609),(696,1876121),(698,140754200092774),(702,111225787599531549473415248),(703,1327253),(704,13503584177088541573166),(705,314474553079777633937241219132),(706,132507191599206),(708,125907571605606),(709,1148550411701502054),(710,77380661380295731948421222),(711,1153061708111528111),(712,89070643617816),(713,13208400238713586335823),(715,63477776521382655778766344296101273688),(716,8892154895179149541478),(717,1384596),(719,15369576550),(724,13221798050),(725,1148518521636069520),(726,1253413),(731,9445818460807668302000),(734,1071984266945257574),(738,8892402610752518905958),(741,1148550411500175462),(742,111225344823623436009480237),(749,1148554810351992934),(754,12282282143),(757,13134626781464303018020),(760,136904567357542),(765,1153061708513927270),(768,140754199847014),(771,1139543212245418086),(775,1148557009375182950),(777,140754200109158),(778,1711436585126035516),(779,945856314463810666059197759590),(780,37783433377474536360345636),(781,1031417234541813862),(788,1080989266169634919),(793,12618104422856315756614),(794,1031424931324297318),(795,1720444884026638398),(796,314474553374930040517533818940),(816,15369281576),(818,136903694557286),(820,22972247214591635689095172),(821,100616656568422),(822,14499438098204019703812),(823,212522434562944746281378621978594027842483066687766532),(824,140754200436905),(825,14610172612439680614406),(826,164716274055711363733189135976519390568480),(827,15089787958356128956422),(828,2535603294400404433199147340464188),(829,106692057435979169445494806),(830,3547421),(831,15237560108917600305202),(833,3252489),(834,3318025),(835,13135108664975163940900),(836,1044943977483362406),(837,17181909193),(838,3383655),(839,1148547110884655206),(840,14462598659850004201478),(841,1153061708514443366),(842,103367622220598019336364105),(843,3481929),(844,16980074644),(845,104465886945382),(846,3481969),(847,3252501),(848,3350811),(849,15571132633),(850,1071982616738316390),(851,16980459741),(853,3252519),(855,3350823),(857,10957874945921974403120),(858,3547433),(859,16643973223),(860,3350827),(861,309521885785355860172880551948),(862,3547437),(863,12987052816778052247577),(864,1630311),(865,3383611),(866,1148518520562253926),(867,3383639),(868,3350847),(869,100616253931622),(870,100616253915238),(872,70125076996477583451422869),(873,3023169),(874,136904567365734),(875,3547457),(876,3187055),(878,3252549),(880,3763460089245669244944),(881,113643491678320666228826185),(884,3449161),(885,3514697),(886,3514711),(887,1085496718383685828),(888,1071984266005733478),(889,14610298737421724516418),(890,15053020595190753755202),(891,3219805),(893,1153058409979510886),(894,4612231018860465889359),(895,1085496718383431782),(896,99438502518291394397257750),(898,14499618272979467206722),(899,3088713),(900,1148550411701239910),(901,10872717391),(902,124828343131203855220138054),(905,13208400238163696148553),(907,8523808847),(908,3514721),(909,92369849450536),(910,17046634575),(911,141302344646735),(912,126035128867289459990167588),(913,3449189),(914,2535593388461943308978765764886598),(917,75264229214926079198552143),(919,3449191),(920,139648849444990),(922,125355198283876),(923,1585320401054588953),(924,12655623996564090511385),(933,1253437),(937,89070643478552),(941,3137913),(947,13872514559910437724247),(949,139103926198336),(963,16711983305),(964,309519165960682791220285775897),(969,37783433332437438158970921),(976,12618144956902229598278),(978,7986798656),(979,109961364316249),(980,1157562001888608352),(983,277332120402588623616199491590),(984,564532698138107373520033136656),(1034,139104126632000),(1070,819738699427553304),(1078,20771540473460427820876360792882413597),(1082,12483231802),(1088,1026930674324283433),(1098,309521885896220999688992956457),(1100,14130768977492932657244),(1104,16644489257),(1116,1080989268317249641),(1122,16979828889),(1158,136901411913753),(1159,83571004678233),(1161,13134824933800324931652),(1162,106389641527145573267013661),(1163,18777536198219978401174215792364224537),(1165,8892154895179686641800),(1167,1157540014005125271),(1170,100616388239512),(1171,14020088509751603200059),(1173,2150158270771006118228631549427716),(1174,292183169190877665041144479814),(1176,1343645),(1180,900803496478572609),(1181,17181909145),(1182,3416445),(1183,12550643865),(1185,13208332683068834390054),(1187,106390084249006641569333277),(1188,1343641),(1195,13208400242012188368963),(1196,70125076996477583451422852),(1197,4685981958111478079561),(1201,3449209),(1205,3383679),(1207,38387896309805346844172336),(1208,111225344864155832655814697),(1210,3121521),(1211,129757741351061),(1212,37782916796574630708518941),(1214,16712007833),(1215,1153058409979617496),(1216,127558718529700),(1217,1153061708312830135),(1218,2150158270771006118235229424582662),(1219,500914421643819640010762882085025894088710),(1223,2576168112700718175857000131002448),(1225,1153058409174204585),(1227,9371635109465061597245),(1228,120960776175769),(1229,1157564200911634496),(1230,12617678885),(1231,109962505527368),(1232,10872717376),(1235,14462814868921438257198),(1236,1139547611097276585),(1237,106389051217824415410790417),(1238,127558718398628),(1240,797230050293841964),(1241,136350314561656),(1242,2535603292889062664220725840674864),(1243,1144006672785088567),(1244,136904768561305),(1245,136903694819497),(1246,136902687924377),(1247,12617851043),(1248,3416421),(1249,3023205),(1250,16979959977),(1253,309519165813032273039031902240),(1254,16712007881),(1255,106389051208817216625811481),(1257,13134626775416653520932),(1258,14020088509750529458235),(1259,14020097521898190503981),(1262,15348236069760230293592),(1264,139099831107624),(1265,2072733),(1267,140754468831325),(1269,16979959971),(1270,6198840157635393396776),(1271,103365704179860),(1272,139099832082580),(1273,1139547061341757560),(1275,1148557009912398040),(1277,16711753897),(1278,66526963769408),(1281,136349642924073),(1282,140200283398294),(1283,14093884496543493054526),(1284,15369314452),(1286,1148557009912299708),(1288,13134644787066249257001),(1290,94905362591999278646181930),(1292,111225344855152483302244369),(1293,1135043455740772417),(1294,13872496541113680330839),(1298,77380587593335932066791632),(1300,127558718136453),(1302,309521886523486867637536489532),(1303,940942028867007175288410308644),(1304,140204713123993),(1305,99136086609449551411879961),(1309,104465886945443),(1313,106389641527147773028802592),(1314,136351657033793),(1316,106389051208817216156344337),(1317,2454463750953957205017653802631204),(1322,1540249),(1323,279805582334304714428468559919),(1326,14020088513050473963580),(1327,12282249348),(1328,100616656674968),(1329,2535588436701712380475322606780464),(1330,2535603292889062655211325952065584),(1331,1384581),(1332,125905088127045),(1335,1148548761762881719),(1340,139650191573017),(1343,89070710726720),(1348,2393581853172072248880866102132804),(1349,1139503074969452572),(1352,3088753),(1353,684600475647549464),(1356,103367511445551387431854150),(1357,837764099160416317),(1359,111225344855152483302449200),(1360,1080989263283986477),(1362,16980517101),(1364,12618253054838561243223),(1366,21103644591356310488466182758950109190),(1368,11073323048),(1371,13872496542763753201752),(1373,92369177813047),(1374,851263896349409304),(1375,111225344855152482161369129),(1377,1153060608600219836),(1378,140754601893951),(1379,18611443541021799205431631442608496683),(1383,12617883811),(1385,1157564209166270528),(1386,2576128492272046993798200480104454),(1387,108203214751036998446268454),(1388,14020088509751603519580),(1391,13909376508015984435270),(1393,107598678076772488548032553),(1394,851272692442398748),(1396,1212477),(1397,314474553374925539114781876260),(1398,14093884482798926413883),(1399,314471832996706020120185929764),(1403,111527945280968611299368996),(1406,12282282136),(1410,19275996696640531701773554442528407620),(1411,119688341966159519812812806),(1413,11274993689),(1414,15705145408),(1418,138542827675707),(1420,128656552034344),(1421,14093884494345543311407),(1422,1720444884832141391),(1423,1585320401054588960),(1424,1657386792259280944),(1425,106389051208818866430148639),(1426,139100905013276),(1427,136350515789864),(1428,140754200338601),(1429,107598678076773038303813667),(1430,94565583691817),(1434,15237474524030059462678),(1435,9335137999115062149160),(1436,1657386792527921231),(1437,1585320401323098191),(1438,15369281580),(1440,107599010140684363212816420),(1442,402943173672859391269022351191967659212808),(1446,386269332112014665571836854288),(1448,1153061708514549982),(1449,107598678072269438676475945),(1451,136351053029496),(1454,34155991723240808589426696),(1456,2535603292889062637183731960750121),(1458,2535603292889062664220725840838716),(1460,309521885896220999688657412137),(1461,9187559537972519706665),(1464,2576175539736601717350269737992240),(1465,2576168112700828914875934930878544),(1467,12550774953),(1471,127558718357673),(1472,12483272765),(1473,846786653651262990049712742409),(1474,15237474524030059487254),(1475,1135009372893569078),(1479,140204713124056),(1480,111225344864159682825560109),(1481,1139547609755222164),(1484,2576168111189487141387865214869552),(1491,1212453),(1493,111225344864159682825420845),(1494,12618036870511575359561),(1495,140754200109225),(1496,15237542081323072151622),(1497,111225344864159682825412653),(1500,13023932792477925957702),(1501,819747501359243288),(1506,2941257),(1507,136351657033848),(1510,44734867498205647991488604),(1511,118757188673605),(1512,136904567357609),(1513,140204444623017),(1514,499749),(1515,38388006967746293205008420),(1519,118757994471560),(1520,103367511472574634463518793),(1523,1459221259950268425),(1525,108203214755541699262816303),(1526,1148557009375559900),(1527,972864940955304072),(1529,106390158035981287140491293),(1530,106390158035981287140098077),(1534,105015105847459),(1535,1416267480067549217976298903756539765817999366),(1541,2535603292888472296341775027798045),(1545,990902432094724249),(1547,812122821726079750339444654148),(1548,55313042283376089710239792),(1549,1135007169977524265),(1551,14056991003448674394150),(1557,107598678099293235598630948),(1559,13134644792563942072356),(1560,140204713124072),(1566,9482747944760381505580),(1568,140754468831405),(1569,11342610565),(1570,124828601462182081221820503),(1571,5756068766866727477272),(1572,14020097521898190544941),(1573,11342651525),(1574,136355146989688),(1579,139649319477374),(1580,7969736621752241520773),(1585,14093884496544902397999),(1586,140200014897321),(1587,72544109249848856219533476),(1590,13909417057455933194285),(1591,8560113505701406736547),(1593,9482743415871583944800),(1594,1157562001888378944),(1595,1711436585864364092),(1596,140754468577468),(1597,1148557009912176828),(1600,1080989268317118505),(1607,9187451440589568508040),(1609,1116981778298609784),(1612,12616826920),(1614,1026923529646145564),(1618,299617157098849205631429828681),(1622,11007107205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472573 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec060866b1099 0x22dc0e9873907b2 0x13d41c8838f139a 0x125a0e9c5e90e3e) (w 0xcfc46183110b4e 0xd41c7838d1466 0x1ba438a8736867f 0x125e2f4871f002e)) (q (w 0x2c822d3c3e5116d 0xd04426471f848a 0x137c1928b388683 0xcbc2e5473787d6) (w 0x17b4383833c8b97 0x1d5c36386328e7f 0x1c3638687568c67 0x5a3a0c50f1449))) (q (q (w 0x194c00b43f387e6 0x196632c80168ca7 0x5a1fac3f5002d 0x196c00b464f8c9e) (w 0x100e20180168cb7 0x5a213c427002d 0x197400b43f787ee 0x11ae23580168cbb)) (q (w 0x5a216c42d002d 0x10a400b415382a6 0x195632a80168853 0x5a215c42b002d) (w 0xecc00b4425884a 0x113622680168767 0x5a236c46d002d 0xed400b446f88de)))) (q (q (q (w 0x10062008016876b 0x5a238c471002d 0x55c00b414f829e 0x11ee23d801682af) (w 0x5a23ac475002d 0x11e400b447788ee 0x113e229844e802f 0x10da23cc4530ccd)) (q (w 0x114c0ac443788a6 0x114e229866282b3 0x2782058c3fb0161 0x195c15c466383c6) (w 0x15962f085648573 0x1720cec5e10339 0xbd40ec45e18192 0xdf62ef837c83b3))) (q (q (w 0x752333c5e317c1 0xae41e341d587da 0xf1e39584f48573 0x9f227ac5d30aa1) (w 0x16ec19440238046 0xca61fe83a884fb 0x6f20ddc6090375 0x177400541bd897e)) (q (w 0xea62ee8ca48017 0x52a19fc3ed067d 0xf840f0414b9672 0x1c642098b3a8aa3) (w 0x233c1fc89f68e57 0x21fc463807309e2 0x1afc2ec8bb88e93 0xfec1f987d1116e))))) (q (q (q (q (w 0x1d461c8838f07ba 0xa5413885631025 0x1d7646287f28eab 0x1f4414a803f1025) (w 0x21fc3a88765852e 0x17640f047498e92 0x1db614a88128ea3 0x181c03a86ff0645)) (q (w 0x204c2af883080eb 0x128a191c245047e 0x25bc3048867052a 0x1d446184df0646) (w 0x1d24451856100c2 0x9b400d870a80c3 0x18443f401b84de 0xd7c03387b1065e))) (q (q (w 0xd84032806906ba 0x3a40f040618e92 0x128e14a887e80eb 0x14e45b98af70b39) (w 0x128c40981851062 0x5b41c88393071a 0x128e26c85d10baa 0x1a4033806500e9)) (q (w 0x1d61b0835f06ba 0x104c32d83eb1675 0x14a416581310c46 0x171c304848d10ce) (w 0x25ac4e08719163a 0x17543ab87590ec2 0x5b403a84d90ba2 0x18425188c30baa)))) (q (q (q (w 0x9b438b87491146 0x204c01f87d080eb 0x17b414a829707ba 0xb7c31b877d12c6) (w 0x1d4165887f10ce 0x17442ea83910726 0x1d24451871709b2 0x151c461406180c2)) (q (w 0x204c31a884c80eb 0x2d7401782950516 0x193c1f5887f0646 0x233c32688c309be) (w 0xc8e3a488a300c2 0x14a43b0872b0c4d 0x22f42e887370bda 0x230c1f584df0646))) (q (q (w 0x1d24451864d0c9e 0x1cda191c061119e 0x151c45e88c30ba2 0x14a4213836d0a96) (w 0xc8c63c86230c4a 0x1d2191c7491146 0x1f441b68b4d08c2 0xe3c52a84270866)) (q (w 0x1a403380650722 0x104c1b0835f06ba 0x118603684b680eb 0x180431180751025) (w 0x228c63d8a0d0c96 0x1d603088cf0e92 0x1d446387510645 0xd74034806700ca)))))) (q (q (q (q (q (w 0x21fa03ac36106be 0xd45ae4323852e 0x204c12e83dd097a 0x17845c78c311186) (w 0x233c19188c708c2 0x21fc167883100c2 0x128e3a488a300ea 0x22dc2ec83e507b1)) (q (w 0xe441c7866b0176 0x151e1f281e0896f 0xa2c42684b70ed9 0x137c59087430d8e) (w 0x28c446344b7847e 0x20c403088cf096e 0x228c03a887f059e 0x1d625187d10e92))) (q (q (w 0x231c059875510fd 0x233c03a88c308c2 0x1d2425187d100c2 0xe441c78bb080c3) (w 0xfd42fa40758bc6 0x1f42251c8c708c3 0x1d9443f44b7852e 0x1d941fb84b68a97)) (q (w 0x157e32c8460896f 0x158643f84b7118e 0x2c7c3e881410eb9 0x18403a8711052e) (w 0x158443f88b707c2 0x195c38b82b88b8f 0x204a15cc5c7118e 0x130c26288a31352)))) (q (q (q (w 0x231c03082b9117a 0x27ec40944c58b8e 0x230c26484cb1146 0x171c4638061098a) (w 0xe441c783d2898b 0x11f42c987330dda 0x1842f184c5117a 0xf742fc4607916e)) (q (w 0x171c46386570c0e 0x228c1ef86068bf3 0x158445b85f90a0e 0xae615c85c7118e) (w 0x171c4638c310e39 0x1d0c4b8887e8a0f 0x204c45183df00ea 0x1841c985030a02))) (q (q (w 0x171c4638561116e 0x17e628382b91186 0x230c409871f10fd 0x164c34687430572) (w 0x178c2fc88bd08fa 0x181e03084c5116e 0xf2441885cd10fd 0x1434451895b119e)) (q (w 0xae446185c7118e 0x164c34687430a0e 0x13142fc88bd08fa 0x22dc03085e30ac2) (w 0xe3439240618c0e 0x1844658393071e 0x204c30088c68573 0x167c45184e309be))))) (q (q (q (q (w 0x204c1fa89928793 0xf2426384cb118e 0x231c30988a28793 0x22f426984d5097e) (w 0xf742a543c98792 0x1d1c4b18a1d098b 0x22dc1c9838d0b3a 0x232c46185370792)) (q (w 0x131e45e84a300c2 0x141e230854b118d 0xd442681871025 0x1bac1ec83430182) (w 0x1d5c3b086c700ea 0x17b43e888a3065e 0x141c1ee83f707e6 0x118446385cf0bb2))) (q (q (w 0x230c45b83c9098e 0x232c1c8838f071a 0x1bb45c144c780c2 0x1c4c37287330686) (w 0xe441c7838d00ea 0x3a2283c4d90bb2 0xc8c3e845618bb2 0xc8e1fa83f7118e)) (q (w 0xf941c8838f15bd 0x131c37d88c701d2 0x109423a45c78646 0x171c0f045f98766) (w 0xd74034806700ca 0x228c45e836106be 0x19437d88c70ea2 0xd7c1ae806900ce)))) (q (q (q (w 0x171e263832306c2 0x233c2fe88990221 0x16bc32385d90a52 0x16dc287810d116e) (w 0x11d400b841306da 0x184c27783b5118e 0x131c19185f90b8e 0x18446588bd0ba6)) (q (w 0x142c50888128b5f 0x43424d85b51062 0x5c1b685870c8e 0xc8c2fc88cb076a) (w 0x233c39689c1098e 0x164c397877d0222 0x175c45e84c108fa 0x3a2086c0610b5e))) (q (q (w 0x175c2c9868d0eae 0x228c0f084c108fa 0x1a40338065021a 0x16bc1b0835f06ba) (w 0x17d4463410d917a 0x231a086c323021a 0x167c451449b92fe 0xdb22c9c4cf09ca)) (q (w 0x17e418f84fd0dde 0x13f608684c70646 0x204a2d3c5a71145 0x12f42c98499031a) (w 0x4443be89630bda 0x173c5a888cf0baa 0x13f42d380611196 0xc8c08684c70936))))))) (q (q (q (q (q (q (w 0x131c19185f906da 0xc445e2833c821b 0x12742eb84cd0956 0x1c2c0cc81a507e2) (w 0x2e405986d10fa2 0xe4c1c7838d04e2 0xc8e27f818d0666 0x1a403380650ea1)) (q (w 0xfc61b0835f06ba 0x6540c1c1830e15 0x1f4405982710933 0xc8e19188130532) (w 0xc8c46383f50935 0x167218ec31d1146 0x1bac34e833d14d2 0xe342f687610ebe))) (q (q (w 0x232c2e78393071e 0x19c032854700c2 0xd841af835d00d2 0x233a191c49907e2) (w 0x152a021c87f0086 0x128c19188a307e6 0xc7618e88c30792 0x1d1c4b184c50bd9)) (q (w 0xe4c1c685370b3a 0x232c18e88bd0ba6 0x2132191c3f100c2 0x44406088cf0662) (w 0x1d5c363896b07b2 0x141c14c881301d2 0xfcc19787d11146 0x22dc2a583dd07ee)))) (q (q (q (w 0x22f40308391071e 0xc8c46183f1063a 0xdb4212847a8183 0x434024802d0242) (w 0xa141ad412187e6 0xfcc2c281218242 0x93c0904323876a 0xed41f983230b6a)) (q (w 0x233c1b281108243 0x94c43f844d1062 0x48428785b50892 0x230c40988a3076a) (w 0xf2426d84d90982 0x18446580c1097a 0x4341f8831d117a 0x194c02140c18946))) (q (q (w 0x30425b8061118e 0x134c2ce404390fe 0x232c1c9838d0a6e 0x282440940c180c2) (w 0x1fcc19e80b709ca 0x263c3c0841f0dd6 0xe3c1c685fd05a6 0x18446583910726)) (q (w 0xc7c45183eb0622 0x172c461410d8086 0xc7c45184df099a 0x48638385ec8223) (w 0x43446781110e7d 0xc4418f88a307d6 0x10c2e7838f071a 0x17b2086c0611196))))) (q (q (q (q (w 0x173c1c8838f0c66 0x204a088c0611196 0x93e25e84e516fe 0x204a0c1c1830b11) (w 0x228c0c184cf0a0a 0x6544d64183849e 0x93c45184bd0306 0x43608684c50222)) (q (w 0x104c20f8c130fe5 0x60e02180611196 0x1940c185511675 0xd7c1ae806900ce) (w 0x21fa0cac04306c2 0x6543e8824f8d7e 0xe4c16987810e32 0x18446580430722))) (q (q (w 0x93e1278042832b 0x82440982910681 0x1c6412742d387de 0x43445e82d30ec2) (w 0x6560218195119e 0x173c26983250181 0x442060c0611196 0x30446181950982)) (q (w 0x43445e804307de 0x8241778812832b 0x10c59d871512c6 0x1f440c1810d117a) (w 0x19c0328551032a 0xd841af835d00d2 0x136408841838086 0x10c0c188a307d6)))) (q (q (q (w 0x10a088c10d117a 0x60e03088cb0dfa 0x24142850f0de1 0x130440988a30642) (w 0x60c25e84db09b2 0x446088810d117a 0x44446185510181 0xd74034806700ca)) (q (w 0x22f4021836106be 0x19c0328751021a 0xd841af835d00d2 0x7842f182048183) (w 0xd74034806700ca 0x231c1fc836106be 0xae4461410d8182 0xfe42fb856d097a))) (q (q (w 0x81408680c1118e 0x43606088c707f2 0x17c44fd86c10099 0x194064810d0f62) (w 0xd7c1ae806900ce 0x30446383f906c2 0xae42e08b64809b 0x15b425e88c30a6e)) (q (w 0x15c445e85d312fa 0x1f4452a83070562 0x232c1c9838d009a 0x13606088c700c2) (w 0x177c19785db119d 0x1940f080c1118e 0xd7c1ae806900ce 0xe341ca410d86c2)))))) (q (q (q (q (q (w 0x16e403088cb0726 0x43446141118b82 0x43602688a30222 0x434088c5e303c1) (w 0xd74034806700ca 0x442086c36106be 0xd74034806700ca 0x17da088c36106be)) (q (w 0x1ec408884e90d46 0x1a40338065021a 0x231c1b0835f06ba 0x1b2c00d410d8182) (w 0x78452a85e7109a 0x19408682b10222 0xd7c1ae806900ce 0x2f3c496401b86c2))) (q (q (w 0x2cc4be84bd1512 0xe441c7838d07fa 0xf7c00d80c1118e 0x10c02688a3116e) (w 0x22f43a3857c821b 0x1b427486e91186 0x204c01a84d10686 0xe3c1c684bd078e)) (q (w 0x231c03088cb0726 0x22dc1ef801b0182 0x1f44021804d1146 0x1d43884061821a) (w 0x32c4098b1f03a6 0x125c1c68343006a 0x1842f9873907b2 0x304463810d0fa2)))) (q (q (q (w 0x13445188b707be 0xe441c7801b0086 0xe6c26188bc80eb 0x1f4406088c703a6) (w 0x1ec419f84b08223 0x44440984d109ba 0x1842f9849700ea 0xcbc1ef810d0fa2)) (q (w 0x19c032801b116e 0xd841af835d00d2 0x228c06088c70086 0x8c42d0401b809a) (w 0x6a435240438aee 0x1861d9847a809b 0x19ca032c01b0841 0x6c37940678036))) (q (q (w 0x1ae00d806a80d3 0x19da03ac01b0d21 0x6c37a40c18036 0x44600d8704821b) (w 0x261202dc01b00b5 0x6c58341838036 0x74e00d8bfe832b 0x2ab20f0c01b0ab5)) (q (w 0x6c49542318036 0x8ce00d8232849f 0x1a200dc01b0635 0xb4e01c82b98dba) (w 0x14240368a111049 0xc6e3b7872312fa 0x15042e986030c22 0xc7615986571212))))) (q (q (q (q (w 0xbc1e7847101c9 0x6640b281b90b52 0x1d145c8856f0976 0x13dc2ac832f0d62) (w 0x9c401f816d104a 0x100c4cb85f70166 0x240c26a823f0f52 0x9c2017c8b511ea)) (q (w 0x187c1e783111226 0x270452a80b307fa 0xbc22985cd0e8a 0x22d448184d50a72) (w 0xc6c30a402f91ea 0x150449f8805083e 0xc744848879132e 0x23d4017865d0cae))) (q (q (w 0xc6e0028270805f 0x70a18ec75b0c61 0x6140d484f304a6 0x3ac076824e830b) (w 0x49e093844e81db 0xd1a0e1c6d30611 0xc7e0a08309158a 0x1242191c21d0ccd)) (q (w 0xea2192c177062a 0x249a198c3e50882 0x17ec227433f8576 0x54c07243418d26) (w 0xd7e213862086bb 0xd862138aa50c41 0x93a1b2c111134d 0x93e2a1853302e2)))) (q (q (q (w 0xe360d485e50b31 0xd721c7c4950059 0x29e43f1435d8156 0x150430a439185de) (w 0x2e453087308727 0x315c1c882ef04e2 0x2e453080088723 0x319a1cdc271072b)) (q (w 0x87c224824d0c36 0x13427683990bca 0x136433c404d8352 0xa4c412421f87d6) (w 0x1f8a1ccc391049b 0xb3c4218399005e 0xea65698333090e 0x29541d9c2930fc5))) (q (q (w 0x295a1d4cad30752 0xfac2f64235846a 0x226044845e878f 0x20342cd80b30f95) (w 0xa2c14782910793 0x12c1fd80e487b3 0x1086165886087e3 0x118a224c9bf0afd)) (q (w 0xb9c43040898112 0x202c1ac87e485cf 0x7600e87ec889b 0xd663e483590f81) (w 0x11ea24bc2b10459 0x126e1f98499876a 0xee224ec3210011 0x13602681a30656)))))))) (q (q (q (q (q (q (q (w 0x128e0ab814f0059 0x2bb20c3c32f030d 0x2522258c5ed0eb6 0xf842f644b7933e) (w 0x13161fd803e8987 0xd36059834d04e1 0x17443718a910b99 0x100c32985f4898f)) (q (w 0x180c2b5848a8807 0x12fc23e85d30a6e 0x133e0d98c98899b 0xa8a268c4d30ce9) (w 0x127a14ec29d0b92 0x5ee29183f702f6 0x67c272c6af0219 0x30ac4e18b9089fb))) (q (q (w 0xfec06f44ff8a72 0x2cc140811f0252 0xea445a411f8186 0x178c036830708a6) (w 0x22094c157092a 0x210c1d4c1910302 0x41c48f402f805e 0x1cc42d480b1191e)) (q (w 0x562282c0d507fa 0x15643d48909118a 0xb5c42183090d9e 0x4a4282852d0302) (w 0x25f425e88f5025e 0x91446f8a550562 0x244017856d1206 0x24ec059827107fa)))) (q (q (q (w 0x155443a41298ae2 0x2e4c17988431212 0x1cc41e7852d0302 0x394020813f069e) (w 0x9c401783070252 0x25f4059893b07fa 0x47c2b888f50bd2 0x16a41e7402f904a)) (q (w 0x12ea094c3f7084e 0x139c2778505865e 0x25423d44e78e12 0xf42d5409581ca) (w 0x324c621403d8346 0xf2287c9b30a0f 0x22340398907075e 0x141a01ec8210a1e))) (q (q (w 0x305a1d7c821000e 0x127c38183110d2e 0xcac10d8523009a 0x70431a816b0d6e) (w 0x16ac02283830406 0x1a3c0ef404d869a 0x1340bd821a83bf 0x165445880e302d6)) (q (w 0x13e40ef81c1012e 0x80c2d58045038a 0x2234039890718ca 0xebc0e489b3098a) (w 0xf6593803d1042 0x16ac0228b271235 0x1cc483803d11fe 0x143a01ec821111a))))) (q (q (q (q (w 0xf6410803d0346 0x2982022c2ff04e1 0x2c9c0228821007a 0x11660f82a8807b) (w 0x13632881051085 0x20fc03985e11085 0x38e156883e812f 0x18620b5c97d107d)) (q (w 0x874496417b8b5a 0xf7c19582350492 0xf3c209883514c6 0x7161d2882d0f22) (w 0x1f9c4bc83df1069 0x7120e4c82b015a 0xcac58283110626 0xe9423e883507be))) (q (q (w 0x17fc0e485d30a6e 0x14dc3a5817b0b82 0x30f42f7882b074a 0x414421893b0ca6) (w 0x140c41e882f1072 0x5ac25e85090a1a 0x20fa071c83f01c6 0x41461e404d809a)) (q (w 0x75c43a416b907e 0x298c3018a55083e 0x174c29b83a50336 0x17c42788839105e) (w 0x20f4596865307fa 0x1d2c0718807009a 0x12f40b581051086 0x107c0eb40e3907e)))) (q (q (q (w 0x180c3b788750c2a 0x5b461586190e46 0x174c29b8a5504e2 0x194c026883d0166) (w 0x5ac08288430e96 0x20e2026c0e3107e 0x25f43e2804d0ae2 0x20fa026c7c5107e)) (q (w 0x1363e2804d1276 0x201a071c12d089d 0x13441580970526 0x1b42ba858a809b) (w 0x25e1fc820480db 0xf3a082c2970f89 0x2cc1ca412d893a 0x2ac20b5c56304e2))) (q (q (w 0x1340598271052a 0x28ec2bf419b9056 0x1340cd8104838b 0x85c0cf404d9056) (w 0x1632082c4a50952 0x474016419b8caa 0x38e0718642823b 0x14620e4c0b307e1)) (q (w 0x107c4e741d78a36 0x8162b1826c83bf 0x211a10dc03d10b5 0x90450c42358522) (w 0x9261a688168483 0x287455b84eb110d 0xbfe0b58846855b 0xe563e582910712)))))) (q (q (q (q (q (w 0x171428243af8166 0x31143ab43f18356 0x220c1f085d10bda 0x127e0b58388893b) (w 0x25ac50382d70939 0xf842ea85ed0eae 0x211c30488830882 0x203224ec5d107b2)) (q (w 0x211c24e84db02d6 0x222c087865b07b2 0x15c10e81fc821f 0x7ec1e587cb039a) (w 0x2cb411c83fb03ee 0x5ac188880d079e 0x12341ed852b0902 0x1b1c35e89c11856))) (q (q (w 0xab43ab87630eb2 0xccc44185d907c2 0x14e42e8887b0f3a 0x7f65d384d3009a) (w 0x17640748b2d07a1 0x14e40b58883101a 0x21f41d284d3009a 0xd1428a40e983fa)) (q (w 0xf3c22c85bd0976 0x5941fb852d0bca 0x9c417283890252 0x3a44cd816b101a) (w 0x121c4f187ed0bd2 0x43c02685950ba2 0xa3c2cd880c81d3 0xb2c1d780e9108e)))) (q (q (q (w 0x187430f82b10842 0xc6c0aa897681d3 0xf94005410f8c3a 0x3a408788868017) (w 0x161c0718b5081d3 0x1cec21f811081c7 0x85c56a8581091e 0x11f40128ad7094a)) (q (w 0x103c04e824e821f 0x5dc0f980ff0202 0x174408783350922 0x11f426c85d7004a) (w 0x123a04ec5430a66 0x7b4184811b0c5e 0x255c56b8491042e 0x118c04e830d0616))) (q (q (w 0x131c0a082bf08d2 0x27043b1867d0dae 0x1d5c34680250eb2 0x1c64524853308fa) (w 0x13642e885ed0ec2 0x1fba04ec3eb0bae 0x150444f809d0742 0x11f4185849102da)) (q (w 0x17442f687591382 0x3fe2eb84d907d6 0xc241c882df10c5 0x104c22e8bed0262) (w 0x7b40f8880f01fe 0x227c248833d02e6 0x11f4186830b1136 0x27043b186d7098e))))) (q (q (q (q (w 0x17b43b086eb0eb2 0x175c26c83eb0ba2 0x1ab207fc5410a52 0x4c608280370d0a) (w 0x286a0f9c1ff10d5 0x2720fec823069a 0x3bc152409d882e 0x19b40f9860b04ce)) (q (w 0x5b401286c30222 0x3fc2a1853303d2 0xa5c098832b03fa 0x1d84375817702e2) (w 0x7c414587570d1a 0x12440b9848b0a82 0x17b43ac89c108fa 0x175c26c83eb0ba2))) (q (q (w 0x67c12340ef8bd2 0x67a0f4c2df05b6 0x7a40f941ff842a 0x7f407786a90e76) (w 0xa2c14b81310656 0x1b5c26385e90612 0x1a343b086eb0ec6 0x5dc0b9816d0eae)) (q (w 0x12440f881ed02e2 0x270424585330a82 0xfac2e885ed0eb2 0x3be23e84d90bae) (w 0x11320f4c21906e9 0x208a0f6c359069a 0x1f020f8c34d1516 0xcac0f882159262)))) (q (q (q (w 0x1d843758681006e 0x5042eb83eb0bda 0xd3410a4219828a 0x91e14587c6842b) (w 0x2a6210ac215102d 0x86408882150656 0x3fc0778141028a 0x5dc2a085330a86)) (q (w 0x1244245816d02e6 0x1d5c3ac89c10d8e 0x175c1f585d10bda 0x1a52077c47d09b2) (w 0x1ab403583d70232 0x129410b8025020a 0xa2c035c5d70656 0x17b43ab868d0d8e))) (q (q (w 0x160207fc5d707d6 0x466088873b0f42 0x85c354828b033d 0x75c131806a82ef) (w 0x1bdc33684231492 0x274c0b8831502ee 0x250c10b81190a66 0xc4c19584a51532)) (q (w 0x1a3401280ef0616 0x1b1c3b0871908fa 0x1d644e084c70eae 0x13641f585d10bda) (w 0x131c08c8b530bae 0xc4c18587591382 0x85c3638a9901de 0x250c23e832b094a))))))) (q (q (q (q (q (q (w 0x17442f687570d1a 0x4662eb84d907d6 0x6c0b886ab0209 0x150414582c113a6) (w 0xcac54c81191422 0x1d6449e89c10d8e 0x17442f687570d1a 0x11f426c85d707d6)) (q (w 0xd9200dc0ef0616 0x31241608569044a 0x4660f184870a82 0x4120bbc0c10a99) (w 0x46c1708467066a 0x85e2048466842b 0x160210cca49074e 0x2b5a0cac73d032a))) (q (q (w 0x102c19a867f02c6 0x10fc10a846308ce 0x1c643ab868d08fa 0xfac2e885ed0ec2) (w 0x41210ac5d709b2 0xcd433f8ad702c6 0x18bc31682e308ce 0x6543558215091e)) (q (w 0x11f43ab868d004a 0x1d8438c821906c6 0x175c26c85d10bda 0x1e43f0419587d6) (w 0x6c03cc29703e2 0x3bc18583130232 0xfac2f68759127a 0x174426385d709b2)))) (q (q (q (w 0x102c22f41f1852a 0x9840cf4215881a 0x7842a6416382c6 0x108c234845f026e) (w 0x85408885ff0c0a 0x58c33f41e18dee 0x78414a84a7062a 0x6c0f884a5066a)) (q (w 0x94077830b0626 0x1c6423e87570d1a 0x13642e885ed0ec2 0x1e20b1c3eb0bae) (w 0x147c4e981e70a6a 0x27044b1847d0a66 0x17442f68759127a 0x85c23441e78bae))) (q (q (w 0x4dc0a38066842b 0x1abc0f3810d042a 0x1c640f081630d56 0xc4c18580250ec2) (w 0x129414a83350036 0x1d5c346847d03e2 0xfac2e885ed01de 0x67a09bc5d709b2)) (q (w 0xb04517828b02e2 0x4dc35480790a82 0x27040f884a7052a 0x1d5c3468759127a) (w 0x175c1f585d10bda 0x4de00d847d09b2 0xc2414a82c100f1 0x150419f81ec828f))))) (q (q (q (q (w 0x51c0a28759127a 0x11f43ab868d03d2 0x1b5c00d8137045e 0xfac2e885ed0ec6) (w 0x6c03c85d709b2 0xcd4252401b852a 0x8c408d806f08ce 0x5840fa80550306)) (q (w 0x444354873b03fe 0x131c4e98533013a 0x1c643ac89c10d7a 0xc4c18580250ec2) (w 0x7a4145829501de 0x5043b186d70612 0x1d5c346801b057e 0x11f41f585d10bda))) (q (q (w 0x7f2037c4d90bae 0xb7407f807983e6 0x1292031c5e900c6 0x7e419b810d0a3a) (w 0x19c02a808b0432 0x1aac357806500c6 0x5b42448171033e 0x1d6449e86bd00de)) (q (w 0xc2c01287610e32 0xa2c14a80ef0626 0x1d8c36b830903d2 0x1a3400d82bf0282) (w 0xfac2e885ed0eae 0x15626c85d708fa 0x22c08d862f02ed 0xcd419b819508ce)))) (q (q (q (w 0x15456b8943094e 0x1c64263830903d2 0x1d5c34680250ec2 0x1b5c14a80ef08fa) (w 0xfac2e885ed0ec6 0xafc0a085d709b2 0x75c08840558036 0x8c07d86a9013e)) (q (w 0x18e0b881eb033e 0x1a62032c30100a9 0x9243f087c90b22 0x16040ae80a10f42) (w 0x444354873b020a 0x18c073802280df 0x1bc29989d302e2 0x1b1c361847d15ae))) (q (q (w 0x19f43ab896b0d1a 0x50414a83151382 0x6c14b828b057e 0x15411781190ec6) (w 0x24f4077830b0626 0x13641f585ed0eb2 0x8e2e884c70bae 0x274c151816d00f1)) (q (w 0x17a4299851b0a3a 0x119c222811506ca 0x464011832b066a 0x27043ab86c3098e) (w 0x1d8438c8759127a 0xa5407783130616 0x15411782bf0282 0x17442f6801b00ca)))))) (q (q (q (q (q (w 0x8e2eb84d907d6 0x5c405381ef13a5 0x1aa434f819f0002 0x1e2000c11100d2) (w 0x274c0b681e5053a 0x107c08a80010a66 0xcac19a846908ce 0x17a401184a5094e)) (q (w 0x1d5c34686c308fa 0x1c643ac89c10cfa 0xc54189830b0ec2 0xafc0a0829501de) (w 0xa5c1458055045e 0x17b43b1801b00ca 0x175c26c83eb0ba2 0x420b8b228003))) (q (q (w 0x17442f687610e32 0x5042eb84d907d6 0x5c44e940018036 0xcd40c181050a66) (w 0x27042318467082e 0xc2c3b087190eb2 0x9403386ab0626 0x17442f687570d1a)) (q (w 0x11f426c85d707d6 0x129c2bd83188047 0x274c0b8819f1286 0x30438781830a66) (w 0x175c01280670d56 0x43a012c47d09b2 0x941b18215066a 0x8f414580010046)))) (q (q (q (w 0x50414a8055045e 0x3bc18583130036 0x1d8434689c10e32 0xfac2f687570eb2) (w 0x175c2e884d9098e 0x174426c83248003 0xa2c1f2806a8037 0x136423e817102e6)) (q (w 0x48404340239286 0x175c2e884d90046 0xda011c32b07ca 0x150c14b83b10692) (w 0x122c19e8087156e 0x1a344e086eb0eae 0x174426c872d0e66 0xcac1f2800108fa))) (q (q (w 0xa2c14b8130804b 0x9401187030d2e 0x175c26c817302e2 0x8e19583e508fa) (w 0x1244012c9c113b9 0x175c2e884d90046 0x6a011c3e508fa 0x174426c8023004a)) (q (w 0x6e1f2847d0bae 0x8e18582b9062d 0x960448c6306f1 0x17d201bc07d04fd) (w 0x4ac22740558ca2 0x19629b8a9e80c7 0xcac1828beb0645 0x19ec1a340678bc6))))) (q (q (q (q (w 0x97c1748a1480d3 0x10542cb856880d7 0x1d6449e875712d6 0x45a037c7610e32) (w 0xd444eb40798886 0x31c3e540878baa 0x2094328881e8113 0xea41e182708117)) (q (w 0xc07580fc813b 0x133430c867d0022 0xd5c52e83710eea 0xe0a08603056e) (w 0x1e14080800f0cdd 0x5041388949014a 0x1cc1cc4011856e 0x25d430a409f8bd2))) (q (q (w 0x1f0a053c53d0ace 0x60a073c85d00ba 0x16ec5cc40eb922a 0x27604e804c81df) (w 0x4ec22083e31815 0x1cc44340fb8bfa 0x1cc04140ff91ea 0xb9c13741059206)) (q (w 0xd0c5f3833c821f 0x45e18e85ec822b 0xd6a08cc42f17d9 0x1672090c3b7008e) (w 0x1562098c5a30422 0x64c3ec4137858a 0x18541c08537009a 0x5163e5841f0586)))) (q (q (q (w 0x2ec55e82670145 0x9b433480a5081e 0x2f3424589870502 0x46c0b6816f02ea) (w 0x14dc2e98a1105ae 0x1f64184847d185e 0x1f1c25e8501048a 0x2aec2fb80970f86)) (q (w 0x1f8c3c287cd00ba 0x1f3c3e585e900e6 0x1c644a38483122a 0x1dcc36b87230d3a) (w 0x5143ba876f0ee2 0x1f2c20f81410586 0x28c02a87dc8147 0x1f2c2f480730fc6))) (q (q (w 0x28e0b587c680ab 0xe24039811b8516 0x2b0c353414580e6 0x27ac02641478c4a) (w 0x58e32d836082c3 0x4620b7c5d90fa9 0x1f2a08cc36d0aae 0x5de3f18171828a)) (q (w 0x1f7c1c4811b0f95 0x643e0411b8abe 0x65629c8abe8327 0x2eaa010c1a10041) (w 0x1743f1419f8476 0x68624f87df02e2 0x1da0ebc2cf0099 0x6c203bc26d124a))))))))) (q (q (q (q (q (q (q (q (w 0x260c04d822902d2 0x18c14041e18406 0x6c457e40638c8a 0x17d403182f70652) (w 0x1f7c08d81450fc6 0x18e3e581a1093e 0xc7a0bbc64b02ed 0x1d3c3a686d70e32)) (q (w 0xad42948a9f0363 0x4941dd87c90c42 0x9140a287e30236 0xf7425e81a10f86) (w 0x17cc27887cf0bea 0x127c3ef817700c6 0x1f2c0a287e30326 0x49403687dc824b))) (q (q (w 0x18c3e581450fc6 0x18e24f87df02ee 0x1142092c2270099 0x109c24d8475029e) (w 0x53e1da84010cb6 0x1320bbc34d1019 0x24ec02e419396ee 0x178417787dc8343)) (q (w 0x23fa0f2c5e9020a 0x1f7444581e5052e 0x81c02641e785de 0x7ae166804c83d3) (w 0x1320f6c2530099 0x60402641918322 0x7be163804c8303 0xb520f8c5490099)))) (q (q (q (w 0x78c0ee41f383c6 0x65e0f1819683bb 0x1320fac54f0099 0x78c54d41f993e2) (w 0x81e0f18b2c83fb 0x132108c9c50099 0x2d5c02642178676 0x896331804c8433)) (q (w 0x6fa040c0810099 0xffc02641bf83c6 0x7660f181d8844f 0x13206bc1e301ad) (w 0x78c07c422993de 0x6260c4804c81f3 0x132117cacf0099 0x3cc02640138026))) (q (q (w 0x8c61de804c81e7 0x1320c2c1850099 0x78c074423d9882 0x1361d4804c81d3) (w 0xac45eb81b50089 0x17a40398c1904ee 0x6d60c085a8808b 0x298436580451019)) (q (w 0x1164488089035e 0x1cc1c8824d0fc5 0x60409280ff008a 0x1162f4857f078a) (w 0x9c207fc18104e1 0x3fe07f80090322 0x24343e34045808a 0x78e0d78088824b))))) (q (q (q (q (w 0x412124c18b04e1 0x223c32e85e9008a 0x112126c659018e 0x93403989090166) (w 0x17a4082865901fe 0x3cc00440458cba 0x11423040f38462 0x1143298460808b)) (q (w 0x4160c88008808b 0x1a9a114c22904e6 0x192c11e8a0d03ea 0x7bc07941f583ae) (w 0x39e09c80e681e7 0x25220c0c1811292 0x39e0c080e7020a 0x9c405c86cb0011))) (q (q (w 0x39e073804d1292 0x17d2082cabb0249 0x8a2092c93b0746 0x4120c0c1eb016e) (w 0x39c49d81a1024a 0x68662387e0824b 0x8c6022841f0831 0x203c3c680031035)) (q (w 0x8c4149808b0fca 0xe2f48073008a 0xe00182931045 0xc3f080550f81) (w 0x3cc43a81f5008a 0x17dc0ae8013014a 0x134138857f077e 0x42001c5e9024a)))) (q (q (q (w 0x1dd41b783ab0cfa 0x14dc52e84cd14c6 0x68430185d3048a 0x1f343ec87dd0f86) (w 0x4631487e10f82 0xc00883e31615 0x9c4009857f02ba 0x19440738045009a)) (q (w 0x21d40fa8b15024a 0x60402e85e901e6 0x25240da83ce8007 0x27400180b307fa) (w 0x2e40c882728007 0x440fc80088023 0xe444db401183ae 0xeca02ac5e900e6))) (q (q (w 0x209402a885f005e 0x17a403980030722 0x83a02ac2770007 0x40407e848b06ee) (w 0x1dbc0ba867d0e46 0x297430c847d0eea 0x4c44385d30a6e 0x1e740418333012e)) (q (w 0x221a02ec0a50c06 0xac402283570026 0x22404181d7111e 0x15413481eb0fda) (w 0x17440640138006 0xac42fb84bd0a1a 0x4ec2f481ef10ea 0x7ac3f6841f0112)))))) (q (q (q (q (q (w 0x9a40eb888f008a 0x21f405c89a102ba 0xfe400180550026 0x4e001801310fa) (w 0x30bc04b405d84e2 0x1dbc391805d02da 0xac43c3888714ba 0x17a40f788750c06)) (q (w 0x15404181d7111e 0x2cf4138405d8006 0x17443e8357110e 0x20c04487ed0026) (w 0xac40eb81eb111e 0xe022800300aa 0x17a4039802f10bd 0xbe0f788608027))) (q (q (w 0x1182022c1e7103d 0x194407140558ca2 0x2eea02ac11900aa 0x4e42ca808317a6) (w 0xa3202ec5950106 0x194402e867103c2 0x640f980768117 0x1944338806d0006)) (q (w 0x95c02e808b00aa 0x1654009808280ab 0x209202ec1b300aa 0x165404180730aba) (w 0x1762f4805d00aa 0x26da036c2bb0005 0x17a42ca808300e6 0x1762ae805d00aa)))) (q (q (q (w 0x17a4039809f0fc5 0x1654041805500ba 0x17616280fa80ab 0x44203bc311070d) (w 0xb6c03a8059039e 0x8e40fd81f705ba 0x150416284f480eb 0x29fc137408b82e6)) (q (w 0x1f0204ec1d702c2 0x1cc40285e10416 0x156204fc7ed0bd2 0x12d42fa40a58582) (w 0xa4c3f640b98bd2 0x2e4073c7c101c7 0x1f9205cc09f0fca 0x2a7a071c09f01c6))) (q (q (w 0x20142ac86530e8a 0x1fc43f680730582 0x2e407187c1060e 0xc29e823b0bd2) (w 0x1f9402a87ff09ae 0x174c17240b9813e 0x29bc0e5847281c7 0x15bc3f581f70fd2)) (q (w 0x13fc19f82c1050e 0x1dbc07188050fda 0x30bc39487230d7a 0x135c2e981730172) (w 0x14f404f87e50476 0x2e602a87ff0006 0x39c05c85710ff5 0x1fb205cc09f0fca))))) (q (q (q (q (w 0x12d407340f380e6 0x2e3c04f87e50bd2 0x3ca04fc0b91006 0x27e04f88050bd2) (w 0x270428b854115b1 0x5ac3f440b9927a 0x1fb404f88010516 0x39c14a87e481cf)) (q (w 0x27e3f6809f1002 0xe4a073c0b30491 0x13641e340f38582 0x3f626d825881f7) (w 0x2a7a080c2bd13a9 0xe64448411989c6 0x31c1438012824b 0x209448381250fc6))) (q (q (w 0x2cc00840138722 0x209414a80128023 0x27a009c8910722 0xf7c17d40b7816e) (w 0x8ec29e8118824b 0x576214809e8233 0xf3c056c0ad013d 0x31a0b0c413083e)) (q (w 0x5d600985e900e6 0xd7a0a9c153013d 0x130425e8741166e 0x196c26c8811076a) (w 0x66a0c0c4d3008a 0x17a45224191876a 0x16a4020835a8337 0x2cc1388617032e)))) (q (q (q (w 0x25ac2ea83890343 0x31242fe876907e6 0x20441da84bd090e 0x66c269804509b2) (w 0x6060c088230982 0x24c09083cd08f5 0xe24362840102ae 0x60400986550322)) (q (w 0x11440883b50336 0x12f426984d90982 0x344366871a8243 0x64633082708303) (w 0x9bc0f484971045 0x4c17e85a50d32 0x64440d805f0a2a 0x6ac344827f0976))) (q (q (w 0x205c197871b0bb2 0x1c401d80930302 0x17a45228389023e 0x54656403b9022) (w 0xee1c4803b00a2 0x12ec02f822b071d 0x205c19781910bb2 0x1b340d580cf04fe)) (q (w 0x12ea067c5e90e36 0xb40d6827f0456 0x1120c0c32f092a 0x3842e688230c1e) (w 0x9bc0b68ab10562 0x9ec0c8881b04e2 0x270449e869d00be 0x55c07d87590ebe))))))) (q (q (q (q (q (q (w 0x174426c81810d8a 0x205c197881b0bb2 0x33c05780910322 0x47c408803b17be) (w 0xee2f48a450712 0x16a41ad84af06a9 0x1b1404c800704e2 0xec02080e5148a)) (q (w 0x17e1c485e9015e 0x13bc55886750089 0xc841ad801f097a 0x80c16b880b056a) (w 0xf8404f805f04fe 0x55c0a8808f0132 0x104072812f0d8a 0x174440b85d90076))) (q (q (w 0xe2405781911036 0x7ca00fc5e9148a 0x9fc0ac82f30252 0x2c40d68ab1020e) (w 0x1254016827104de 0x39440b85d9003e 0x47c00380af0082 0xec2f48a450712)) (q (w 0xf3c21381f2803f 0x16f425d834504de 0xd7425182f30456 0x1c6c0d5827f0076) (w 0x29141c480e5003e 0x10d4411405f8bd2 0x56413788c50562 0x23e08f8013092a)))) (q (q (q (w 0x54402281fd09a1 0x23c36284e70406 0x9fc16b805f07c2 0x1c6c40b85d90356) (w 0x1744072812f003e 0x29141c481911036 0x2ac4138405f8bd2 0x17e1c480b300be)) (q (w 0x8ac2de834b0975 0x4fc0d6827f0e36 0x47c01d801f00be 0x7e2f48a450712) (w 0x2bba01dc3e10961 0x53c022825d13da 0xacc0bc88230076 0x4c0b68ab11016))) (q (q (w 0x1f438d8bfd05e6 0x47c0238041027e 0x175c2f48a450712 0x13042e882d7102e) (w 0x1c3202fc81b08fa 0xf942f688110656 0x291440b85d71022 0x206c26085d10bd2)) (q (w 0x3440c8805f003e 0xe2400f828304fe 0x1c6a02fc5e9148a 0x17c4a48165002a) (w 0x53c022405f8712 0xe1c00d81bd1022 0x109c30483cf0622 0x278c16581591016))))) (q (q (q (q (w 0x2ac415881791046 0x1254138826f02da 0x3942eb811f0c56 0x13042e8881700be) (w 0xe240c8881b08fa 0x1f600f85e9148a 0x27040ab87590985 0xc440b28387006e)) (q (w 0x175c05883cf0e36 0x174440b805f01ca 0xe240c8881b0982 0x291403e8013003e) (w 0x1da01bc16d0bd2 0x2643ac83551382 0x175c1f081590bda 0x2c6203bc4c10ba2))) (q (q (w 0xdc21284710b1e 0x17c07284a305ee 0x4c2f48a450712 0x47c0b6807700fa) (w 0x1b0440b805f01ca 0xe2400f81911036 0x7ba01bc5e9148a 0x9c203bc80b01e6)) (q (w 0x1f40098019006e 0x191201bc5e9148a 0xf3c17b846f08e2 0x6c00083110946) (w 0xdc40882711562 0x205c40d807d0026 0x7c02f80e50322 0x2cc2f48389148a)))) (q (q (q (w 0x19341a0401b8712 0x89400085cd008a 0x40403b400187ee 0xb7c01d401f883e) (w 0x1a64000880b0026 0x24f434e801f1046 0x3ec26c87590ebe 0x204452a88170bb2)) (q (w 0x2cc00d83f707f6 0xe24059832d0712 0x206c05981908003 0x61c480010ba2) (w 0x404f80ab0321 0x8b4408401f8712 0xfec15b8013042e 0x205c2ec844d0032))) (q (q (w 0x2314411801f1036 0x291400d8001013e 0x2034000c5e90712 0x76409584928037) (w 0x48c0b481bf0c92 0x281417a82030136 0xc082801903e6 0x208440680730026)) (q (w 0xdc200cc60d0036 0x1dbc1d28723185e 0x107c1c0816d14c6 0xac414d8ae51292) (w 0x154022853d04ba 0x12f400984030006 0x15c440d85d312fa 0x208440680730032)))))) (q (q (q (q (q (w 0x5ec1b8401f8036 0x21d43018a65074a 0x12f440d85d3003e 0x644be84030ae2) (w 0x97402282b10a7a 0x1cc00980550006 0x6600d8821101a 0x7e00982b10361)) (q (w 0x7c2e680051035 0xca4408857f04e2 0x118408283dd07f2 0x192c5188b8f013e) (w 0x4c00c882305a2 0x114406807304ba 0x6c41080550006 0x203412d8104800b))) (q (q (w 0x11200cc00514aa 0xde410801b80aa 0x203202fc0731119 0x1de446801d803a) (w 0x222a03ec1191115 0x223a047c237040e 0x27ca03ec87d00fa 0x14b42d4409980aa)) (q (w 0xa040d6811c8137 0x17c63940ab84fe 0x1e9a067c0550b2a 0x137447840d18192) (w 0x38664080551162 0x21f2080c0550aa5 0x9c208ec88b09c6 0x55c07241238432)))) (q (q (q (w 0x48a023c401008e 0x195400941238166 0x13543908744829f 0x55e16085390b9a) (w 0x5a636d86d90895 0xaba0bdc2c9013d 0x193c009418183ba 0x66e1ef8a428323)) (q (w 0x6ae3ef80550fb9 0x22ba0d8c49f048d 0x4a0dac8b100aa 0xfdc4cc41bd8806) (w 0x6bc148888c83b3 0x1540f241af908e 0xce2f4803283bb 0x382000c2950001))) (q (q (w 0xc09140e19102 0x6be09c81ae8247 0x5d20f0c1e709c1 0x100c0ba41e59462) (w 0x4160828a4482eb 0xa9a0f4c2550445 0x135c0cf41ef8a5e 0x65626b8194833f)) (q (w 0x482032c4d500c9 0xc2c169412189b6 0x3ee2e880fa83eb 0x21a0fcc5d90459) (w 0x176401d40878b9e 0x42e2e7810a8077 0x19e20fec5dd06d5 0x15425042038b9e))))) (q (q (q (q (w 0x83e2e8821e840f 0x7a08bc5d5022d 0x192c009401f847e 0x8663268012842f) (w 0x4a10fc2f50025 0x18ec00942238c7e 0x8ae2c38012844b 0x4a116c63d0025)) (q (w 0xbdc009423185f2 0x9162898012847b 0x4a123c6530025 0x191400942498c86) (w 0x93e3208012849b 0x1142009c6490025 0x18ac32f42538c56 0x95e31582fc84ab))) (q (q (w 0x27a12cc62b08a5 0x10cc04f425b85a2 0x5460a8809e84bb 0x27a054c0a9013d) (w 0x10ac04f4107820e 0x98e216809e84c3 0x27a0f5c1eb013d 0x3dc21b409f8212)) (q (w 0x56607b81588213 0x92a07bc0f703e5 0x8f401641f387c6 0x99e20386268497) (w 0x12ec0cc86b30371 0x144404183a5065e 0x1f2c01a8055011e 0x914282426990fa)))) (q (q (q (w 0x10405480e4848b 0x2a60d787ca8083 0x78a136c16b03ca 0x2b4c345428384ea) (w 0x15bc21c824e851b 0xee40cc84ab175a 0x94437286c70d1a 0xd4014832b0f4a)) (q (w 0xe942fa83dd0f96 0x9a2014c8830106 0x13dc29c8afd095a 0x157c014888701ae) (w 0x21f408e80030be6 0xa0c42381e5051a 0x154569826d101a 0x4ec12d40298106))) (q (q (w 0x1d3438c8277068e 0x157c1d28441032a 0xf9c00180290106 0x180440682698112) (w 0x256c230426d9106 0xa4041826d1106 0x1a2c43e426d910e 0x3bc172426d84da)) (q (w 0x2032077c539011e 0x15444180ef1376 0x221c00180290106 0x25c1fc826d0cb2) (w 0x9a444340ef90fa 0x78a134c88301de 0x31c134880d018a 0x9b432c80ef02b6)))))))) (q (q (q (q (q (q (w 0x1b52077c0290106 0xfd443e888312b6 0x20c077821307f2 0x1c441a340298052) (w 0x8740c186c7026a 0xf542b4831300ce 0x11f429b85d300ca 0xff405440658992)) (q (w 0x60c20a892c80cf 0x1b6036838b043a 0x2a608a821d0e01 0x15bc15581270025) (w 0x14ec1c5859d0562 0x1b4430821f0152 0x1d34393830500ca 0xf7443d87330ee6))) (q (q (w 0xa444783fd0f96 0xcac26487a5074a 0x20c1fc887d12b6 0x1b7c03383f51106) (w 0x1960f9879d0182 0x1a609a844300d1 0x14a429b8189110d 0x10c0988311101a)) (q (w 0x1b63a181251466 0x10c09885290311 0xc1427d80228087 0x1b1c34687191532) (w 0x203402187430e9a 0x28cc188800d0196 0x1f2c1ee812504a2 0xe94014888f07fa)))) (q (q (q (w 0x20c26487a507ea 0x220c1fc887d0656 0x8342d04043910e 0x1ba434687470956) (w 0x10a054c5770dca 0x223c2bb80a90e4a 0x1e941fa83a50052 0x21f419580830992)) (q (w 0x4a021c88307f2 0x2e0421c8013843e 0x24f420d838b08be 0x30637487150dce) (w 0x16fc132824303a1 0x2e04301829d0542 0xbc421c801310c2 0x1ae436480b501e2))) (q (q (w 0x43401881430d42 0x21ec3ce80c10306 0x2fc033827512b6 0x24f43618043017a) (w 0xc143638a990dce 0x220c19586e50d1a 0x1c540ef84c90f4a 0xa444783dd0dd2)) (q (w 0x21f41d283fd0f96 0x4e04183f507f2 0x121429d823309f9 0x12942ce84ab0b42) (w 0x2a6418280130ade 0x1ba4363868d0e8e 0xf7443d879d0dca 0xfd41d28029111e))))) (q (q (q (q (w 0xcac04184c90f4a 0x19c13a83f910fa 0xff43e58883017e 0x2fc03440138086) (w 0x13240ea80648063 0x1f2c3d2832b0062 0xfe443e888307fa 0xc604183dd07ea)) (q (w 0x220c0188b850dc9 0xc61ee83f910fa 0xf74066801308a9 0xe941fe87cb1106) (w 0x20c1fa83f910fa 0x2a459a806c8027 0x132419580130062 0x1f2c44183dd0f4a))) (q (q (w 0xe94014888f07fa 0x20c1fa83f910fa 0xc651489a08027 0x1a6c12c82250971) (w 0x6bc02a86010352 0x203418180308087 0x12f4288811d110e 0xfe4197887d00aa)) (q (w 0x4c36a40318026 0x19e05b810e80cb 0x1d1449e81370486 0x20c02a800300fa) (w 0x174c01883f507f2 0xa44478065110e 0x90c1c080668063 0xc4021880c80cb)))) (q (q (q (w 0xa41fe87cb065e 0x4e00983f507f2 0x9fc16b81d31105 0x6e454f819918ea) (w 0xac42ac86b10e8a 0x221c06b8277006a 0x25c2f885f510fa 0x4c43d879d035e)) (q (w 0x223c041853d0112 0x15404781b30052 0x22c0ae40318006 0x5fc44340358826) (w 0xc425e811d09ae 0x6cc063808300aa 0x31d40ed81fc8063 0x4c16287890bea))) (q (q (w 0xa4447853d0112 0x132c0018055011e 0x10e018887d0106 0x1e1c02180b70635) (w 0x17d40328c748087 0x284407187230ede 0xc402188870ba6 0x4c014888f0106)) (q (w 0xd5c63a40318006 0x166c15880b70b06 0xa4447808304ee 0x17d444186650112) (w 0x2f4444389bb10fa 0x4e018880d0026 0xa65338a611341 0xc6056815d079d)))))) (q (q (q (w 0xaba021c21f0491 0x28744414065831e 0x31da033c013111a 0x4c44685eb17aa) (w 0x35a034c93d1382 0xbc138821f038a 0x28bc301816d10c2 0x9dc15882a9145a)) (q (w 0x221c29b8013111a 0x6bc45083c880db 0x270429b806900da 0x4c0338759127a) (w 0x58c4474069910e 0x1c412b406d9116 0x70413f85e5009e 0x7b40d180070326))) (q (q (w 0x220a027c1550166 0x221c3ab84ed0016 0x18242e78a2d0bda 0x2564430888f0562) (w 0x137c0c98211045e 0x21f4068804f1116 0x1c05987cb02aa 0x4c44685d50346)) (q (w 0x13e2698b908017 0x1eba03ec0990c41 0xfac08b8c631356 0x1d8438c875712d6) (w 0x41c5d5078e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11275280449),(1,2039852),(2,12684951592),(4,1327236),(5,495231330306133144819621953580),(8,16979796012),(9,2039872),(11,9445732883617782431840),(12,16711483432),(13,16711024680),(14,756671264361807900),(15,502299312704857699515672937171001507422237),(16,1814694741419613348008145838254556868258111653805836861444),(17,3911160153072286081028),(18,19184980752107063317480451345890478286796806539945834707140614),(19,14093884498194169970750),(20,100616656584768),(21,7748752016770491319457928920629279),(22,11678236816),(23,103908144267308),(24,972885281919991836),(25,136897721016344),(26,1032508790527695305848186576937),(27,92367030714408),(28,1459208065542299652),(29,314473344264642985150927847483),(30,136351723749416),(31,14496899225),(32,7969898751338826735644),(33,1153052359041409150),(34,16107044904),(35,905307647674294368),(38,1351724),(39,111225640025578959595380781),(40,900812294115631236),(42,2040049),(45,27404360062709431466254141568975897514718521327620),(46,314474553190431069082333978649),(47,16644038776),(48,77380144776890474221011040),(49,139100503080984),(50,855786744947392541),(51,1693415589076992064),(52,8412278309694363861056),(53,11585127268431583174698),(54,68177237901376),(55,7646782895129944053456180968382552),(57,8523808833),(58,224496517633702051110784440429413223650277582306516998),(59,1116985073074700316),(60,103367511445549738097106975),(61,13134617770966043172905),(62,1153060609002799224),(63,5350015188124945465374),(64,1085478022457532460),(65,95043827765142273628723855098519666610442720069787654),(67,314474553374925539116661047341),(72,972878135094853780),(74,633891799003907605258438844512),(75,16711753830),(77,108314647519397),(78,139098489094188),(79,8117288053044910587932),(80,945881095376780154737839562781),(81,92918933536792),(82,126035128849273409797201961),(83,309519165813086324480763338793),(85,855784545320042598),(86,10268876828),(88,120959769190533),(91,1220636),(92,1032479775975983161420953264169),(98,100616656584806),(103,141303418388576),(104,109959283679257),(105,1697925786243924028),(107,1026913078312542245),(109,972877585339023496),(110,534850852836411352306643288212),(112,125357748199465),(115,11342651436),(116,9482765968504403787821),(117,32154296157679423470250125425808256588011444240390),(118,2150123604822501335320604474130436),(121,14020088501504192290861),(123,1135011022428807197),(124,138550947848237),(125,13872496543862459473993),(126,309521584181274924597673041961),(127,1212460),(128,132507057823864),(129,103365435662400),(130,100066833662017),(131,121508719763484),(132,1135028615823237149),(133,2535603294400404379152103252656157),(136,1769972933713297474),(137,1121517266648899732),(139,314473646680619379888812179544),(140,111225787599524400567001129),(141,139098422247448),(143,100616589533337),(144,50779349008813755703238701),(145,10268639276),(146,99136086636484344456749124),(148,9334795684306259968096),(150,990910678767517844),(152,13577312604388730732591),(153,1139531664621174848),(155,126035128849273408454991901),(156,12214345753),(158,1116992771199606825),(159,905319193217540233),(162,83571407069208),(163,140754468774076),(164,125355668176996),(165,285879952189643879282485629734479129802061866678222854),(166,136350717378624),(167,141303418437728),(168,88520954880028),(169,88520954478620),(171,309519165702428374188687728676),(172,725166411089715229),(174,14831845404),(176,7969876229490519842909),(177,16980516960),(180,11990951162494266949678),(181,1499305),(183,83571004858392),(184,10201587736),(186,16711360608),(187,84118411411496),(188,314474552747727231760134938660),(189,12685107228),(192,70729171052472615052722221),(194,1085468126852464684),(195,1031434278112927846),(197,11342749740),(199,10604470301),(200,141304223744096),(201,12550742060),(202,13577312600538829135913),(203,8412471993069535789101),(205,106389641527147772961693728),(206,1720444884026351671),(207,13577312605488040747049),(208,285867530552047605607779284594541712365807970066153517),(210,92919941062758),(213,83570937692184),(214,100617059360870),(215,1490969),(216,83571004416024),(218,109959216758856),(219,15237690705058577702985),(221,945881095376874730880709836847),(222,136899466346592),(223,131403116503085),(225,13613989894462315560992),(227,13134550210374026240036),(228,110512261300377),(235,16980090924),(236,120959433646176),(238,16711491696),(240,1117024664284954729),(242,16980582553),(243,16107511920),(244,9445818463005349060753),(245,12683935772),(246,132503030800428),(247,128453054316014660380745773),(248,132507057872940),(250,3911115109379162546180),(252,314474553374916524219818278957),(255,10846969271807239315490),(256,1026932878649893029),(257,309521886523486862689130184764),(258,1540265),(259,9445854487402106789991),(260,13872496543862459400233),(261,16711491737),(263,2535603294400404365641304639086652),(264,16979927084),(266,12986944727089064575008),(267,141304224751742),(268,141304224686206),(269,136347495350312),(270,2150175607069896720337866078683142),(271,105015911309438),(273,131406606360702),(274,141303284752510),(275,8560050449808729817132),(276,12617678892),(277,132507192090750),(278,141302211010686),(280,105015642677374),(282,100063678824473),(284,742796666782169733297973993489),(286,105015642808446),(288,111225344855152483302219793),(290,1058455874735947878),(291,141303955308640),(292,140753461821566),(293,860288144746086526),(294,140752388079742),(295,140753462083710),(297,14966571135),(298,1157563659344281727),(301,16980090908),(302,16980353052),(304,121509792972828),(305,139103052759068),(307,1139531664620781612),(315,1540160),(316,114856365141704414031691836),(318,37178933551661625973080100),(322,15705120965),(335,107599010176718108034105380),(370,38387674926352966432956457),(375,1384601),(383,11341922358),(386,108203214796076295335501894),(387,136902687793254),(391,13134604257418583777347),(407,1638599),(408,38387859407304502142492745),(415,14020088509751603191853),(422,11342651478),(428,83566776254488),(431,140754468831328),(435,314474553190431069634908659741),(445,128452353245149422426816524),(446,103367843486943064869093398),(447,140754468577477),(448,14020088508101597437981),(449,136345952133193),(451,13134626772667739963428),(452,11275534457),(453,14020088508101597700156),(454,1085468126852743270),(458,10201538624),(459,1139547060871864440),(461,100616656683160),(470,12396644407632368042000),(474,132505178546272),(485,7221280614359363798183568682098724),(492,991287),(493,13134568226422339960868),(504,1085498364362252390),(505,14564270176),(507,14563876960),(512,119310501748832),(520,15495814512753783824410),(528,139100905013306),(531,16980353120),(536,309521885859327508242703425577),(541,7140254967139149950700523096711237),(548,12617851029),(551,14966571105),(554,812122821726039217393512292360),(560,17181909088),(562,8053981248),(565,122610379333728),(566,122610379268192),(568,141302076547168),(571,8191345279406278180960),(572,1157563659344281697),(573,9445723876418527690848),(588,77380144776890473952575584),(593,95668317397088),(598,131407277252710),(601,130857454321766),(603,109962505429064),(605,130855172620390),(610,13490266265),(615,12617850924),(626,1328620170230988866),(628,136904835899494),(630,128108473950310),(631,132506789159014),(633,132506788896870),(635,8855486619451510816871),(658,9298019303495060914296),(662,104465886912675),(688,1693419987123494985),(689,1384613),(690,1720444882952609847),(691,111225787599528249327460393),(696,1876121),(703,1327253),(717,1384596),(719,15369576550),(724,13221798050),(742,111225344823623436009480237),(754,12282282143),(778,1711436585126035516),(779,945856314463810666059197759590),(796,314474553374930040517533818940),(821,100616656568422),(833,3252489),(835,13135108664975163940900),(836,1044943977483362406),(838,3383655),(844,16980074644),(845,104465886945382),(846,3481969),(849,15571132633),(853,3252519),(858,3547433),(861,309521885785355860172880551948),(862,3547437),(864,1630311),(865,3383611),(867,3383639),(875,3547457),(880,3763460089245669244944),(884,3449161),(895,1085496718383431782),(908,3514721),(913,3449189),(922,125355198283876),(937,89070643478552),(947,13872514559910437724247),(949,139103926198336),(963,16711983305),(969,37783433332437438158970921),(1034,139104126632000),(1078,20771540473460427820876360792882413597),(1082,12483231802),(1098,309521885896220999688992956457),(1104,16644489257),(1116,1080989268317249641),(1159,83571004678233),(1163,18777536198219978401174215792364224537),(1180,900803496478572609),(1181,17181909145),(1182,3416445),(1188,1343641),(1196,70125076996477583451422852),(1201,3449209),(1205,3383679),(1214,16712007833),(1216,127558718529700),(1230,12617678885),(1232,10872717376),(1240,797230050293841964),(1242,2535603292889062664220725840674864),(1244,136904768561305),(1246,136902687924377),(1247,12617851043),(1248,3416421),(1253,309519165813032273039031902240),(1259,14020097521898190503981),(1267,140754468831325),(1277,16711753897),(1278,66526963769408),(1281,136349642924073),(1283,14093884496543493054526),(1293,1135043455740772417),(1294,13872496541113680330839),(1300,127558718136453),(1302,309521886523486867637536489532),(1309,104465886945443),(1316,106389051208817216156344337),(1317,2454463750953957205017653802631204),(1322,1540249),(1326,14020088513050473963580),(1327,12282249348),(1328,100616656674968),(1331,1384581),(1353,684600475647549464),(1359,111225344855152483302449200),(1360,1080989263283986477),(1364,12618253054838561243223),(1379,18611443541021799205431631442608496683),(1386,2576128492272046993798200480104454),(1393,107598678076772488548032553),(1396,1212477),(1397,314474553374925539114781876260),(1414,15705145408),(1421,14093884494345543311407),(1426,139100905013276),(1428,140754200338601),(1429,107598678076773038303813667),(1440,107599010140684363212816420),(1442,402943173672859391269022351191967659212808),(1449,107598678072269438676475945),(1456,2535603292889062637183731960750121),(1460,309521885896220999688657412137),(1461,9187559537972519706665),(1464,2576175539736601717350269737992240),(1475,1135009372893569078),(1495,140754200109225),(1497,111225344864159682825412653),(1507,136351657033848),(1510,44734867498205647991488604),(1512,136904567357609),(1527,972864940955304072),(1529,106390158035981287140491293),(1530,106390158035981287140098077),(1549,1135007169977524265),(1573,11342651525),(1574,136355146989688),(1580,7969736621752241520773),(1590,13909417057455933194285),(1591,8560113505701406736547),(1595,1711436585864364092),(1614,1026923529646145564),(1622,11007107205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472573 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x107402c831306f5 0x13bc1ad40598a86 0xa4c4464089876a 0x16541c488210356) (w 0x87c07b408b80aa 0x148452a808f8492 0x48c02f8385189a 0x9ec21882448133)) (q (w 0xb406f8603008e 0x87c11e846b10ea 0x54c0568249049e 0x40404c852111e2) (w 0x47c09182c1189a 0x2084446805f178e 0x58c02a8905019e 0x26604583850826))) (q (q (w 0x173c05c87590411 0x23c13b40a989b6 0x58c0a78b0d0a42 0x54044408f870a) (w 0xfc44d083c110fa 0x10c4138888307ca 0x221c1fb80b301fa 0x17f42ea85450a42)) (q (w 0x22840ae82c5011e 0x104c045880d00aa 0x58c04c8001111e 0x2640008385161a) (w 0x2240f88b0c8113 0x22604c8001070a 0x222045c3f7007e 0xb14575408982d6)))) (q (q (q (w 0x512047c88f110e 0x286c4474099852e 0x2e606985ec816b 0x2f63ec8297110d) (w 0x1f7a05fca670011 0x6bc3e587c70516 0x154044808b0183 0x22e11e82488113)) (q (w 0x5c2d982530445 0xfc00040178112 0x2262f48a1b07f6 0x2ba2063c17d18dd) (w 0x8a2065c2b10892 0x12ca066c0b703d6 0x9ca069c4bb068a 0x12c06d40e382fa))) (q (q (w 0x9ba06dc3f30166 0xbbc0b840ef816e 0x3c60398001052e 0x78447884d51161) (w 0xe7c02c41019172 0x436056826a80b3 0x1d8438c802b0049 0x23c2012c75712d6)) (q (w 0x43e001802b8002 0x15fc0d185e5044d 0x2f208ac18b04e2 0xc47882710166) (w 0x37a05ec10f0316 0x24f41fe82791552 0x16e422d84570d8e 0x29c3a18745025e))))) (q (q (q (q (w 0xe9408c89cb16c2 0x392087c0551542 0x29c0978161069e 0x8f429641199396) (w 0x1040728197027e 0xd5411e809a823b 0x4740a880d5005a 0x2443608119073a)) (q (w 0x26e41438855023e 0x43c4558307080a 0x9c406480331036 0x15447780bd0566) (w 0x96c479860302ea 0x17a443a80b704de 0x41c1e740d5993a 0x44a087c405023a))) (q (q (w 0x22ac1d280a70826 0x47c29685a9021e 0x35416b82d910aa 0x9c406480331036) (w 0x15447780bd0566 0x9bc12d88f302ea 0x32742f48875016e 0xce40d805516d6)) (q (w 0x544016823d0155 0x2ae0df827e814f 0xfec05881070081 0x8f413f404194aa) (w 0x166c019802a81ab 0x4e43ec402b816e 0x41e05b81488067 0x1f6408382931035)))) (q (q (q (w 0x87c140402b8056 0x43e023802c820f 0x2cc138809b03b1 0x40b588548137) (w 0x28ec39a41138516 0x14b44a441199896 0x92410384ac824f 0x4be13f82170be6)) (q (w 0x1af40fb81cb00c9 0x2a841c080658eea 0x5b409788f301ee 0x1cd40578cad04de) (w 0xa040618119024e 0x5d40a0830905ae 0x8fc039802b057e 0x23c405e805511de))) (q (q (w 0x5ac40d40af8226 0x2bc08cc7d90526 0xe040f288f2815f 0x1b3c49e811902ea) (w 0x23bc01580bd015e 0x2be08988f100aa 0x206a08cc24708c1 0x66c14388ab137a)) (q (w 0x107c1c087730e32 0x50402a88ef11e6 0xac0ba88d503ca 0x215405e811311e2) (w 0x221c0578033015e 0x5e00b847a8057 0x9241278231089d 0x2be0db81068067)))))) (q (q (q (q (q (w 0x223205ec0f5013d 0x96c31241078026 0x2414089c19104c6 0x46c3f0412782ea) (w 0x48c0018a028237 0x2b4137412f820e 0xe2409fc1eb026b 0x8b404d4143825e)) (q (w 0x5741fb847b08ee 0x2943a28195073a 0x54c08388ff09ae 0x24c00b40a582ea) (w 0x11ac236802d01ca 0x8ac124824f0116 0x33c0a98261189a 0x22e2008498802f))) (q (q (w 0x764030820104e1 0x5c030c08b07ee 0x2f1c08f80a5019e 0xac0a980ad02ea) (w 0x46450140178286 0x5e08380170117 0xa4c00b81270235 0x47443e4017820e)) (q (w 0x37c13883e50186 0x136c0a183f700d2 0x228444181530056 0x41c480ad0bd2) (w 0x5740304093802e 0x4049888b029e 0x5c1c480ad02a6 0x184089888e80c3)))) (q (q (q (w 0x208200bc0170002 0x18640680010232 0xaf44304017802e 0x87c05582ae8127) (w 0x43c19340a58086 0x26c003837f047a 0x3dc213812903b2 0x30c0c7804d014a)) (q (w 0x2cc52a82710122 0x5c083838907ee 0x9fa003c0131142 0xb410f82af0442) (w 0x63c026804701ee 0x2441f280c310fa 0x2cc52a806904e2 0x53c447888b07ee))) (q (q (w 0xe2444180070322 0x4c08384db1142 0xb2003c0170056 0x63c05240478462) (w 0x2cc08f826f01ee 0x242388c58809b 0x3dc10f852d0136 0x22841378271009a)) (q (w 0x5c09781750166 0x1c000860d07ee 0x1360de8904802f 0x8f425180950059) (w 0x644213811f0136 0x5d4026885b0166 0x5c1fb8007050e 0x10a00bc0070002))))) (q (q (q (q (w 0x5c04540438ade 0x2952003c061000e 0x69c06a4017800a 0xbbc0b580c0809b) (w 0x1a030c013000e 0x7ac086408b85de 0x4643ef40918316 0x22c08c80c0812b)) (q (w 0x46410d409b84ea 0x29600381b30136 0x1c045809b0145 0x1e03080a5052e) (w 0x1f7a030c1eb099d 0x762045c0030246 0x270401a83db0622 0x1f0a01ac54102e6))) (q (q (w 0x134c0f0409b851e 0xba051c5e90056 0x176407e82030c06 0x9dc158888307c2) (w 0x2034447841f09b6 0xac0098077020e 0x1dbc1c0402f800e 0x2e1c391817b014b)) (q (w 0x212c04b879315c6 0x5cc2a0885902ae 0xa1c097805514aa 0xac2e988a10002) (w 0xbc082802f000e 0x107c03280f28157 0x150411b821f02f6 0xf7c524805a80cb)))) (q (q (q (w 0x15446c405b8876 0x33e2e6805b11b6 0x6d401c81691369 0x3561fd811c8073) (w 0x2f401c8413019d 0xf2c1ed85c3001e 0x73406a80e1112a 0x1c640fb8687039e)) (q (w 0x1b1c35e87230d3a 0x1dc43b980a700a6 0x1aec3b487750ede 0x3dc301833f0f26) (w 0x8dc2a0806510ea 0x1c01585d30116 0xbc574826f023e 0x2ac059827102da))) (q (q (w 0x14e05980fe8073 0xe601780010071 0x180c39180a506b1 0x1f3c04b879315c6) (w 0x6ac0b9854102ae 0x42e9808b0fbe 0xbc003802b0072 0x544125852c8073)) (q (w 0x9c402080d5032e 0x104c02d40418166 0xf6c1e5809f001e 0x14404681fb00f6) (w 0x1af44e08719002a 0x1d143a680e50d8e 0x173405387430e9e 0x3d402088b309ee))))))) (q (q (q (q (q (q (w 0x8dc44f817b10ea 0x295415883fd02e6 0x240429c897d097a 0x9c408f890500aa) (w 0x2cc01580071836 0xda40388180801f 0x3940848159031e 0x65c2d48015079e)) (q (w 0x3c07b85250a5a 0x306c08f827111ba 0x22c4828a5507fa 0x1f8401780b3000e) (w 0x3e01780010072 0x3c00ac0170f85 0x3c149802e801f 0xe634e8194805f))) (q (q (w 0x203400c82971041 0x211a007c00f005e 0x2c9409a402f851e 0x3a020c7cb001e) (w 0x41a028c7cb0022 0x8ac019405b93fa 0x222c40a86210ed6 0x7d420b84108067)) (q (w 0x15c07683a5043a 0x2cac1ed8195039a 0x8e40fb81fb16a6 0x1af44e0869d0796) (w 0x1d8c3ac875f12c6 0x14e411d827d00ce 0x136c2e8887b0f3a 0x220c019810707c2)))) (q (q (q (w 0x2954158842101d2 0x10402880d71142 0xac00981070f96 0x23fa019c00f000e) (w 0x6c2020c2170432 0x3c019808b0022 0x14603181048023 0x3c12d8033026a)) (q (w 0xb5c0e1819e80cb 0x8dc127824d0ade 0x1af403a830880cf 0x1c615f82370dae) (w 0x1c015844f00cd 0x1c438c821480cf 0xe941c1874f0e9a 0x5040b988b10b9a))) (q (q (w 0x1c63dc889d0a72 0x59c29382250a59 0x2c41e78a5f050a 0x187430f807107f6) (w 0x9c408f887500ce 0x2cc5e3869904de 0x3c015805103ca 0x19415f80070282)) (q (w 0x4f2008c0330022 0x8ac12740519276 0x47c03e8397089e 0x1c49d88ff00a2) (w 0x4402081ab0066 0x3e0198001001e 0xe240078293020d 0x2082007c00f0192))))) (q (q (q (q (w 0x400780118032 0x1f2a007c00f101a 0x134c034401981ce 0x3c00c810707de) (w 0xce447802b000e 0x175c15886030215 0x6142678861019a 0x41c1f781af0326)) (q (w 0x61411a404183ce 0xcc0f380410982 0xac083888f0032 0xd3200cc00f000e) (w 0x18543b789630ece 0x14dc048841f0586 0x2dc138403389a6 0x3040c5839a8083))) (q (q (w 0xac04585e90066 0xce00c8007001e 0x1852028c081096d 0x83a032c41f0586) (w 0x1f240b7841f0c06 0x62c06580e70082 0x142c08a40418326 0x10402880c10f9e)) (q (w 0xcc04581dd03ce 0xce00780070056 0x3c01980e70fc1 0x106144821a8067) (w 0x3c14b81b30006 0x3a00cc0190066 0x166a00cc0190422 0x166a019c00f016e)))) (q (q (q (w 0x5ec1374051815a 0x134024804680cf 0x11e060838d0d36 0x3a024c1e902b1) (w 0x1040d5404d85de 0x2eba034c1b303ba 0x1043ef4071842e 0x6cc02680710083)) (q (w 0x7c2e64071801e 0x29844df81390f9e 0x85c2fa83dd017e 0x13403480710082) (w 0x1c00781b30056 0x6ba00fc0330032 0x27ec0204069807a 0x10600781b3009a))) (q (q (w 0x77401e82ef0181 0x174c43640718366 0x4044588905074a 0x237203ac5950056) (w 0x81434d80f7015e 0x245c3a182d70272 0x22cc1f684d50b9a 0x8fc29c82bf0fc2)) (q (w 0x12fc2bf8bcc80f7 0x4e434d8a3b08fa 0xc242e682d70f9e 0x1dd43b886d70d3a) (w 0x82c03d8065083e 0x1c429c823f00ea 0x3c015801f0082 0x6415f80070282)))))) (q (q (q (q (q (w 0x175c525401f8066 0x302020c5d10982 0x1c62f4829700c6 0x1314007407585de) (w 0x107c48780b880f7 0xafc26085d70112 0x11e2f480470ba2 0x11c03ec5410169)) (q (w 0x3c0f3807500f6 0xac2f480330032 0x3da023c007003e 0x1a74102804f0086) (w 0x19414587710f8e 0x1ec03884790fc2 0x11c2ca8539052e 0x17a40198019001e))) (q (q (w 0x10e003801f0056 0x11e0268071003d 0x2d420f816f0171 0x17442f482bf052e) (w 0x24e403e83eb09b2 0x64015804d008e 0x1c00f85e90066 0x205402440078086)) (q (w 0x2cc0e483fb17de 0x30200cc04b03ce 0x13400780130052 0x15040204007800e) (w 0x1c0398464801f 0x96c12e8132803f 0xa600380f1111e 0xac45b4859b0009)))) (q (q (q (w 0x130423e80070bfa 0xa5400b40338056 0x2dc2f4859b00ee 0xfbc4ce800e802f) (w 0xac019801702e2 0x1da007c0b7000e 0x5e2f48005052a 0x30453386171341)) (q (w 0x13cc0288171052e 0x275c3b4896b002e 0x175401585e90562 0x3bc00780070bfa) (w 0x5da007c029003e 0xac00385d10662 0x10f40dd8ac6802f 0x159412f806b033a))) (q (q (w 0xe3406c866a8053 0x5c0148847007e 0x1d7c361896b00b2 0x6443e80fb0eae) (w 0x40c158842101d2 0xac43d888f02e2 0x6cc007801f0baa 0x9200bc00701e2)) (q (w 0x15ec294854313ce 0xcc408b85ed0082 0x220c304844107c2 0x1744137842101d2) (w 0x1e7443d80070baa 0x7c01584db0166 0xb4041807e8033 0x30c0d68b5306fa))))) (q (q (q (q (w 0x9fc36389c10176 0xbac3ab87590502 0xec2f682d705da 0x220c304844107c2) (w 0xf64423826f0842 0x203405984db0032 0x1e74447817101ae 0x7c2ea802b0ba2)) (q (w 0x5c00380f1001e 0xbfc1ec801e802f 0xe2200cc00701e2 0x6400b801f0192) (w 0x229c1ee8366802f 0x1744262887d007e 0xb1401585fd041e 0x6620f80070baa))) (q (q (w 0x1c14b805d1105 0x3f2012c02b0ba2 0x6400a829500b6 0x1c2ea802502e2) (w 0x3c00b802b058a 0x3c4445400f803e 0x3e0078017800e 0x6600380f100d9)) (q (w 0x2b4033401f801e 0x35c0bc808f01f2 0x11f426082ef0002 0x15402f802b0c1a) (w 0x372012c01f000e 0xa1412986ff0256 0x54c0ae803108ee 0x2cc27783b50802)))) (q (q (q (w 0x136c090880c8053 0x25ac0d0802e805b 0xa416289d70ed2 0x17f420083b509de) (w 0x440680250baa 0x17c00f802b001e 0x961778055000e 0xd43ac85611105)) (q (w 0x4406802510fa 0x17c0b882ef005a 0xac00f800f000e 0x40a6402580aa) (w 0x2dc096803301c6 0x7c01280c902ba 0x1c02f800f07e6 0xa5c441400f80aa))) (q (q (w 0xb14043802987d2 0x17c012802b001e 0x3e00f800700aa 0xe2406480c5035d) (w 0x17c01280c9001e 0x3ba007c00700aa 0xa5c44181f90562 0xb6015801f000e)) (q (w 0xb42f682c518d9 0x34414b887d09b2 0x1c02f85d5001e 0x154015801f0ba6) (w 0x1cc083400f804a 0x5a012c007003f 0x1e4370400f801e 0x15e4503824107a6)))))))) (q (q (q (q (q (q (w 0x45c363896b0d3a 0x287413e87570ebe 0x7ba00bc44107c2 0x3c003802b08fe) (w 0xbe1478024805b 0x28c2ea8539002d 0x1c17281730b2a 0xac01285d1001e)) (q (w 0xce0788882802f 0x3aa01dc5791765 0x2840168b1b17ea 0x9dc59284210276) (w 0x25ac38c869d0482 0x1d5c3b0875f0d86 0x13140b883ef0bda 0x21ec3ce887d101a))) (q (q (w 0x175401585d10a72 0x3c01285950146 0x3c4447800701e2 0xcc003402d800e) (w 0x36c00bc02d002e 0x1c078880d10fa 0x17a413a80c104ea 0x3c440682ff004a)) (q (w 0x1484069402d800e 0x9c4142816506be 0x764058800901d2 0x21f421382770166) (w 0xb940788017111e 0x17440078007005a 0x941c4802b004a 0x52a004c02d0366)))) (q (q (q (w 0x1645f980a115aa 0x21ec4478b250842 0x1b0c1f580f10f3a 0x1d8438c875712d6) (w 0x16742b981310482 0x175407d875f0d3a 0x241d2802b0a72 0x1c2ca80250146)) (q (w 0xec0154017801e 0x1c01285950146 0x17a4060402d801e 0x3c440682ef0067) (w 0x20340b58007004a 0x1a2201dc00701e2 0x9bc00b8129065e 0xa3c059884704e2))) (q (q (w 0xa64078888f02e2 0x6cc28a85d105ca 0xec2ca85e90666 0xac0078007004a) (w 0xe43af40098012 0x8200bc0fb074a 0xeb437c86830d56 0x21402b84810af2)) (q (w 0x2da45b886b106e6 0x4dc14786bb16c2 0x16540518539058a 0x8ec0b980090bfa) (w 0x3c003803b05ca 0x8601580250ba2 0x1dbc19c87231681 0x6cc00088828073))))) (q (q (q (q (w 0xfe01283e10076 0x5740a9825508f5 0xe741ee860d0bd2 0xfc01a87450ace) (w 0x9405180070056 0xec004800f0b2a 0x8401c8a5c8083 0x1d142b38041058a)) (q (w 0x17f42ca80a3006a 0xec01f829902e6 0x3c01280070012 0x1c14c81710056) (w 0xea010c0250076 0x2d1201ac0250532 0x7d4088800d0d52 0x8ec017801700de))) (q (q (w 0xc3c3b186b505ca 0x17445a985391656 0x1d644e081c7053e 0x2a40b985950146) (w 0x1d7c34e802d0012 0xec00780210412 0x1c01285d50056 0xd641fb8030802f)) (q (w 0xa7c1888017006a 0x1d6416282bb1382 0x5cc010820901fa 0x942ea80090076) (w 0x26003802b001e 0x299c003800b1341 0xa5c004818b04e2 0x6c02f800702e2)))) (q (q (q (w 0x2e00d80c1000e 0x57c22384e503fd 0x15bc01384a70c62 0x14a4298853f0b62) (w 0x25ac4e083870916 0x1d5c3ac83110d1a 0x130436085ed06a6 0x17f401585d308fa)) (q (w 0xfa40c280070baa 0x240f6887b1106 0x142c1f983b502e2 0x1c02f800b04ea) (w 0xa5c02280190036 0x1c0b8801b00be 0x39a005c01b0182 0x2034005c00b0012))) (q (q (w 0x600580370002 0x223c21381d704cd 0x2e003800901e2 0x24a007c0090325) (w 0x28b200bc0cd0586 0x17f400780170052 0x2401585d50016 0x7c00381710002)) (q (w 0x600480e7000e 0x1c00080f11019 0x2402983888003 0x1c00f80010366) (w 0x1c078888e8003 0x3e004813e8017 0x400480610039 0x5c04c8006802f)))))) (q (q (q (q (w 0x3e003801f001e 0x268425e89b1018d 0x299c158810b145a 0xac2fe838904ee) (w 0xfbc2ea800f0012 0x5e000800702e2 0x2410882991019 0x5c447800702e2)) (q (w 0x18e444140178066 0x54158841f09b6 0x274073826f0016 0x24003802b0166) (w 0x5c064800f0002 0x407880068003 0x1e2438001804a 0x6344ac81a50ea5))) (q (q (w 0x26c00084ed1452 0x43e387df0b3e 0x2e2b880008013 0x2004c1af0012) (w 0x140c000400f8b3e 0x5e5e88000802b 0x200ccb290001 0x1a8c000401b89d2)) (q (w 0x1e0038022803b 0x2010c7870001 0x51c0004023830e 0x64c08000804b) (w 0x3e00780230711 0x3c4468a030435 0x26004800b04ea 0x2400d801d0bed)))) (q (q (q (w 0x5c40b581ae8013 0x2232007c01f0712 0x302009c013072a 0xe242b185e90736) (w 0xc0d980688037 0x4200ec01b0116 0x4c001801d1406 0xf406040038036)) (q (w 0x7600d80130526 0x2008c2930021 0x442b18017002a 0x6009801b003a) (w 0x494182800d000d 0x10543ea832b08aa 0x1ba41c5861518ee 0x1d143a3868d127a))) (q (q (w 0xb0429e8a9f0e86 0xe940098003047e 0x1f7c01087cf0992 0x2400d80010356) (w 0x1f1c14380048007 0x85c03180250032 0x6c3ef8013001e 0x1f845498002800b)) (q (w 0x1f7c01087cf000a 0x252001c01b0002 0xc00d800f0002 0x16) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h64 h73 h90 h96 h105 h107 h109
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472573 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3977,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1111,Z2267,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z336 7),(R Z4069 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z2497 57),Z3352⟩,⟨⟨Z678,Z4163,Z678,Z678⟩,(R u28 Z1611 28),Z2687,Z3719⟩,⟨(R u90 Z895 90),(R u101 Z1937 101),Z2830,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3996,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),Z2349,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4101,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1470,Z2594,Z3449⟩,⟨(R u71 Z740 71),(R u106 Z1753 106),(R u101 Z2729 101),Z3776⟩,⟨Z943,Z2023,(R Z2884 u64 64),Z3915⟩⟩,⟨⟨⟨Z182,Z4015,Z182,Z182⟩,Z1198,Z2388,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,Z1515,Z2649,Z3579⟩,⟨Z774,Z1842,Z2771,Z3824⟩,⟨(R Z1017 u92 92),(R u106 (R u105 Z2148 105) 106),(R u57 Z2919 57),Z3939⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4050 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1250 57),Z2457,(R Z3313 u96 96)⟩,⟨⟨(R Z596 u92 92),Z4147,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1559,Z2665,Z3645⟩,⟨(R u1 Z823 1),(R u37 Z1880 37),Z2798,Z3863⟩,⟨(R Z1075 u69 69),Z2229,(R u57 Z3012 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z343 7),(R Z4074 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1400 28),Z2560,Z3372⟩,⟨⟨Z700,Z4167,Z700,Z700⟩,(R Z1630 u64 64),Z2691,Z3737⟩,⟨Z903,Z1957,Z2837,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),(R u106 Z2368 106),(R Z3210 u122 122)⟩,⟨⟨Z477,Z4107,Z477,Z477⟩,(R (R Z1495 u89 89) u125 125),Z2618,Z3500⟩,⟨(R u71 Z748 71),Z1765,Z2753,Z3783⟩,⟨Z952,Z2030,Z2894,Z3920⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,Z1202,Z2401,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,(R u90 Z1532 90),Z2653,Z3612⟩,⟨Z779,Z1853,Z2783,Z3829⟩,⟨(R Z1022 u92 92),(R u106 Z2156 106),(R u57 Z2925 57),Z3944⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u90 Z1331 90),(R Z2461 u64 64),Z3317⟩,⟨⟨Z602,Z4151,Z602,Z602⟩,Z1566,Z2675,Z3654⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),Z2803,Z3873⟩,⟨Z1083,Z2233,Z3052,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1139 7),(R Z2299 u41 41),(R Z3180 u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4078 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1404 28),Z2565,Z3384⟩,⟨(R u7 Z716 7),Z1712,Z2695,Z3758⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1973 7) 37),Z2855,Z3901⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,Z1186,(R u106 Z2373 106),(R Z3232 u64 64)⟩,⟨⟨(R u106 Z481 106),Z4111,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1500,(R (R Z2641 u113 113) u123 123),Z3509⟩,⟨Z759,(R (R Z1817 u97 97) u107 107),Z2758,Z3789⟩,⟨Z966,Z2035,Z2908,Z3927⟩⟩,⟨⟨⟨Z190,(R Z4042 u107 107),Z190,Z190⟩,Z1220,(R (R Z2434 u107 107) u109 109),Z3295⟩,⟨⟨Z574,Z4131,Z574,Z574⟩,(R u90 Z1545 90),Z2657,Z3616⟩,⟨Z795,Z1864,Z2790,Z3833⟩,⟨(R Z1046 u5 5),Z2175,(R u57 Z2948 57),Z3949⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4060,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2477,Z3322⟩,⟨⟨(R Z621 u5 5),Z4155,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1578,Z2679,Z3663⟩,⟨Z871,(R u37 Z1907 37),Z2807,Z3877⟩,⟨Z1094,Z2243,(R (R Z3099 u122 122) u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),Z2339,(R Z3184 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4091,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1414 28),(R (R Z2589 u113 113) u122 122),Z3390⟩,⟨(R u7 Z723 7),(R Z1737 u42 42),(R u37 Z2712 37),Z3762⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2863,Z3907⟩⟩,⟨⟨⟨Z163,Z4011,Z163,Z163⟩,Z1194,Z2382,(R Z3236 u64 64)⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4117 u107 107),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,Z1508,(R Z2645 u123 123),Z3525⟩,⟨Z770,Z1829,Z2766,Z3818⟩,⟨Z993,Z2061,(R u57 Z2914 57),Z3933⟩⟩,⟨⟨⟨Z267,Z4046,Z267,Z267⟩,(R Z1230 u96 96),Z2446,Z3302⟩,⟨⟨Z581,(R Z4143 u107 107),Z581,Z581⟩,Z1554,Z2661,Z3620⟩,⟨(R Z808 u96 96),Z1869,Z2794,Z3859⟩,⟨Z1067,Z2195,(R u57 Z3002 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4064,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1367,Z2486,Z3331⟩,⟨⟨Z656,Z4159,Z656,Z656⟩,Z1598,Z2683,Z3691⟩,⟨(R Z885 u26 26),(R u37 Z1913 37),Z2815,Z3881⟩,⟨Z1100,(R u106 Z2263 106),(R (R Z3103 u92 92) u123 123),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1117,Z2268,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4071 u96 96) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z2499 57),Z3353⟩,⟨⟨Z685,Z4164,Z685,Z685⟩,(R u28 Z1612 28),Z2688,Z3721⟩,⟨(R u90 Z899 90),(R u101 Z1938 101),Z2832,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3997,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),(R Z2354 u42 42),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z410 u41 41),Z4103,(R Z410 u41 41),(R Z410 u41 41)⟩,Z1471,Z2610,Z3458⟩,⟨(R u71 Z742 71),(R u106 Z1755 106),(R u101 Z2736 101),Z3778⟩,⟨Z945,Z2025,(R Z2885 u64 64),Z3916⟩⟩,⟨⟨⟨Z183,Z4016,Z183,Z183⟩,Z1199,Z2389,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,Z1516,Z2650,Z3589⟩,⟨Z776,Z1843,Z2772,Z3826⟩,⟨(R Z1018 u92 92),(R u106 (R u105 Z2150 105) 106),(R u57 Z2920 57),Z3940⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4051,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1251 57),(R Z2458 u64 64),(R Z3314 u96 96)⟩,⟨⟨(R Z597 u92 92),Z4148,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1560,Z2666,Z3651⟩,⟨(R u1 Z825 1),(R u37 Z1885 37),Z2799,Z3864⟩,⟨Z1076,Z2230,(R u57 Z3013 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3983,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u7 Z1132 7),(R u37 Z2284 37),(R u57 Z3124 57)⟩,⟨⟨Z360,(R Z4075 u96 96),Z360,Z360⟩,(R u28 Z1401 28),Z2562,Z3373⟩,⟨Z704,(R u37 (R u1 Z1666 1) 37),Z2692,Z3743⟩,⟨(R u90 Z904 90),Z1958,Z2839,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4002 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),Z2370,Z3211⟩,⟨⟨(R u90 Z478 90),Z4108,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R Z1496 u89 89) u125 125),Z2619,Z3501⟩,⟨(R u71 Z749 71),Z1773,Z2754,Z3784⟩,⟨Z958,Z2031,Z2896,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z187,Z4038,Z187,Z187⟩,Z1205,Z2408,Z3291⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R u90 Z1533 90),Z2654,Z3613⟩,⟨Z785,Z1854,Z2784,Z3830⟩,⟨Z1023,(R u106 Z2158 106),(R u57 Z2927 57),(R Z3945 u96 96)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4057 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2462,Z3318⟩,⟨⟨Z605,Z4152,Z605,Z605⟩,Z1568,Z2676,Z3656⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1896 101),Z2804,Z3874⟩,⟨Z1088,Z2240,(R u28 Z3061 28),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1145 7),Z2329,(R Z3181 u64 64)⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1411 28),Z2566,Z3385⟩,⟨(R u7 Z719 7),Z1724,Z2696,Z3759⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1974 7) 37),Z2856,Z3902⟩⟩,⟨⟨⟨Z160,Z4007,Z160,Z160⟩,Z1189,(R u106 Z2374 106),(R Z3233 u64 64)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4112,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,Z1502,(R (R Z2642 u113 113) u123 123),Z3510⟩,⟨Z762,Z1818,Z2760,Z3791⟩,⟨Z970,Z2051,Z2909,Z3928⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,Z1221,Z2435,Z3296⟩,⟨⟨Z576,(R Z4140 u107 107),Z576,Z576⟩,Z1546,Z2658,Z3617⟩,⟨Z797,Z1865,Z2791,Z3837⟩,⟨(R Z1049 u5 5),(R Z2191 u41 41),(R u57 Z2951 57),Z3950⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4061,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2481,Z3325⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4156,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,Z1590,Z2680,Z3665⟩,⟨Z877,(R u37 Z1909 37),Z2808,Z3878⟩,⟨Z1095,(R u106 Z2260 106),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1158 71),Z2343,Z3198⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,Z1447,(R Z2590 u113 113),Z3397⟩,⟨(R u7 Z725 7),(R u106 Z1749 106),(R u37 Z2714 37),Z3763⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z2875,Z3908⟩⟩,⟨⟨⟨Z178,Z4012,Z178,Z178⟩,Z1195,Z2383,Z3246⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,Z1509,(R (R Z2646 u113 113) u123 123),Z3531⟩,⟨Z771,Z1831,Z2767,Z3820⟩,⟨Z997,(R u106 (R u105 Z2144 105) 106),(R u57 Z2915 57),Z3934⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4047,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1232 u96 96),Z2448,Z3304⟩,⟨⟨(R Z593 u92 92),(R Z4144 u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1555,Z2662,Z3632⟩,⟨(R Z809 u96 96),Z1870,Z2795,Z3860⟩,⟨(R Z1070 u69 69),(R Z2196 u41 41),(R u57 Z3003 57),Z3955⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4065 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1384,Z2487,Z3333⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,(R Z1600 u96 96),Z2684,Z3696⟩,⟨Z891,Z1931,Z2817,Z3882⟩,⟨Z1102,(R u106 Z2264 106),(R (R Z3104 u92 92) u122 122),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1123,Z2269,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z338 7),(R Z4072 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1393 u89 89) u123 123),(R u57 Z2503 57),Z3357⟩,⟨⟨Z692,Z4165,Z692,Z692⟩,(R u28 Z1617 28),Z2689,Z3722⟩,⟨(R u90 Z901 90),(R u101 Z1939 101),Z2833,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3998,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),(R u106 Z2366 106),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,Z1472,Z2615,Z3469⟩,⟨(R u71 Z745 71),(R u106 Z1758 106),(R u101 Z2742 101),Z3780⟩,⟨Z947,Z2028,Z2886,Z3918⟩⟩,⟨⟨⟨Z184,Z4034,Z184,Z184⟩,Z1200,Z2392,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4125,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1520,Z2651,Z3596⟩,⟨Z777,Z1847,Z2780,Z3827⟩,⟨(R Z1020 u92 92),(R u106 (R u105 Z2152 105) 106),(R u57 Z2922 57),Z3941⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),(R Z2459 u64 64),(R Z3315 u96 96)⟩,⟨⟨(R Z598 u92 92),Z4149,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1562,Z2667,Z3652⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),Z2801,Z3866⟩,⟨Z1077,Z2231,(R u57 Z3014 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3984 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1135 7),(R u37 Z2290 37),Z3158⟩,⟨⟨(R u71 Z361 71),(R Z4076 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1402 28),Z2563,Z3375⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),Z2693,Z3756⟩,⟨(R u90 Z905 90),(R u37 (R u7 Z1962 7) 37),Z2843,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4003,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,Z2371,Z3226⟩,⟨⟨(R u106 Z479 106),Z4109,(R u106 Z479 106),(R u106 Z479 106)⟩,(R (R Z1498 u89 89) u125 125),Z2627,Z3505⟩,⟨(R u71 Z751 71),Z1788,Z2755,Z3786⟩,⟨Z961,Z2033,Z2900,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z188,Z4039,Z188,Z188⟩,Z1209,Z2418,Z3292⟩,⟨⟨(R u28 Z554 28),Z4129,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u90 Z1543 90),Z2655,Z3614⟩,⟨Z788,Z1859,Z2786,Z3831⟩,⟨Z1025,(R u106 Z2161 106),(R u57 (R Z2929 u41 41) 57),Z3946⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4058,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2463,Z3319⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1569,Z2677,Z3658⟩,⟨Z864,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2805,Z3875⟩,⟨Z1089,Z2241,(R Z3073 u64 64),(R Z3965 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),Z2332,(R Z3182 u64 64)⟩,⟨⟨(R u71 Z367 71),Z4082,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1412 28),Z2567,Z3386⟩,⟨(R u7 Z720 7),Z1728,Z2699,Z3760⟩,⟨(R u90 Z910 90),(R u101 (R u71 Z1988 71) 101),Z2859,Z3905⟩⟩,⟨⟨⟨Z161,(R Z4009 u107 107),Z161,Z161⟩,Z1191,Z2375,(R Z3234 u64 64)⟩,⟨⟨(R u90 Z483 90),Z4113,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1503,(R Z2643 u113 113),Z3515⟩,⟨Z765,Z1819,Z2762,Z3805⟩,⟨Z971,Z2054,Z2910,Z3930⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,Z1227,Z2437,Z3298⟩,⟨⟨Z577,(R Z4141 u107 107),Z577,Z577⟩,(R Z1550 u96 96),Z2659,Z3618⟩,⟨Z799,Z1866,Z2792,Z3854⟩,⟨Z1054,(R Z2193 u41 41),(R u57 Z3000 57),(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4062,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,Z2482,Z3327⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4157,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1592,Z2681,Z3670⟩,⟨Z880,(R u37 Z1910 37),Z2811,Z3879⟩,⟨Z1097,(R u106 Z2261 106),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),Z2344,Z3199⟩,⟨⟨(R u1 Z392 1),Z4097,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1468,(R (R Z2591 u113 113) u122 122),Z3408⟩,⟨(R u71 Z736 71),Z1750,(R u37 Z2716 37),Z3764⟩,⟨Z926,Z2011,(R Z2880 u64 64),(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z179,Z4013,Z179,Z179⟩,Z1196,Z2385,Z3247⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,Z1510,Z2647,Z3534⟩,⟨Z772,Z1839,Z2768,Z3821⟩,⟨Z999,(R u106 (R u105 Z2145 105) 106),(R u57 Z2916 57),Z3936⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4048,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1234 u96 96),Z2450,Z3307⟩,⟨⟨Z594,(R Z4145 u107 107),Z594,Z594⟩,Z1556,Z2663,Z3635⟩,⟨Z811,(R u37 Z1873 37),Z2796,Z3861⟩,⟨(R Z1072 u69 69),Z2223,(R u57 Z3010 57),Z3956⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4067 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1388 u89 89) u92 92),(R u57 Z2490 57),Z3339⟩,⟨⟨Z675,Z4161,Z675,Z675⟩,(R Z1603 u96 96),Z2685,Z3716⟩,⟨(R u90 Z892 90),(R u101 Z1932 101),Z2824,Z3883⟩,⟨Z1104,(R u106 Z2265 106),(R u57 Z3106 57),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3980,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1124,(R Z2274 u107 107),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z341 7),(R Z4073 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1399 28),Z2541,Z3359⟩,⟨⟨Z694,Z4166,Z694,Z694⟩,(R u28 Z1618 28),Z2690,Z3724⟩,⟨Z902,(R u101 Z1941 101),Z2834,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),(R u106 Z2367 106),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4106 u107 107),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,Z1475,Z2616,Z3495⟩,⟨(R u71 Z746 71),(R Z1761 u97 97),(R (R Z2748 u113 113) u125 125),Z3782⟩,⟨Z948,Z2029,Z2887,Z3919⟩⟩,⟨⟨⟨Z185,(R Z4035 u96 96),Z185,Z185⟩,Z1201,Z2394,(R Z3262 u123 123)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4126,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u90 Z1531 90),Z2652,Z3610⟩,⟨Z778,Z1848,Z2781,Z3828⟩,⟨(R Z1021 u92 92),(R u106 Z2154 106),(R u57 Z2923 57),Z3943⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1254 57),(R Z2460 u64 64),(R Z3316 u96 96)⟩,⟨⟨Z600,Z4150,Z600,Z600⟩,Z1563,Z2674,Z3653⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),Z2802,Z3868⟩,⟨Z1081,Z2232,(R u57 Z3015 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3985,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1137 7),(R u37 Z2291 37),(R Z3179 u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4077 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1403 28),Z2564,Z3382⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),Z2694,Z3757⟩,⟨Z906,(R u37 (R u7 Z1971 7) 37),Z2847,Z3900⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,Z1184,(R u106 Z2372 106),Z3231⟩,⟨⟨(R u90 Z480 90),Z4110,(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R Z1499 u89 89) u125 125),Z2630,Z3506⟩,⟨Z758,(R (R Z1813 u97 97) u107 107),Z2757,Z3787⟩,⟨Z964,Z2034,Z2906,Z3926⟩⟩,⟨⟨⟨Z189,Z4040,Z189,Z189⟩,Z1215,(R (R Z2430 u107 107) u109 109),Z3293⟩,⟨⟨Z573,Z4130,Z573,Z573⟩,(R u90 Z1544 90),Z2656,Z3615⟩,⟨Z791,Z1860,Z2788,Z3832⟩,⟨Z1032,(R (R u106 Z2169 106) u122 122),(R u57 Z2947 57),Z3948⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4059,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2465,Z3321⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,Z1574,Z2678,Z3661⟩,⟨Z868,(R u37 Z1906 37),Z2806,Z3876⟩,⟨Z1092,Z2242,Z3095,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z3991 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1148 7),Z2333,Z3183⟩,⟨⟨(R u71 Z368 71),(R Z4087 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1413 28),(R (R Z2588 u113 113) u122 122),Z3388⟩,⟨(R u7 Z722 7),(R Z1734 u42 42),(R u37 Z2710 37),Z3761⟩,⟨Z913,(R u101 (R u71 Z1997 71) 101),Z2862,Z3906⟩⟩,⟨⟨⟨Z162,Z4010,Z162,Z162⟩,Z1193,(R Z2379 u109 109),(R Z3235 u64 64)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4116 u107 107),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,Z1504,(R (R Z2644 u113 113) u123 123),Z3519⟩,⟨Z768,Z1822,Z2764,Z3806⟩,⟨Z973,Z2056,Z2911,Z3932⟩⟩,⟨⟨⟨Z264,Z4045,Z264,Z264⟩,(R Z1229 u96 96),Z2439,Z3301⟩,⟨⟨Z579,(R Z4142 u107 107),Z579,Z579⟩,Z1553,Z2660,Z3619⟩,⟨Z802,Z1868,Z2793,Z3858⟩,⟨Z1060,(R Z2194 u41 41),(R u57 Z3001 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4063,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1346 28),Z2483,Z3328⟩,⟨⟨Z652,Z4158,Z652,Z652⟩,Z1597,Z2682,Z3675⟩,⟨Z883,(R u37 Z1912 37),Z2813,Z3880⟩,⟨Z1098,(R u106 Z2262 106),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z87,Z3995,Z87,Z87⟩,(R u71 Z1165 71),Z2345,Z3200⟩,⟨⟨(R u1 Z395 1),Z4099,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1469,(R (R Z2592 u113 113) u122 122),Z3415⟩,⟨(R u71 Z739 71),(R u106 Z1752 106),Z2722,Z3775⟩,⟨Z938,Z2022,(R Z2881 u64 64),(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z181,Z4014,Z181,Z181⟩,Z1197,Z2386,Z3257⟩,⟨⟨Z500,Z4121,Z500,Z500⟩,Z1514,Z2648,Z3545⟩,⟨Z773,Z1840,Z2770,Z3823⟩,⟨Z1000,(R u106 (R u105 Z2147 105) 106),(R u57 Z2918 57),Z3938⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,(R u57 Z1248 57),(R Z2456 u64 64),(R Z3312 u96 96)⟩,⟨⟨(R Z595 u92 92),(R Z4146 u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1557,Z2664,Z3641⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),Z2797,Z3862⟩,⟨(R Z1073 u69 69),Z2228,(R u57 Z3011 57),Z3957⟩⟩,⟨⟨⟨Z334,(R Z4068 u96 96),Z334,Z334⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2493 57),Z3341⟩,⟨⟨Z676,Z4162,Z676,Z676⟩,(R u28 Z1607 28),Z2686,Z3718⟩,⟨Z894,(R u101 Z1936 101),Z2829,Z3884⟩,⟨Z1109,Z2266,(R u57 Z3110 57),Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
