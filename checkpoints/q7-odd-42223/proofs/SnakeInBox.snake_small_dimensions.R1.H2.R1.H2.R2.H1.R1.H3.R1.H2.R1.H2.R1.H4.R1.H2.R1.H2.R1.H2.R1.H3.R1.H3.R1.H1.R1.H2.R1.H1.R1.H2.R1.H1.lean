import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2462495 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 24741763391493) (lf 139653412798566) (lf 24741763391493) (lf 24741763391493)) (lf 9298023808193998979228) (lf 66527500755017)) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 97318121824393) (lf 1026932878649892996) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 136349911810076) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526761) (lf 123709085556881) (lf 17114579134)) (node (node (lf 86441664369572614550798358) (lf 12482895930) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524816023605) (lf 139103053652125) (lf 3178785))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 106115691405471) (lf 136904835915977)) (node (node (lf 1433759) (lf 1105987) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 114912455614661) (lf 1007715)) (node (node (lf 84122774184073) (lf 136350717116456) (lf 84122774184073) (lf 84122774184073)) (lf 3691405331) (lf 12618104422856315822150) (lf 8120967233)) (node (node (lf 53328528793625) (lf 126456722931776) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 123710025212113) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3424615) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 9371810785588483047582) (lf 16040943787)) (node (node (lf 14027071633) (lf 85772107743256) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 15705161932) (lf 8523800631)) (node (node (lf 50029859659795) (lf 138550008840236) (lf 50029859659795) (lf 50029859659795)) (lf 103366241058964) (lf 12691900407449987383320) (lf 3547567)) (node (node (lf 123708011454623) (lf 126457259802696) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 107598678076773038304280644) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 811075) (lf 130307900350637)) (node (node (lf 99516339658901) (lf 138548666662936) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 15906480269) (lf 8255135803)) (node (node (lf 103914654638221) (lf 102266795671606) (lf 103914654638221) (lf 103914654638221)) (lf 12752183446) (lf 1810525) (lf 3358995)) (node (node (lf 1335331) (lf 15301640278) (lf 1335331) (lf 1335331)) (lf 103916399599773) (lf 131407277777095) (lf 3522881)))) (node (node (node (node (lf 10872733828) (lf 3342667) (lf 10872733828) (lf 10872733828)) (lf 55528088969221) (lf 35738356244511) (lf 7047258185)) (node (node (lf 918820095555379332) (lf 10201653272) (lf 918820095555379332) (lf 918820095555379332)) (lf 792726454291169416) (lf 98531217821735768159698950) (lf 909421)) (node (node (lf 100066162565254) (lf 98967321215016) (lf 100066162565254) (lf 100066162565254)) (lf 97318390276241) (lf 1810649) (lf 1040505)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (lf 35737953443865) (lf 52232909938719) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 140200686117047) (lf 136904835899561)) (node (node (lf 1140957193) (lf 1695879) (lf 1140957193) (lf 1140957193)) (lf 837765199746654370) (lf 114912455598217) (lf 8389599349)) (node (node (lf 119307280507017) (lf 100067101294636) (lf 119307280507017) (lf 119307280507017)) (lf 31339638464533) (lf 12618104422856248573974) (lf 3195139)) (node (node (lf 53328528777233) (lf 13422362691) (lf 53328528777233) (lf 53328528777233)) (lf 35738222026805) (lf 123709890961569) (lf 3457325))) (node (node (node (lf 40133852274697) (lf 3441003) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 96716463925156082222497824) (lf 7315742765)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488437388) (lf 6241755205) (lf 2039929)) (node (node (lf 12483526811) (lf 105565196386356) (lf 12483526811) (lf 12483526811)) (lf 34638307680279) (lf 16711885001) (lf 3227913)) (node (node (lf 106113677893777) (lf 704591) (lf 106113677893777) (lf 106113677893777)) (lf 33538661785629) (lf 107598678076773038304034852) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 55530236715013) (lf 130307497500845)) (node (node (lf 12147957909) (lf 98966515908636) (lf 12147957909) (lf 12147957909)) (lf 16040583343) (lf 778319) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 12214460470) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558581) (lf 68725987057693) (lf 3178773)) (node (node (lf 11208532131) (lf 17046683734) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 130857454854310) (lf 3227973)))) (node (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 34638576148511) (lf 57731139051561)) (node (node (lf 647199) (lf 11275395112) (lf 647199) (lf 647199)) (lf 1044931881915941000) (lf 1646665) (lf 892977)) (node (node (lf 31337759285257) (lf 11274838056) (lf 31337759285257) (lf 31337759285257)) (lf 864788446912544912) (lf 1810581) (lf 1024121)) (node (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 123160269275294) (lf 3375401))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 105015911309471) (lf 1117020816129425576)) (node (node (lf 82209907429036952849055752) (lf 15301927012) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 8560262138234951729288) (lf 8389566517)) (node (node (lf 972865490711134356) (lf 109962706092076) (lf 972865490711134356) (lf 972865490711134356)) (lf 93091568007182266614972436) (lf 53332287348761) (lf 3293443)) (node (node (lf 53330676293657) (lf 15435874371) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 1013431976446263456) (lf 3457327))) (node (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218610196643) (lf 869299194305052832) (lf 7315693645)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 100344827939109294114897932) (lf 2040040)) (node (node (lf 51129237069837) (lf 13893009460) (lf 51129237069837) (lf 51129237069837)) (lf 93696104730989123407855654) (lf 123709622395033) (lf 3244301)) (node (node (lf 123705863905425) (lf 15302516836) (lf 123705863905425) (lf 123705863905425)) (lf 95509714830349899919622172) (lf 127558718357668) (lf 3506491))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (lf 89464347826477860678582308) (lf 13758963909) (lf 1135037413930401964)) (node (node (lf 810733705035423876) (lf 10469531676) (lf 810733705035423876) (lf 810733705035423876)) (lf 3288719401) (lf 1827023) (lf 139104060407996)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 16980386013) (lf 3473689)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 1908841) (lf 3342663)))) (node (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (lf 99517413499043) (lf 69823216672799) (lf 66527500509225)) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 99135754527527676485877828) (lf 958563)) (node (node (lf 84628054252196339615170568) (lf 11274993704) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3557187619) (lf 14832672917) (lf 1024065)) (node (node (lf 1318945) (lf 13893107776) (lf 1318945) (lf 1318945)) (lf 94905178124558541550600218) (lf 6510338129) (lf 3506473))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (lf 8412526040113757855876) (lf 140200551833775) (lf 1925227)) (node (node (lf 10805715081) (lf 16912449543) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307602444) (lf 745551) (lf 8121147479)) (node (node (lf 32437673631771) (lf 123156845821996) (lf 32437673631771) (lf 32437673631771)) (lf 103366241058964) (lf 66526963769417) (lf 3449251)) (node (node (lf 106113677910173) (lf 13422420040) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 6778806307) (lf 3473717))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 106115624206496) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 123155503644696) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 14832738501) (lf 16712007896)) (node (node (lf 51129505521677) (lf 126455917625396) (lf 51129505521677) (lf 51129505521677)) (lf 93696104730988573316399126) (lf 6376104027) (lf 3260687)) (node (node (lf 8264866511433774596240) (lf 16913129596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 108203214782563847118798918) (lf 3350935))) (node (node (node (lf 9887797112474236461060) (lf 3391869) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826477860678565896) (lf 125907571875973) (lf 8523735143)) (node (node (lf 30238650343447) (lf 10469687324) (lf 30238650343447) (lf 30238650343447)) (lf 4362477613) (lf 6510223433) (lf 115457101795695841518534718)) (node (node (lf 4228112411) (lf 139650191573046) (lf 4228112411) (lf 4228112411)) (lf 66524279136297) (lf 139103322218653) (lf 3440925)) (node (node (lf 29140078338083) (lf 138553766936676) (lf 29140078338083) (lf 29140078338083)) (lf 139100905906333) (lf 57731273498665) (lf 3457353))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 138555109113976) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 66527500754985)) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289447) (lf 56630687899719) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 123709085524113) (lf 140203706269886)) (node (node (lf 10805829787) (lf 13893058618) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 1826911) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 140200686117051) (lf 136904835915945)) (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 110514274869385) (lf 1007667)) (node (node (lf 119307280507029) (lf 138549740404776) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 12618104422856315822102) (lf 794689)) (node (node (lf 18143888220177) (lf 136352327729216) (lf 18143888220177) (lf 18143888220177)) (lf 103366643761306) (lf 123710025212065) (lf 3326251))) (node (node (node (lf 40133852209157) (lf 3457383) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 1581121) (lf 130857723322538)) (node (node (lf 14027202705) (lf 92369177608216) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 1679437) (lf 7986798679)) (node (node (lf 50031738740763) (lf 139649520484396) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 15101272265) (lf 3383707)) (node (node (lf 88521223381137) (lf 136352864600136) (lf 88521223381137) (lf 88521223381137)) (lf 35738221912093) (lf 107598678076773038304280612) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 3506547) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 1613893) (lf 139104127639725)) (node (node (lf 10537345173) (lf 139648178307096) (lf 10537345173) (lf 10537345173)) (lf 16040452267) (lf 8707854109071898083468) (lf 2072701)) (node (node (lf 121508719763613) (lf 105565330604086) (lf 121508719763613) (lf 121508719763613)) (lf 12282282134) (lf 53332555816989) (lf 3391763)) (node (node (lf 2617548835) (lf 15435874390) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 131407277777063) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3440973) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 35738356211759) (lf 7047258153)) (node (node (lf 918828891648401540) (lf 10469212167) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957412) (lf 113263121064070) (lf 7449976881)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 1777861) (lf 8523817057)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 66524816023593) (lf 105785658228184424664121374) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 140200686117039) (lf 128108474212521)) (node (node (lf 2214731785) (lf 1106006) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 128106595131529) (lf 8121131109)) (node (node (lf 88520954912905) (lf 102266124582956) (lf 88520954912905) (lf 88520954912905)) (lf 93089501971846011145191444) (lf 1777753) (lf 3227907)) (node (node (lf 53330676293661) (lf 647235) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026797) (lf 1013431976714764496) (lf 3506477))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (lf 88858040197222780681601030) (lf 106115691421873) (lf 59930565189677)) (node (node (lf 10109040946669330530323) (lf 102264782405656) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3288719399) (lf 7315497029) (lf 8121131097)) (node (node (lf 12483543195) (lf 12080144436) (lf 12483543195) (lf 12483543195)) (lf 30239992635415) (lf 14564270233) (lf 3293449)) (node (node (lf 123705863938193) (lf 15033172047) (lf 123705863938193) (lf 123705863938193)) (lf 68723570810925) (lf 130307766132901) (lf 3359035))) (node (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1384489) (lf 55530505150469) (lf 139104127393965)) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (lf 1450033) (lf 909391) (lf 16980476124)) (node (node (lf 8117414157133615939724) (lf 13893025846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 31339772813353) (lf 68725718491165) (lf 3375385)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 1071984270166769830) (lf 3342661)))) (node (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (lf 95119098552483) (lf 69823216705591) (lf 8121032777)) (node (node (lf 647215) (lf 11543830572) (lf 647215) (lf 647215)) (lf 1400875) (lf 44535120453701) (lf 13577299093589848621104)) (node (node (lf 84626873552489231146975240) (lf 109962437656616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 864788446912512144) (lf 1613973) (lf 8389599329)) (node (node (lf 14966579351) (lf 12885450816) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 139652943691934) (lf 3408169))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (lf 6641602578041397330052) (lf 140200551866551) (lf 1049465172316979368)) (node (node (lf 9731940489) (lf 15436144742) (lf 9731940489) (lf 9731940489)) (lf 26941055131685) (lf 8560262142083443769480) (lf 7852564533)) (node (node (lf 972861642219094152) (lf 11543371820) (lf 972861642219094152) (lf 972861642219094152)) (lf 93091568025196665124454420) (lf 66526426882121) (lf 3326211)) (node (node (lf 87046201075363972919820304) (lf 16643981379) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064504349) (lf 1013430876934635680) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707747) (lf 106115624304816) (lf 7315693613)) (node (node (lf 29139004465171) (lf 10201194520) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 14027432133) (lf 2040024)) (node (node (lf 18143888187405) (lf 12080300084) (lf 18143888187405) (lf 18143888187405)) (lf 93696104730989123407855638) (lf 136904298930329) (lf 3162383)) (node (node (lf 123708011454617) (lf 16643981391) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187765) (lf 129757741613220) (lf 3522875))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (lf 89464347790445215167578120) (lf 125907840344261) (lf 1135037413527748780)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 1958095) (lf 139104060407996)) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (lf 35737953558553) (lf 15101304989) (lf 3490073)) (node (node (lf 24741763391523) (lf 139653010145376) (lf 24741763391523) (lf 24741763391523)) (lf 103915996946589) (lf 7047274597) (lf 3375433)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539287) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692565667) (lf 96114251527134608856825886) (lf 136904835916005)) (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 99135754527523827993837576) (lf 958515)) (node (node (lf 84628054252200188107210760) (lf 123156577386536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3557187603) (lf 120960776175764) (lf 8389402689)) (node (node (lf 18144022470681) (lf 12885606464) (lf 18144022470681) (lf 18144022470681)) (lf 94905178115550791936065562) (lf 6510288977) (lf 3522857))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 140200551833759) (lf 109412288176133265261609002)) (node (node (lf 11879456905) (lf 16912539772) (lf 11879456905) (lf 11879456905)) (lf 103915460010125) (lf 876623) (lf 8121147447)) (node (node (lf 32437539397651) (lf 125355869110316) (lf 32437539397651) (lf 32437539397651)) (lf 12617949348) (lf 53332287234073) (lf 3482023)) (node (node (lf 123705863954589) (lf 13422477384) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 7181492323) (lf 3506485))) (node (node (node (lf 110511187370117) (lf 3506545) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 106115489988768) (lf 59930162339885)) (node (node (lf 29139004465157) (lf 125354526933016) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 15906480325) (lf 8389615675)) (node (node (lf 51129237020685) (lf 136351522422836) (lf 51129237020685) (lf 51129237020685)) (lf 105015642742935) (lf 8255168603) (lf 3293455)) (node (node (lf 8265006124671624773784) (lf 17046683727) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 103916399665325) (lf 108203214782563847118798886) (lf 3375425))) (node (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824421) (lf 15369609413) (lf 7449927727)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (lf 3288702993) (lf 53331750363153) (lf 140203773386943)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 66524279136281) (lf 16980353229) (lf 3490077)) (node (node (lf 55528357404707) (lf 139653278580836) (lf 55528357404707) (lf 55528357404707)) (lf 7084401006900703232156) (lf 8121032807) (lf 3490121))))) (node (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 139654620758136) (lf 29139809902597) (lf 29139809902597)) (lf 35738356244535) (lf 57731273269289)) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289445) (lf 98530627489893313900199942) (lf 1076488969238724782)) (node (node (lf 100615985504407) (lf 139648446742556) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 1008921229322191048) (lf 8523849849)) (node (node (lf 10805829783) (lf 12482953274) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 53332690034775) (lf 3359011))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 106115691372719) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 647175) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 128107132035271) (lf 811059)) (node (node (lf 88520954929289) (lf 139649252048936) (lf 88520954929289) (lf 88520954929289)) (lf 3959840787) (lf 12618104419557713690646) (lf 3162371)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 104466155389082) (lf 123710025179297) (lf 3391789))) (node (node (node (lf 40134925950981) (lf 3506535) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 35738356260913) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 94568200896536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 5436448837) (lf 7986798647)) (node (node (lf 102815008792731) (lf 100067638165556) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930791) (lf 16711950553) (lf 3178761)) (node (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 107598382910851810972958756) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 55530505183301) (lf 139104127590605)) (node (node (lf 99516071190661) (lf 92369446043676) (lf 99516071190661) (lf 99516071190661)) (lf 12819226791) (lf 663631) (lf 8389615677)) (node (node (lf 6936696433977169445004) (lf 12214362166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 104465886920854) (lf 68725718605853) (lf 3490067)) (node (node (lf 2885984291) (lf 16643981398) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 128108608413863) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 35738356211743) (lf 66527500738633)) (node (node (lf 918828892453707908) (lf 10470088732) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044928033423917192) (lf 1035941177416278150) (lf 909393)) (node (node (lf 13745439023113) (lf 102265856147496) (lf 13745439023113) (lf 13745439023113)) (lf 106114751733905) (lf 1777813) (lf 1040481)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (lf 66524816023577) (lf 105785658223678075989245982) (lf 3227943))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 140200686117023) (lf 136904835670185)) (node (node (lf 3288473609) (lf 15033171975) (lf 3288473609) (lf 3288473609)) (lf 1053944579064430763) (lf 8560262142083443769540) (lf 8121131061)) (node (node (lf 720660063086346376) (lf 105564659515436) (lf 720660063086346376) (lf 720660063086346376)) (lf 93091568025198314593337380) (lf 53332287348809) (lf 3252619)) (node (node (lf 35736342700049) (lf 704579) (lf 35736342700049) (lf 35736342700049)) (lf 35738222026781) (lf 1013431976714764448) (lf 3522861))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 88859811084653856798556166) (lf 106115691421857) (lf 68726792478765)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 5167947789) (lf 113643491687329514818043960)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 34638307581975) (lf 16711884953) (lf 3178765)) (node (node (lf 123708011454621) (lf 15034081376) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 129757943210180) (lf 3391803))) (node (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 57727649128487) (lf 11953832472922519257092) (lf 1135037413930598572)) (node (node (lf 12147990677) (lf 102265050841116) (lf 12147990677) (lf 12147990677)) (lf 26941189365801) (lf 1712335) (lf 16980476092)) (node (node (lf 8117414155484147122316) (lf 12214517814) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 31339772813337) (lf 12839366271999406604316) (lf 3408153)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (lf 106115557073053) (lf 127558852591782) (lf 3211591)))) (node (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (lf 99517145063587) (lf 69823216705567) (lf 8121032745)) (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 40136939708425) (lf 974965)) (node (node (lf 84628054144109948558278664) (lf 11274936360) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691421747) (lf 14832836805) (lf 8389599297)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 1843297) (lf 3424553))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (lf 8412526040113757855906) (lf 140200551866543) (lf 1117020816129196200)) (node (node (lf 10805715085) (lf 16643981319) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 8560262142083443753096) (lf 8523817079)) (node (node (lf 972865490711134344) (lf 13892943916) (lf 972865490711134344) (lf 972865490711134344)) (lf 93091568025198314593222676) (lf 48934106505241) (lf 3350935)) (node (node (lf 87046201075363972919787536) (lf 16912449603) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 68723570860085) (lf 6913040483) (lf 3391797))) (node (node (node (lf 84122371432581) (lf 3441009) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 106115624304800) (lf 8389500973)) (node (node (lf 15944596496389) (lf 13892780056) (lf 15944596496389) (lf 15944596496389)) (lf 91277957943850287122169894) (lf 14832771277) (lf 16712007896)) (node (node (lf 33537319477269) (lf 123157382692916) (lf 33537319477269) (lf 33537319477269)) (lf 93696104703966975552176150) (lf 136903761928345) (lf 3211535)) (node (node (lf 123708011454609) (lf 16644694136) (lf 123708011454609) (lf 123708011454609)) (lf 106115557187757) (lf 1062977070777794724) (lf 3244349))) (node (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826474012186542088) (lf 15369576645) (lf 1957999)) (node (node (lf 30238247673875) (lf 10469629980) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 1712209) (lf 2089087)) (node (node (lf 6375612447) (lf 136351656640566) (lf 6375612447) (lf 6375612447)) (lf 66524816023607) (lf 139103322218701) (lf 3522841)) (node (node (lf 29139809902627) (lf 126459138850916) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 66527500755045) (lf 3408201)))) (node (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 106115691405495) (lf 128108608659657)) (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 99135754527527676485877768) (lf 974947)) (node (node (lf 84628054252200188107194376) (lf 125355600674856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959873587) (lf 48934106488855) (lf 991329)) (node (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (lf 104466222637226) (lf 106389051217826615441096736) (lf 3195179))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 7084410014100092207262) (lf 16040960235)) (node (node (lf 14026940553) (lf 17046683655) (lf 14026940553) (lf 14026940553)) (lf 130304812884133) (lf 12175328519692063703106) (lf 8523800679)) (node (node (lf 50029725442067) (lf 126455380754476) (lf 50029725442067) (lf 50029725442067)) (lf 12617949332) (lf 66526963769369) (lf 3514795)) (node (node (lf 106113677910169) (lf 123158724870216) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 6913024035) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3539313) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 565315) (lf 68726792233005)) (node (node (lf 10182728842672787832836) (lf 126454038577176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040468655) (lf 13758931085) (lf 8523833403)) (node (node (lf 85837127663781805736280084) (lf 138550545711156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465886920854) (lf 6376087579) (lf 3326223)) (node (node (lf 8265006124671624741008) (lf 17047347326) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399665309) (lf 108203214755541699262988326) (lf 3408193))) (node (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (lf 92919941079177) (lf 13758931077) (lf 110621361574202983892762670)) (node (node (lf 47832447000599) (lf 125354795368476) (lf 47832447000599) (lf 47832447000599)) (lf 4362477609) (lf 101553310987325458780586000) (lf 17114710238)) (node (node (lf 6375596055) (lf 12482797626) (lf 6375596055) (lf 6375596055)) (lf 35737953542185) (lf 14832738461) (lf 3522845)) (node (node (lf 55528894275619) (lf 136354877866086) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 7047274569) (lf 3539273))))) (node (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 8121032805)) (node (node (lf 774704907479523460) (lf 10200743943) (lf 774704907479523460) (lf 774704907479523460)) (lf 128104984289417) (lf 98531217785703672605851654) (lf 1144045712696787118)) (node (node (lf 86871620378758) (lf 94569274638376) (lf 86871620378758) (lf 86871620378758)) (lf 106114751766697) (lf 941365585509941392) (lf 1040509)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 53332690001951) (lf 3391779))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 106115691372703) (lf 136904835899593)) (node (node (lf 1187857) (lf 1105999) (lf 1187857) (lf 1187857)) (lf 129204361715875) (lf 128107132035269) (lf 13651140118578578866226)) (node (node (lf 119307817394327) (lf 98967589650476) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 103367511432038939215052822) (lf 3187075)) (node (node (lf 53328528777241) (lf 139650862661696) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 123710025113761) (lf 3440941))) (node (node (node (lf 22541666230281) (lf 3539303) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 35738356260897) (lf 7315742821)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 6241787981) (lf 7986667575)) (node (node (lf 10604478619) (lf 102266661453876) (lf 10604478619) (lf 10604478619)) (lf 31339772698647) (lf 15101272217) (lf 3211529)) (node (node (lf 123705863938201) (lf 139651399532616) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 107598678058756990325784612) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707362447494) (lf 42336097181701) (lf 139104127590573)) (node (node (lf 10268876933) (lf 94568469331996) (lf 10268876933) (lf 10268876933)) (lf 16040452263) (lf 647239) (lf 114852565098911132447113276)) (node (node (lf 8117288054694580748428) (lf 109963377180726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104465886920854) (lf 53332555702301) (lf 3522835)) (node (node (lf 87650737709102135901454371) (lf 16912449622) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 130857454854342) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 34638576148527) (lf 66527500738601)) (node (node (lf 647185) (lf 11274616839) (lf 647185) (lf 647185)) (lf 1044931881915957384) (lf 126457663250566) (lf 909361)) (node (node (lf 31337759301641) (lf 105564391079976) (lf 31337759301641) (lf 31337759301641)) (lf 797232803100295312) (lf 1810629) (lf 1040449)) (node (node (lf 14966579355) (lf 138550948364346) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 140202833862815) (lf 3309863))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (lf 125905692565637) (lf 105015911309487) (lf 1117020816129425608)) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (lf 1053944579064422562) (lf 7969930299079227113608) (lf 8389566565)) (node (node (lf 7969714099905612644488) (lf 11543273516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93091568025198314593337364) (lf 66526963769431) (lf 3285391)) (node (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311931) (lf 1013431976714698912) (lf 3359023))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811120685952352403462) (lf 106115557105825) (lf 8389501029)) (node (node (lf 15944596496403) (lf 10201096216) (lf 15944596496403) (lf 15944596496403)) (lf 3154468903) (lf 6241755149) (lf 16712007896)) (node (node (lf 15944730714125) (lf 12080242740) (lf 15944730714125) (lf 15944730714125)) (lf 93694038668630720082395158) (lf 136904298930377) (lf 3195149)) (node (node (lf 106113677861009) (lf 15301640271) (lf 106113677861009) (lf 106113677861009)) (lf 68723570745373) (lf 129757943210148) (lf 3440955))) (node (node (node (lf 7379454317793767399558) (lf 3506553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 89462576903014139050622984) (lf 11953940561512599404548) (lf 1067481769849749676)) (node (node (lf 12147925125) (lf 105563585773596) (lf 12147925125) (lf 12147925125)) (lf 3288719405) (lf 1695943) (lf 16980345020)) (node (node (lf 8117414157133615890572) (lf 123157516910646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 66524279136309) (lf 15101305037) (lf 3424537)) (node (node (lf 93469629776035) (lf 136354475212896) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 130857387475110) (lf 3227975)))) (node (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (lf 125905424130211) (lf 69823216672815) (lf 7047028777)) (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (lf 32438613270563) (lf 44535120437257) (lf 1007733)) (node (node (lf 84628054252200188107210772) (lf 13892911144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959857203) (lf 14832836757) (lf 1024097)) (node (node (lf 8191210140627843104918) (lf 12885549120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665754) (lf 6510338141) (lf 3457321))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (lf 8412490009117514285188) (lf 140200551866527) (lf 1117020815994978472)) (node (node (lf 14026940557) (lf 16644104312) (lf 14026940557) (lf 14026940557)) (lf 90673421238057828838834188) (lf 647245) (lf 8121147495)) (node (node (lf 972865490711117960) (lf 11543429164) (lf 972865490711117960) (lf 972865490711117960)) (lf 103915996881045) (lf 66526426882073) (lf 3416479)) (node (node (lf 88521357631641) (lf 17046683715) (lf 88521357631641) (lf 88521357631641)) (lf 33539064438813) (lf 7181475939) (lf 3424565))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 869299194305052832) (lf 7315497005)) (node (node (lf 29139004497941) (lf 10201251864) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 15906513101) (lf 16712007896)) (node (node (lf 51129505521685) (lf 125356405981236) (lf 51129505521685) (lf 51129505521685)) (lf 93696104730989123407757334) (lf 1117015867454455960) (lf 3244303)) (node (node (lf 7084274890716363292816) (lf 16912449615) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 1892455) (lf 3277119))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826477860678582280) (lf 13490495621) (lf 7449960551)) (node (node (lf 47830433718291) (lf 13892812828) (lf 47830433718291) (lf 47830433718291)) (lf 3288703017) (lf 53331750395977) (lf 8523735103)) (node (node (lf 2080595991) (lf 138550679928886) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 123709890863261) (lf 3375389)) (node (node (lf 55528088969251) (lf 136354743648356) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 57731273498697) (lf 3424585)))) (node (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 106115691405487) (lf 128108608659625)) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 99135754527527676485861384) (lf 974899)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 3691405347) (lf 65427317907479) (lf 991297)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637210) (lf 123710025212121) (lf 3244331))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 9371810785588751483038) (lf 15906726059)) (node (node (lf 11879587985) (lf 17046757502) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 1925325) (lf 8523800663)) (node (node (lf 50031738724379) (lf 136350985551916) (lf 50031738724379) (lf 50031738724379)) (lf 12148048020) (lf 66526426767385) (lf 3522821)) (node (node (lf 123705863954585) (lf 125357748158536) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 1876069) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 581699) (lf 139104127639781)) (node (node (lf 86321931657349) (lf 136349643374616) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 15906611405) (lf 8255266875)) (node (node (lf 85837127663781805736230924) (lf 139650057355316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12752183462) (lf 12765696389844770185242) (lf 3490065)) (node (node (lf 8265006124671490523280) (lf 15033172054) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021045) (lf 108203214782563847118569510) (lf 3440961))) (node (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 15369543813) (lf 140203773485287)) (node (node (lf 30238650327059) (lf 126454307012636) (lf 30238650327059) (lf 30238650327059)) (lf 3288670225) (lf 123709085556937) (lf 17114710206)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (lf 35737953542169) (lf 16980353181) (lf 3440927)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 7047274537) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28261b48373118d 0x226444f8375116d 0x181c2fd89f49417 0x14bc29e88d6941b) (w 0x277c29989bc941f 0x14bc29c89ba9423 0x19ec2ed4a119422 0x14c42924a138492)) (q (w 0x2250ac6c701fa 0x29250bc215044a 0x1ed250cc1cb0376 0x28764348a1b90f6) (w 0x21a250fc7bf06a5 0x1cd43994a2190f6 0x1ce43db47338002 0x28961f586ec9447))) (q (q (w 0x200a513c5710dd5 0x425e872b10ca 0x26404d843c9453 0x28b62ba84c09457) (w 0x28be214843307f5 0x1f82518c57b0981 0xc5419747e18e82 0x28d642c88369467)) (q (w 0x28e62e18a378f72 0x1cae000872d0e55 0x25439488750ea9 0x4ec09c872d8002) (w 0x28ee0af815d00ea 0x1f6c51ec8850f7d 0x9142248351147f 0x2906362837105e6)))) (q (q (q (w 0x20c4521c8851079 0x291e51e8866948b 0x21e2524c54d0da5 0xc5c197487990f6) (w 0xcbc511887c9497 0xcb2526c3170dce 0x21843534a4f840e 0x218641f87378e6e)) (q (w 0x1ef4366874110e1 0x7040ea80a494a3 0x29560e480a494a7 0xf2c52bc20d0659) (w 0x296e0ff832c94b3 0x1cd604a87350eb9 0xd523aec07f0591 0x297636285db0d4a))) (q (q (w 0x14c3a988730e89 0xfc08d4053812a 0x217c3534a5f8332 0x744052485f8e86) (w 0x298e074833e94c3 0x1c02532c2170011 0x21ec3b64a678852 0x14dc4dd47b58f6a)) (q (w 0x1ef63a087bc94d3 0x8c40044a6b865e 0x9142ed4a6d843a 0x29c634c869514df) (w 0x1bac539c6650981 0x21ac40a4a2d945a 0x1f0e43587c2902b 0x199c53ac57f0de5))))) (q (q (q (q (w 0x29ce32f8a7294ef 0x1d0e3a188110a45 0x130253cca4310cd 0x187c2f44a7b8cbe) (w 0x29fe28785d294fb 0x174a441c8851105 0x1d043e44a8188fe 0x2a0e1f5833c8f93)) (q (w 0x21ac4204a8581d2 0x2a1e28985d29083 0x20aa544c54d0da9 0x186c368482b905a) (w 0x2a362bf86ee9517 0x1bb437786631461 0x2a4628585d0951f 0xd7c1b18191020d))) (q (q (w 0x2a560c987009527 0x12f43aa88751001 0x22143b54a97812a 0x2a6608b87bf8f7e) (w 0x214254dc50d0da5 0x145c3774a9d910a 0x2a860c78146953f 0x2a8e1aa8a3d0f21)) (q (w 0x1b3a520c4051481 0x152c0994aa58c36 0x74c2d94aa781d2 0x15440e981349553) (w 0x2ab6074851a9557 0x1732557c3eb0ddd 0x22558c4750c56 0x21ac41a4ab39136)))) (q (q (q (w 0xae42e287a7106b 0x2ad62da86530be6 0x173255bc89f0011 0x18b436c4ab988ea) (w 0x155436c4abb8a92 0x2af61f3833a8db3 0x18ac55fc4750ba1 0x1e7643a879c9583)) (q (w 0x1bb2561c8930011 0x21a43664ac58cce 0x2b2644b8008958f 0x2b2e183821f0511) (w 0x1e9a566c71f11bd 0x22dc0044acf90d6 0x2b4e31686d895a3 0x1e92567cacf0f6d))) (q (q (w 0x289c4ce47a590f6 0x130256ac71d134a 0xfbc3764ad78c7a 0x263a56dc66715b3) (w 0xe7a56ec3cf076e 0x85419d4adf8846 0x2b8e43d883295c3 0xc140524ae590a6)) (q (w 0x20ce510883295cf 0x1ea2429c7a510a5 0x1d043be47a990b2 0x288639d87b88efb) (w 0x2ba61828257051d 0xd8a575c42506b9 0x61c0524aed84a6 0xd72578c2db15df)))))) (q (q (q (q (q (w 0x95c5754af384a6 0x108621080a495eb 0xb0416184e10111 0x2bde10f8abc8113) (w 0x1bfa57cca370b8d 0x154c09a4afb8852 0x17d42e34afd83a6 0xdbc1984aff8b6a)) (q (w 0x1b52580c6ad062a 0x216443f4b038a92 0x2c160f4800890ff 0xcfa583c42906c1) (w 0x1cec4364b09942e 0x2c3612d828c9617 0x136626d84d90dd5 0x75a587c43b06c1))) (q (q (w 0x2c462d585b30312 0xd02589c6b91231 0xfbc3774b158432 0x1b4a58cc571162f) (w 0x85c1464b1b8aaa 0x2c7e17080a4963b 0x2502590c72313dd 0xe7a591c3bd0782)) (q (w 0xf044704b2587ca 0x2ca612b80a4964f 0x20f2595c41d06c1 0x7a4148483d953a) (w 0x10b40524a9d851e 0x2cbe22a8b2d8856 0x2cc61de83a91255 0x2a3e4818a8f11cd)))) (q (q (q (w 0x2cce2bf83f10ddd 0x7ba59ac4ff0b65 0xfdc3774b378526 0x146a59dc5791673) (w 0x38c0974b3d88ea 0x10cc1b04b3f8a96 0x2d0e1f286ee9683 0x61c58f4b458afe)) (q (w 0x2c7e0c1839f0746 0xa2220fc41f0841 0x8ec0f744218426 0x10d421b80a4968f) (w 0x198c33584c09693 0x2d362bf86f31697 0x1baa39ec73d0ef5 0x10bc1ce477b8c8a))) (q (q (w 0x200640084bc969f 0xe7a5a7c29f169d 0x2d3c05281450862 0x2d460e9845a8863) (w 0x2d4e17382dd051d 0x2d560e281c71339 0x2d5e4ad820713ed 0xe525acca370659)) (q (w 0x2640ef4b5b8dba 0xb8c1ce41db83b6 0x77e31e868705d2 0x2d7624786250915) (w 0x40412482470e59 0x170a5afc35306a2 0x2d8e3558b618b6a 0x2d9618b83a90659))))) (q (q (q (q (w 0x12f25b3c6b911f1 0x292393c7270ffe 0x1bfa3ffc0bf05ba 0x29431e8b698856) (w 0x1bac27f85030982 0x240c0e985710b66 0x223438f871111de 0x14dc460852b11ee)) (q (w 0x23ec2c7853311e6 0x2dae36688f90a5e 0x16b40e9871f11dd 0x2dbe388890296db) (w 0x23045b58b6d0ae2 0x23e4297853711f6 0x24125b5c6cd0a56 0x2d9e5b38b6b0e12))) (q (q (w 0x23ba5b5c7131205 0x85c2e74b6d8e42 0x2dce08280a496e3 0x96421182230551) (w 0x1bfc32185cf04aa 0x2dd633f865f0bd2 0x23bc4818905145a 0x23fc38f87110e12)) (q (w 0x18542fd88fd11ca 0x23ec2f888f70c0e 0x240a516cb670e3a 0x11fc2e84b678e0a) (w 0x187455f4b778452 0x240c47b8a7296f3 0x28b435588fd0d52 0x28b435588fd0ba6)))) (q (q (q (w 0x1aa4375890296f7 0xfac5b64b7d945a 0x15c428c88fb0682 0x1ab447486a91206) (w 0x2df25b6ca2d16f6 0x2dec23d8b6d14f6 0x23f4354890311ee 0x23f45368a2d0d56)) (q (w 0x28b435686ab11d2 0x21cc3b44a2d911a 0x37600080dd0e4a 0x6243b4c0bf0149) (w 0x1d6442687d694f7 0x73c18684588faf 0x1ac41e5832c96db 0x8d4002823896f7))) (q (q (w 0x8e620e839e846b 0x146a408c8851021 0xcb25bec5710a8a 0x181413a4b7f943a) (w 0x62c0a34b81848a 0x9141384b83874a 0x187c1454b858bf2 0x116c2168a54970f)) (q (w 0x241a52ac3ed08a6 0x834103893d0c46 0x17c42e085c90b6a 0xdbc29c86cc9713) (w 0x3f44f44b8b8d76 0x1b141228350971b 0x185c27c849c971f 0x29860df8a609723))))))) (q (q (q (q (q (q (w 0x296a5b8c61f16e1 0xa941634b93862e 0xec45c94b9587c6 0x1b9c35085c29727) (w 0x1cec43e8837172f 0x1ce63db87b90e72 0x1dca3dbc4790ba1 0x62c0a54773905a)) (q (w 0xb7c0f682ae9733 0x9042078350855f 0x2e7604282c89737 0x208425e872f1009) (w 0x201610082788e5f 0xd7a410c47b0ba5 0x154459a4b9f84a6 0x49609282889743))) (q (q (w 0x5ba5d1c6010d99 0x187c2e74ba5810a 0x2ea60a58168974f 0x1b4a5d5c3ef0de1) (w 0x13408e4bad8aa6 0x2ec631386ce975f 0x1e4a5d9c1a7175d 0x21643b84bb595c6)) (q (w 0x2ee608e8bb78f2e 0xbf41c4804d04f2 0x200e40184bc9777 0x174a5dec6bb12f1) (w 0x89c19d4bbf89ba 0x1e5643587949783 0xab25e1c25b06bd 0x291c3664bc585ae)))) (q (q (q (w 0x1cee39d8796978f 0xb1a585cb0b0f2d 0x18843674bc9810a 0x2f360c7814a9797) (w 0xcf25e7c30f08ad 0x2dfc3664bd181da 0xe143664b7f8d5a 0x2f5651b833297a7)) (q (w 0x17625ebc0e90679 0x4725ecc4830b6a 0xe0c1958bdb8f6a 0x2525eec317040e) (w 0x1d043ba47558eaa 0x1dbe435876e8e83 0x20da3bac53b1765 0xc0c052483790fe))) (q (q (w 0x120c2ee487f8616 0x3f436383529767 0x2a4e1298a9297bf 0xcd23cbca210f2d) (w 0x8ec1b14a2186fe 0x292e1da8a4a97c3 0x81c5f1c3150661 0x3e407a872c97cb)) (q (w 0x2fa618a8b7a97cf 0xc742248a3f17bd 0x28a251fc373080a 0x170a5f5c5bb0b7a) (w 0x1a8c35286e7106e 0x95c1af4bed8d5e 0xd841728aee97df 0x13ec24e4aef86c6))))) (q (q (q (q (w 0x15cc2a1851a97e3 0x2fd635c89e897e7 0x27a25fbc52f13d1 0xc541aa4bf98a6e) (w 0xc5c1d4832e97f7 0x4743da832e97fb 0x2e145da85c297ff 0xe92600c5b50bf2)) (q (w 0x153c3674c038556 0x81c3058278980b 0x30261ed8340980f 0x302e19787b50225) (w 0x2ffa404c8090979 0xf044d34c0d81ae 0x30462ab851a981f 0x304e5ef87bf0235))) (q (q (w 0x19a60ac30708a5 0x305e05c801d0256 0x306618a80d71815 0x148460dc8110fe5) (w 0x17f42418499183b 0x1d264328748983f 0xa3a610c0f30a49 0x462611c25b00ca)) (q (w 0xdbc4b14c2581fa 0x1fa643287e8984f 0x1c9643987250001 0x30a603f81c302dd) (w 0xcca615c5850a41 0xa3a616c317076a 0xa840f74c2f80c6 0x84c15082c09863)))) (q (q (q (w 0x30d644d80a49867 0x30de12c86830bd1 0x31261cc30d0149 0x20444334c3b80be) (w 0x10e421d80a4987b 0x31061868ae6987f 0x2472621c31514b5 0xcb2622c20d03fe)) (q (w 0x242a5f6cbed0e72 0x292623c36f070a 0xd92624c427084a 0x6440524c4b81e6) (w 0x17ec30989c0989b 0x31461c28a5a989f 0xd841af81051651 0x314e3cb82709653))) (q (q (w 0x81c5bf4c558662 0xc541b786bb0c1e 0xdbc1c388c898af 0x1ae435d896c98b3) (w 0x317618a8b8e98b7 0x2ef262fc2071275 0x21343ac4bbd8d6a 0x106c3eb80948eb3)) (q (w 0x1f5e17882ff0837 0x2136079803f025d 0x318601c80371555 0x318e27884ed0b61) (w 0x287e2018885143d 0x1e02632c67f0dfd 0x1e0604a875310e6 0x23b2633c147073d)))))) (q (q (q (q (q (w 0x1b32634c3cd076a 0x18f437f4c6b8c1a 0x230c10388da98db 0x31c6152839c98df) (w 0x19409b4c7387c2 0x30d64c18c3498eb 0x31de01c803b06b9 0xe144614c79814a)) (q (w 0xa8c0f74c7b870e 0x31f6150839c8547 0x170a63fc6190d99 0x2fc5784c818d4a) (w 0x1f2e44287ca95e3 0x12d23e9c7e30fa5 0x91413a4c838c62 0x321e02b8288990b))) (q (q (w 0x252394c7290001 0x10a422c47598eb2 0x322e2da85da9913 0x140c0524c8d8cf2) (w 0x305e01b8c16991f 0x1642036c03700d9 0x13c42c9459189e2 0x1a1e27986868b27)) (q (w 0x98a134c03b04d1 0x13cc34242638076 0x99601d82648d0b 0x422133c03b04cd) (w 0xe408341098072 0x14162768504820f 0x1ba276c4ed0a0d 0xdc034406f806e)))) (q (q (q (w 0x19e01b806680d3 0x29ea035c03700d5 0x13cc3ff450789e2 0x13f627284fc8fff) (w 0x121a242c0350909 0xd42444487806a 0x13e017804e8913 0x11b2028c02f00a1)) (q (w 0x1174237446d88ba 0x162e274858a88df 0x19f22c6c4e90b19 0xcc126467d89d6) (w 0x92e019824a849b 0x2bfa127c033049d 0x17d45b14a7b8d56 0x2d8e3318b9495ff))) (q (q (w 0x30b2525c6b11495 0x1abc52c4b958d62 0x284e3628a1294b3 0x14a5c5c6ad1715) (w 0xeac5204053805e 0x28e0518b1e9483 0x77a58fc6b31711 0x1abc39c41df89e6)) (q (w 0x2e262308bea8e73 0x2f9a5ddc6171775 0xdb460c4be78062 0x30663618c1e97d7) (w 0x28ea3ebc2fd0fad 0x1b0c5af4a3b876e 0x6398800096bf 0x25200dc73f0035))))) (q (q (q (q (w 0x1d4c04a47318eae 0x2563ad80948e7f 0x32a058c75f0161 0x1d9406547538ec6) (w 0x1d6e3b080ca8eaf 0x602065c7670195 0x1e1c0f341818efe 0x79e3c281e68ebf)) (q (w 0xb523b0c7b105a9 0x201c25e42d58f5e 0x134640584d0897b 0x18ea2afc81f0abd) (w 0x218c353463b9092 0x1d6e442875a8d4f 0xb520f3c88503cd 0x22142af42d5910a))) (q (q (w 0x1d8e42c87f88abf 0x215a3b2c8591085 0x21643b0476790b2 0x1dfe41687fa8ec3) (w 0x2c23c2c82d1031 0x20b43ab40b1905a 0x1e1e43d87cc8eaf 0x1d7a3a9c87b0ea5)) (q (w 0x21ac3fb475f90f6 0x1eb63f187ac8f5f 0x6a3cdc7e30f35 0x1f8c065401b8fc6) (w 0x1e2643987888197 0x1d3a39fc8730e7d 0x21d43f3474f90ea 0x1ca643a87288f63)))) (q (q (q (w 0x1fba3e6c8751001 0x21943c647e390ca 0x1d2e412874a8f1b 0x252000c8250001) (w 0x209425e4095904a 0x1e8e3ec87a2897b 0x121a242c45f0909 0x117c244448788be)) (q (w 0x121627384848913 0x1222243c4e7090d 0x13bc246448989ce 0x122e277848a891b) (w 0x22247c4ef091d 0xf400447d99142 0x1fbe01680088fcf 0x13023fbc8a70011))) (q (q (w 0x13bc5ae47f99152 0x1fee451800889df 0x22400c8910011 0x22c40044807917e) (w 0x206644680089017 0x2240fc8b30011 0x226400448259156 0x210e4448008905b)) (q (w 0x22424c8bb0011 0xc745204857915e 0x28e04e80a290b3 0x10c2431c8f7151d) (w 0x187c5ba443187c2 0x21ae18a835090cb 0x23f2439c31506a5 0x4b243ac8e5040e)))))))) (q (q (q (q (q (q (q (w 0x5141d0487b8212 0xc0c185841f014a 0x15c062430387aa 0xc6418d872a80af) (w 0x223621983a4910b 0x228629e853911a1 0x228446c853f1379 0x14cc29f88d69143)) (q (w 0x22a453488d09153 0x290650d87c09153 0x29a618a8873065e 0x283c4ef853711b1) (w 0x210c29b8824941f 0x21fc0828360951f 0x2d7620e83d508a2 0xa84109825303dd))) (q (q (w 0x1f643fb872c96eb 0x307e33f86428fb3 0xb023aec3e10eb9 0x422616c3e100fe) (w 0x19fc2f34c918316 0x325636083509927 0x2c264bc20304f1 0xc3a058c07309f6)) (q (w 0xf0c4954c998132 0xeac4764c9b875a 0x230a64dcc9b11ce 0x149264ec37106e6) (w 0x32863e38c9f8f0a 0x1cb2651c23d17cd 0x9046514ca5852a 0x13429d8b909947)))) (q (q (q (w 0x32a651e8b8e994f 0xcea655c7630ee1 0x1e6c3fe4cad8432 0xbd403982b8995f) (w 0x32ce02082749963 0x32d614b85bd03cd 0x32de026861704f1 0x6bc08e4cb99386)) (q (w 0x18842f44cbb808e 0x32fe2da85dc997b 0x330636282450bf2 0x330e39887e3090d) (w 0x179c2f682e70d0d 0xb940f48264998b 0x20443b54cc786c6 0x1302665c5231993))) (q (q (w 0x69447d496b92d6 0x6440834ccd8362 0x1a12667c35f06c6 0x3cc08c4cd18c7a) (w 0x8ec19f8363019a 0x334e13c827703e2 0x130266ac2030b85 0x199432f895192a2)) (q (w 0x336651a85c299af 0x1fd266dc83b0b8d 0x17e42e147f595c6 0x2ee46034cdd8b6a) (w 0x1d943dc4bb98706 0x312e11d8c4a99bf 0x9e2670c1ff196d 0xbc08c4ce38f2e))))) (q (q (q (q (w 0x7fc62f4ce58062 0x26664cc84c098bf 0x116c22a842710fd 0xa64393874c99cf) (w 0x1c9e15c82b500f2 0x148a674c13b0735 0x19d437f4ceb8b06 0x33be32f86f299db)) (q (w 0x33c6138823b0bd1 0x1732679c6bf13c9 0x170a67ac4730c3a 0x93a323c6470b6e) (w 0x100c1b04cf78f1a 0x8644244cf981e6 0x339a67dc9410456 0x8ac19c4cfd87de))) (q (q (w 0x340633386f299ff 0x217a48bc9170981 0x1e040d94d0388c2 0x10400c82788367) (w 0xfac1fb88ee8f03 0x341e02682749a0b 0x1d52684c1f70b85 0x24b220bc419082e)) (q (w 0x1bfa20cc2f705fa 0xbd413c4d0b8806 0x343e26284fc9a1b 0xd7a688c9d90981) (w 0x212c33e4d138852 0x345620883529097 0x78e13c81e304ed 0x345e020820904f1)))) (q (q (q (w 0x34660f9823d04e1 0x1492402c0411009 0x16e46844d1b9022 0x8b410e8ac29a13) (w 0xf9c4734d1d8462 0x1cbc2b64d1f87d2 0x68407c811a8adb 0x23ec1f989388e5f)) (q (w 0xebc1da89489a43 0x8b61168abc9a47 0x2a5a55ec25f0bd1 0x3452692c88b11e2) (w 0x2e6a68ac31d01f2 0xc2c5964b9b863a 0x3352693c45508b6 0x103c3984d298b6e))) (q (q (w 0x312422a4d2b8822 0x34be21484549a5b 0xcf40138219156d 0xe244b14d318676) (w 0xfcc6984d3386ee 0x23a41f689269a63 0x24e41f688fa9a6b 0x349e1f38d269a6f)) (q (w 0xcf269cc2e704c5 0x196466a4d3b87d2 0x8ac10c8ab29a7b 0xf144a3892b0676) (w 0x12721e2c3a70782 0xd4260dc5211836 0x9142ed86751a16 0x1bfa685c3770d8a)))))) (q (q (q (q (q (w 0x1e142904d3f8d02 0x1e142914d41908a 0x14dc1ab8d438f8e 0x1a6c6544d4581fa) (w 0x80c5c28c010f22 0x1ec63d887469953 0xc7e18f83210e51 0x80c17b86531801)) (q (w 0x3ec07b872c9a8f 0x200c2c487309a93 0x34a63258d288b13 0xd7c1b0826116e5) (w 0x1ab41974b739892 0x2e826a5c0d70766 0x163c6474ba18ade 0x1f12647c5ad0b66))) (q (q (w 0x2e3c2ef8d4d8eca 0x331c1b04d4f848a 0x1ec3a78754998f 0x1ee0ae815f02f2) (w 0x5e6103831518a9 0x1d3e16f81ed0555 0x354617282e70dfd 0xee44778d311259)) (q (w 0x34c64bd83bb1a46 0x51a1d7c3af0789 0xf161d2839d07ae 0x1bb26a9c71d130d) (w 0x1bba6aac98314e6 0xfac6a98d578ae2 0x1ab44a386a9131e 0x8c410e8ab29ab3)))) (q (q (q (w 0x357632f86ea9ab7 0x35646afc71f12f5 0x356e6ad833e9ab3 0x226b0c98314e5) (w 0x1b4a6b1c21b045e 0x35843758d658a12 0x1ac44c78d59131a 0x1baa6adcd5b128e)) (q (w 0xbf465b4d678a1e 0x1c8c4c34d698712 0x89410a8ab29ad7 0x100c1b089609adb) (w 0x46c22480f301fa 0x1e643ca87730fbe 0xe24308804d04f2 0x15240d588cb12fe))) (q (q (w 0x146c4c3852b0a9a 0x142c36941ab96fa 0x24341798d650356 0xfdc49588ed1ada) (w 0xcf40f883a707ea 0x2a0c4bd8985067e 0x35644c686af131e 0x356c4c486b3128e)) (q (w 0x9e45db811a8357 0x356e308804d176f 0x11226b2c63d0dd9 0x1e144224d6f8fbe) (w 0x35ce0d381169ae3 0x1492518c9831461 0x14340d54cc99992 0x15146b54d758daa))))) (q (q (q (q (w 0xfac6b5c97b0da6 0x263c4a38d6d0676 0x18a44c486af0d66 0xfac5e04d6d9aea) (w 0x26244a38d5f1aeb 0x1aa435586ad131e 0x2afa6afcd6d131a 0x2a6c0d54d6d843a)) (q (w 0xddc07e8bb69aef 0x1bbc3318a309af3 0x14443754d7b8dda 0x35fe2a286d29afb) (w 0x6ac2898d610ba5 0x251c10e86a9131e 0x263435589890d5a 0x3bc5594d779aee))) (q (q (w 0x17526c0cd770356 0x360e559847f004e 0x35dc0d580e71565 0x1acc6c189889b0b) (w 0x35844a381ab1aee 0x1acc4c486b1131e 0xe9c6aa4d61928e 0x32dc3c98a1b0656)) (q (w 0x6ac066869b05ee 0x24346c288cb0706 0x25fc358898f1abe 0x1acc4c48d610c4e) (w 0x35566ac898d128e 0x355449586671af9 0x2624358898f0356 0x2a1a6aac9470d66)))) (q (q (q (w 0x7c40ff892b0cce 0x357c48681ab1aaa 0x1acc4c486b1131e 0x1eca0d5cd81128e) (w 0x6242c94a8790be 0x35662418d1a9aab 0x1b3a6afc797196d 0xbdc65b4d618a8a)) (q (w 0xd543df81189aef 0x9d42348ca28f7f 0x1cec08c8cbb093e 0x1eec3dc87730efe) (w 0x81c27c804d0a76 0x18844c4897f17ca 0x6ac4be89810c36 0xb345f34d818be2))) (q (q (w 0x2e0413b81f5040a 0x1dcc39d8b8f1976 0x1ecc3dd87b9147a 0x914362804d0f7e) (w 0x24aa65dc3150a76 0x7fc1d38d839af6 0x260465d8331065e 0xc542f881ab12fa)) (q (w 0x261c3688d811316 0x1a2c2e1497d9afe 0x1ee45218a350bb6 0x2f9410381790f66) (w 0x25fc31389890b6a 0x262c362824512fa 0x35fc4c381ab1b02 0x116a0bcc6d10be2))))))) (q (q (q (q (q (q (w 0x32ee0e4897d861a 0x31240dc8ae708a5 0x9c2573ccbb1a5a 0x1dcc39d81171896) (w 0x25843dd87b90852 0x7fc17b8179066a 0x1b442f881ab0706 0x24ac1d389850a62)) (q (w 0xfac4a380d707de 0x261c1f888ed034e 0x5e652488cb1afe 0x19d41b68afb12c1) (w 0x290c3de85d9066a 0x120c2e188311076 0x25fc10686530b6a 0x2434314862d1312))) (q (q (w 0x1b442f881ab02f2 0x35c1f7892b074e 0xfc447683eb128e 0x26143618a491196) (w 0x261c386899082f3 0x2ee20bccd7f02f2 0x24344bf82f7009a 0x186c31186211312)) (q (w 0x312c0bc898a9897 0x24ac4c285310da2 0xfac4a380d707de 0x261c1f888ed034e) (w 0x5e652488cb1afe 0x164241ec83d0bb1 0x18f437e86ff085a 0x1c344c886ef1462)))) (q (q (q (w 0x5e43768d7f130e 0x28c657d899082f3 0x2f2a0bcc1791ad5 0xc545274c4b8a92) (w 0x34b631186d09977 0x1bf437f81950b21 0x360640885209ad7 0x14243754d85904e)) (q (w 0x33761038cdc9b0f 0x17326c4c0d70ee9 0x100c2244d8b8a16 0x363e23285c09b1b) (w 0x1d3639f874d00f1 0x179c662863d1b15 0x36460ff82789b17 0x114a54cca9910e5))) (q (q (w 0x10a40dc8d9390fe 0x35c42934d959a5e 0x365e12f83669ae3 0x2f626ccccc90235) (w 0x32325ecc6bf0cf2 0x120c24e4c8d8be6 0xa41464d9b8bfa 0x81c1384d9d8042)) (q (w 0x18a43684d9f8c16 0x368e3b18d9a9b43 0x7240dc8c491b25 0x36960c283609b27) (w 0x369e6d285910e01 0x261c0bc8717131d 0x2d820bcc6d30a8a 0xcb25b0c64f040e))))) (q (q (q (q (w 0x286c5718da99902 0x193c1038c070f26 0x36b608383669b57 0xd7a6d7c4830a49) (w 0x36c62148afb0bc6 0x2a5a6d9c0f306c5 0x17726dac5870b0a 0x1b141228b81092a)) (q (w 0x17043fa84989b6f 0x36e6071851a8feb 0x1d941aa86a50bb9 0x1b1440d88170f92) (w 0x36f66a685dc9b77 0x120c6ddcdbb0a49 0x36fe36280fd0a6a 0x1cb6120823d0e59))) (q (q (w 0x1f2408d817317bd 0x162a6e0c0fd0e82 0x14ac369458b9046 0x161c665811a9b87) (w 0x32ac6cd41a18342 0x115428387009997 0x37161868305165a 0x2c3a53cca790bbd)) (q (w 0x20cc3664dc7820a 0x4da6e5caff1b93 0x151c4654dcd81d2 0x91435285da9b9f) (w 0x120c2904dd1971e 0x5e4388898c9ba7 0x375e35c89849bab 0x1ffa6ecc01108dd)))) (q (q (q (w 0x10a422a84531b4a 0x37760e2845a9bb7 0xe9c1e58bc1128d 0x7240dc80a49bbf) (w 0x378e10385c89bc3 0x171a6f2c20d16fd 0xcba6f3c32d0d4a 0x14cc4c24de981a6)) (q (w 0x5e46eb898c9bd7 0x6ac6f586cc9baf 0x37b60bc898d0d6e 0x37be0bc871f1319) (w 0x25fa6f8c78d0e61 0x37544c74df39bd6 0x4dc0c281329beb 0x37e608281349bef))) (q (q (w 0x1c2431e8a3112c1 0x24ac51384c11a8e 0x260c5d08571162e 0x5e44c683850356) (w 0x263c6f7897b03a6 0x19145134a319baa 0x2da63418b689743 0x1c244c88571191e)) (q (w 0x5e44c689831136 0x15446f7897b03a6 0x28c44c58dd5131e 0xe9c1e48d829463) (w 0x20ce41985c29b07 0x37ee39287e508d9 0x5e44c68a311aa5 0x176433a8afa9463)))))) (q (q (q (q (q (w 0x26146db848312c2 0x290c3cd8ae314f6 0x37b4433887110d2 0xe143078def12f6) (w 0x263435b897f040e 0x36de51885b502f2 0x24346db87091321 0x26326dbc179131a)) (q (w 0x1b326f6c1790e12 0x14cc1388dfd9616 0x11644c282eb0d72 0x2dcc1af81cf0476) (w 0x26340d589831136 0x315a6ffc42902f2 0x37544c78d831bd6 0x37b44c88dff12c2))) (q (q (w 0x37bc4bd8db71316 0x25fc10383850c1e 0x5e44c6890d1462 0x1ef46c1833492ff) (w 0x360e0d58a3190e2 0x232c6dbc5371309 0x37ae0bc898d12fe 0x375c6f58a310d99)) (q (w 0x232c06b8dd5131e 0x183c1c2820712fe 0x5e44c681ab121a 0x24ac1f78d7a92ff) (w 0x25ec06b8d83041a 0xc1c5a84a319bde 0x2e842e14b5187de 0x83419686a51743)))) (q (q (q (w 0x6ac5a8892b0792 0x2b8c43887bd12fe 0x35ee6f7897b10d2 0x181c6bd8a311195) (w 0x28c66fa8179131a 0x35ee0bc86071319 0x5e44c68c8f1be5 0x226c4c18a530a56)) (q (w 0x35ec6db86cc9b07 0x28c40bc898d0356 0x10ac6c14db79bae 0x15c42d681950b26) (w 0x232c0e984590a56 0x6ac6bd86cd1b6e 0x375c5188179131a 0x36de6f7897b1bea))) (q (q (w 0x163c2ba8ad70e05 0x26445138d83165a 0xc3418280a50e12 0x375c6bd86cd1b6e) (w 0x260c44d8a311bea 0x25ec0bc898d0356 0x2aca0d5c97f1bde 0x4146fc8af300b2)) (q (w 0xc341828c49014a 0x16b244dc9831136 0x373a4c1c5710b26 0x5e44c681ab070e) (w 0x116421389829463 0x28c40e9889b1912 0x232c1b7896112fe 0x5e44c681ab070e))))) (q (q (q (q (w 0x6ae6fa8def12f6 0x2941b2c10506c9 0x226e18683051892 0xd8a091c12306c5) (w 0xf246f2497f84b6 0x260e35d836f062a 0x5e44c681ab1aa5 0x1a9441986cc8357)) (q (w 0x34419848338d3e 0x114a518c2070636 0x1aec5bf4ad78852 0x9146df4af3862a) (w 0x35ee1db83969aa7 0x2efa6c1c21d0675 0xb940f74bbf89c2 0x60c3b44db785c2))) (q (q (w 0x29ce4ea8a728ed3 0x1c746e7c70913e5 0x1b5631186d49baf 0x13026f2c0290011) (w 0x1a8c37348f791ee 0x1ac450d8879065a 0x85c3f385ec9bd7 0xefc4d24ded8452)) (q (w 0x2ec1464def879a 0x1c344d34df38516 0x27cc38389f09beb 0xdf41b589629bff) (w 0x243c1b4890a9c03 0xe0c4664e019c02 0xdfc4614e0386fa 0xcca701ce03121e)))) (q (q (q (w 0x17942464e059902 0x4c400e8134891b 0x382603581349c0f 0x472705c25f06c5) (w 0x41a706c0d90086 0x18c1484e0f8316 0x384e50489449c23 0x38564a4836d1199)) (q (w 0x385e2da85f30bb5 0x1c0270cc1d908b1 0x29459684590312 0x13cc27886fc9c37) (w 0x384e1bf8e129c3b 0x384e7098e1512c5 0x38564b6836d12a5 0x387e4cd837f12a5))) (q (q (w 0x2322646c6bd1919 0x17cc2e14a099412 0x1abc3278e218b6a 0x389620e84529c47) (w 0x389e4aa836d12dd 0x38a64d3837312f1 0x38ae35886af12ad 0x38b61eb8de108a1)) (q (w 0x201a717c37312d9 0x2afa718c215044a 0x8944214e33844e 0x38de11482909c6b) (w 0x38e64ab837f133d 0xc34052818b0471 0xd841af82571c5a 0x2682716c41d07ae))))))))) (q (q (q (q (q (q (q (q (w 0x249a71dc95906fe 0x250271ec3b50772 0x38f671e895d0762 0x38fe4aa837f1339) (w 0xe7c720ce0f06c1 0xa4611082909c87 0x253264fcc9f1089 0xd7a722c99506fe)) (q (w 0xc42723c2570872 0x259a188c28b1be6 0x22724c99506e6 0xec1b14e4b81de) (w 0x151446c4e4d8072 0x2312727c6d30e2e 0x191432986ed07de 0x176433a8d6a9ca3))) (q (q (w 0x290c46b86c30906 0x1acc1068e211062 0xfac1f788c7118a 0x164437e4e538b6a) (w 0x61c260863d1cab 0x116c22984df1caf 0x394c6e286ed0dde 0x236439188cd1ca2)) (q (w 0x236c46a88890a8a 0x1b4c36885f11b42 0x395a46acd2d11ba 0x116c22984df0b52) (w 0x1b4c6e286ed0dde 0x393c46a88e08b53 0x210a46acabb11a2 0x369c22c4e4f81de)))) (q (q (q (w 0x64c1ae4da78852 0xc3414180a51ca3 0x1b443808da71ca7 0xc1470c4da78852) (w 0x369a70cc09b0142 0x10a470c870109e2 0x163c61c8c889b4f 0x10a438084f10b4a)) (q (w 0x116261cc6d31c8e 0x30e46d38de11ca6 0x391c38084f10da2 0x30e62148c770852) (w 0x1bfc1f58d650d09 0x226445d836d112e 0x20f43494d65813e 0x1b1441ec4830ca6))) (q (q (w 0x251449384f90b6a 0x20f26d3c94d12b2 0x24a427c85b50d86 0x369c1b6896712e6) (w 0x385404c8e1b05d6 0xfac2cf8e270b22 0x1b4c2d486eb07de 0x387436885f11a5a)) (q (w 0x3f46b885d8907b 0x279c6b8c6c50906 0x27144ff89770b6a 0x19d4342863d107a) (w 0x17c438086ff0b06 0x3594369852b0da2 0x151470c483d9a5a 0x25dc1b6895d07d2))))) (q (q (q (q (w 0xc1422986d311aa 0x1c042d28e189acb 0x114c22c8d6507e2 0x235455d883d060a) (w 0x38822d2cc390da6 0x20f6329820d17aa 0x24a4359831701ae 0x2f564a2897311d6)) (q (w 0x359624187851429 0x21142ec86751ca9 0x17c470a84831aca 0x256436285b50da2) (w 0xdb44a6836d1c4e 0xfbc1f5854517aa 0x2f5636983a707e2 0x18f437e859f0b21))) (q (q (w 0xdb444b8acb0cde 0xdc01d889909be 0x2f542d486ef0dda 0x1b4c6968da11c3a) (w 0x85411288488b3f 0x1fcc4088a1497ab 0x369e27c84831b36 0x36f63628dbd06b1)) (q (w 0x36f411d8bd50511 0x120c07e8da7007e 0x25742a289e713e2 0x16d41b6831d061a) (w 0x27144ff8977165a 0x5e42cf88bb13b2 0x1694201842d0846 0x34b446a8abb1872)))) (q (q (q (w 0x1b4c29586d10be2 0x1c8c2a289f08b3f 0x16962cf86d3134a 0xd843808193020d) (w 0xec1298e4a93b3 0x276421d810706c6 0xd8c21d810693b3 0x276419f827f06be)) (q (w 0x8414449d98da2 0x164421d8e5097ab 0x366c08785269b4f 0x1774422877f0f0a) (w 0x38fc27c8da70476 0x1b442f885830a8a 0x1b0c2da86d30a56 0x39146968e3b0906))) (q (q (w 0x369e55d88d513b2 0x10e4342863d1b0d 0x34b436987010dfa 0x276470f4da79b4e) (w 0x26726d3c8d51b4e 0x16726dec96f06e6 0x38bc4cd4e159052 0x38be1fa86ec9c33)) (q (w 0x1b4c2a287231b79 0x35c40ca8cec9c77 0x2682676c5830b22 0x19d42ec88451aca) (w 0x14ac2ca8ced0dfa 0x268424186c30b6a 0x33b42a2899c99db 0x392470c8e3b12c6)))))) (q (q (q (q (q (w 0x2aec2cf85a51b4e 0x1b442f88d2d11aa 0x27644b8459f8da6 0x235471c899f06e6) (w 0x255a2d2cda10b3e 0x16a44b883eb06da 0x27444fc85a51872 0x23546d0859f1162)) (q (w 0x1c5c2a289ea8b3f 0x371422945a59b42 0x19dc14c863a8b53 0x1a9e3c286a68c77) (w 0x1d7c41f49d18a4a 0x91c14b81fb0bba 0x7ee18e85b50d8a 0x1abc07e848313a1))) (q (q (w 0xc7436d85b50d8a 0x16a23afc52b13be 0x5e22d4c3d30846 0x27b445785a90ebe) (w 0x1c5c4e68e2712de 0x26f22d4cd2d0da6 0x1b4c2d285a90e2e 0x235455d8c390a8a)) (q (w 0x26722d2c59f0da6 0x1d7e38b85a98e32 0x1d7a46ac4330dfd 0x16944ecc6d30a8a) (w 0x29142ec459f8b3e 0x30e61a285dc8b4b 0x33b6470836d12ed 0x28267098a091199)))) (q (q (q (w 0x35961b1819106bd 0x369e23284691451 0x2eca709c3470bb9 0x32fa5d9c5f70b6a) (w 0x9542f44cbf8bee 0x38e6112833a9c33 0x38a46bf870d1b79 0xe0c4854dbd8b3e)) (q (w 0xddc4844e2986da 0x378271fce29128a 0x39162298455060a 0x39264ad837b1289) (w 0x39241b6838712e9 0x30561f78c149c93 0x3882573c3f115cd 0x3946359820d0ca6))) (q (q (w 0x394e48983831299 0x8e22c0c5810de1 0x1bca720c3d91c82 0x10bc1af4e5587ca) (w 0x10741af4e5784ae 0x37cc034828c9cb3 0x396e01e848a9be7 0x122c6c54e5d8bda)) (q (w 0x362e20e8e408917 0x1bb2720c6330da1 0xe1c4844e5f8cbe 0xe0c4ad4e619242) (w 0x187c2f64e63871e 0x399e1838e249ccb 0x321a734c221190d 0xc347084c87861a))))) (q (q (q (q (w 0x39ae12d8e649c23 0x39b610b822915a1 0xcae195869b0669 0xf1219ac52d13c9) (w 0x1bc20c5c3a50316 0x170a737c3f90cc6 0x277a738c5b50bee 0x134c2764e738a8a)) (q (w 0x39de4ee84c09ceb 0x120c29a8cc9022d 0x39e63028dbe9993 0x1acc23482110b8d) (w 0x39ee08481348b8f 0x39e273ec09900be 0x20dc3734e79848a 0x13e42fe8498906f))) (q (q (w 0x3f42988d729cff 0x3a0e33186ec9d03 0x3a161d4840514d1 0x422743c2a50745) (w 0x32ac08d4e899bee 0x13ee27d81af093a 0x1272655c225067d 0xcb25c0cb81195e)) (q (w 0xbf41384e8b8f2e 0x7b41324e8d8bfe 0x26360bc898c9d1f 0x13ba247c03d091d) (w 0xec24644ef807a 0x3a464ea84c0891b 0x34d249ac9350981 0x398c7304d1f9a3e)))) (q (q (q (w 0x28e04c80a29a6b 0x36f21d7c3af1a61 0xc247344d318216 0x39861bb8e789b7b) (w 0x352a65ac3231969 0xdac5f24d4b862e 0x34f63578d3c97cb 0x369265dc6b31975)) (q (w 0xee46ef4da58876 0x2f662f98bd89bbf 0x2bca719c62b1c65 0x1c5494af386de) (w 0x37b630f8dec9527 0x2bba518c3831461 0x6a40584aef9c9a 0x349647a8d248163))) (q (q (w 0x37ea6cac3ed1b29 0x17fc5b04dfb88ba 0x20ce34d883296c3 0x3a12731c6c31a35) (w 0x1fbc3ec4e6986d2 0x1fbe6318c8e8fb3 0x353a2c4c4e90b11 0xc46a44c638d8a)) (q (w 0x35163638d44991f 0x1cb26a4c6c51ba1 0x13a46da472d8066 0x2a661b68a989a9f) (w 0x35c26c9c3ed1b25 0x11746d34d718a6a 0x13ee29d84fa9b4f 0x386a6d5c6b11b55))))))) (q (q (q (q (q (q (w 0x1b1c6dd4db59c3a 0x2e063028b809b77 0x19ca664c6c31991 0x352a336c66d097e) (w 0x1acc5f24673870e 0x32ee1b58cba97cb 0x3372518c6b31461 0x1ac45b04cdd8d66)) (q (w 0x35161bd8d4496c3 0x36aa27dc04909f5 0x17c0964d4b8c16 0x374631f83a49b57) (w 0x30c264bc611192d 0x100c3804c318426 0x39e63ca8d6e9c37 0x72c4d2872313e1))) (q (q (w 0x372466a4e858392 0x1caa6e4c6ab0b6a 0x10fa749c20503ea 0x35941af81ef05c2) (w 0xb6c05d8c4c887f 0x313601b845b08aa 0xb0274ac63f0739 0x11c08d4e97853e)) (q (w 0xd0274dc1af1d33 0x28d457f4e9d843a 0x3a86211839c9d3f 0x3a8e394878b049d) (w 0xcaa752cb0b196d 0x36c4424ea78f6a 0x25ae2bd896a9d53 0x1bba64ac4131929)))) (q (q (q (w 0x27c2755c6ed09be 0x193c2e445a98b52 0x182c30b89be9d5b 0x3ac651b832a9d5f) (w 0x3ace16d83030881 0x2d3275ac6690981 0x6340524b4d87c2 0x84c61683a31b6e)) (q (w 0x30b6150800707c2 0x36dc17482bf0c85 0xe8c0c684310882 0x1fc260841f1692) (w 0xa8400383e1010a 0x110672d85ee857f 0x77c2204db78c7a 0x3a12220cb4903bf))) (q (q (w 0x26c0628de10ebe 0x36dc260844109ae 0xb042e581e90c66 0x1b44616806d058a) (w 0xa84003800507c2 0x2f7a220c2bf169a 0x198475a4c2d862a 0x3abc304891c9b6f)) (q (w 0x2d3439185a89d0b 0xa8422080070606 0x16a43af89a48b53 0xa8400384410606) (w 0xbf448d4303969a 0x86c33488208883 0xf841818c7c8b53 0xc245a48eb28607))))) (q (q (q (q (w 0xf840038c3316ea 0x4da410c2bf0542 0x2bc416d80a50176 0x18cc3674b75831a) (w 0x1bf20efc54d03be 0x30a42be84c10c7a 0x36dc0f481df1692 0x20845ba82c50582)) (q (w 0xe8c15f818d0b22 0xc0c071854d073a 0x35fc150800707c2 0x12942f4848e83bf) (w 0xb1638b8922857f 0x77c181c5490da5 0x269438f8a0283bf 0x2dd63838a029043))) (q (q (w 0x193c5014c29940a 0x15f42714c7d93ee 0x3ad638f89a49d67 0x268a618c2551861) (w 0xe144a44eb78e32 0x1c4475b4eb98716 0x3af63838a049d77 0x1c4438c89a31d42)) (q (w 0x3afe15083e103be 0x1c244d28ea1140d 0x2d3475f8a030e3e 0x77e1f082a103be) (w 0x269a5a6c2dd0d0d 0x254a75fc7190e0e 0x2d540b74ec18d7e 0x1b8c38b8dfe9d87)))) (q (q (q (w 0x3b1e3da81169d8b 0x3b26623836b12e9 0xd3a765c25f06bd 0x25621a7c3570d3e) (w 0x24821abc9f5040e 0x3b36487890b06ea 0xcb2767cb031cb5 0x2d62768c31506d2)) (q (w 0xc541b48e51041a 0x2772769c3bd0d66 0x13c627984f10dfa 0x13ce10b82130cdd) (w 0x3b561038b5919b9 0x337476bca3716c9 0x3d41aa4ed9840e 0xdac62143218642))) (q (q (w 0xbcc0ff82b49887 0x3b760d28a3e9db7 0x19ca74fce9f0f71 0xdac62e4edf94a2) (w 0x81c1b5827498bb 0x1acc1b58c009dc3 0x3b9616582749dc7 0x1bb2773c0ed1a75)) (q (w 0xc7464a4ee987b2 0x3bae10f8338992b 0x3bb602887490e61 0x3952777c3df0679) (w 0x7fc1954ef18af2 0x30360d38c0c9de7 0x13c43868d7f1399 0x27360f6826289e3)))))) (q (q (q (q (q (w 0x3bd608c87b517c9 0x333a77bc10706c1 0xfdc5464ef983d2 0x37c66f8824e9df7) (w 0x51a754cea90655 0x1c244ee4efd829a 0x13c627889d51c3a 0x7ba4eac571155d)) (q (w 0x85400449dd84be 0x3643994e1d867e 0xf641ce4eff81a2 0x3c0e39987f09e03) (w 0x28ca782c3d9073d 0xdec5ef4f078792 0x3c2e2418e7e9e13 0x120c29a80fd1cc5))) (q (q (w 0x3c3e5718e509e1b 0x2402788c6231511 0xefc5018f13951a 0x23da78ac3a70782) (w 0x344278bc57f0af6 0x212278cc9030afa 0x15fc5014f1b81d6 0x81c4f04f1d9202)) (q (w 0x3c7e34f8695065a 0x1a7c34a8e8b04f1 0x11e623c80089d17 0x29aa790c3a71519) (w 0x2e40334a6b81ae 0x135c06284309e47 0xc013801d0592 0x7342bb816f15a2)))) (q (q (q (w 0x31cc748808503be 0x3352792c4f1083a 0x170a793c6530c16 0x1a547934f298c16) (w 0x28e41984f278d3a 0x1a54103860b0c9e 0x17b2795c69d0d3e 0x3b3c581848b0076)) (q (w 0x1bd44f1861b154a 0x462245c6bf0d7a 0x122c6794f2d8ee6 0xbdc745448b8d6a) (w 0x3cc662589ba9e5f 0x3cce35f870f1335 0x2eaa79ac3a70ddd 0x28d449b85c30c8a))) (q (q (w 0x3c7c74587b905ee 0x279c4f082071e6a 0x3a1435f869d0d2a 0x2ffa5d5c26b0922) (w 0x263406b81a70766 0x279c2bf8d8b11f2 0x42c34f869512da 0xe0c35f86c10d6a)) (q (w 0xe0c29d8f331756 0x278c798804d0916 0x277a245c6bf0d7a 0x1c1c35f848b1afe) (w 0x2404792898c8917 0x2eae1d383cd076a 0x2792742c00301e1 0x122e35f86b50916))))) (q (q (q (q (w 0x3c7e31186211225 0x34b424586bf1231 0x122e35f86bd13c6 0x120235ec57b1d21) (w 0x37b45c34f258042 0x3cc6231851a970f 0x1ad435f848b13c9 0x3cce1d9898c8917)) (q (w 0x24da260c4f10981 0x303c5034f378d8e 0x240c1e088ee981f 0x11f428d4def9bde) (w 0x269279dc0eb1e73 0x1b244c683af0752 0x26941e5892c875f 0x1b1c4f34b239646))) (q (q (w 0x1b1c47c4f3d92ee 0x193c2e14f3f91d6 0x52c0b24f41840e 0x250c1e58a0682cb) (w 0x3cde79b89289e87 0x3aac37686631ced 0x258c363899a9e8b 0x3d2679e83c11e8f)) (q (w 0x182c51cca390659 0x2b1432289fb040e 0x1a7434f86950dda 0x280436189e8958b) (w 0x28662788a189e97 0x107a052c4f10149 0x13c4218441f89e2 0x2cbe2788b2e8863)))) (q (q (q (w 0x294a52ac4f114a9 0x13c45304a5389e2 0x2bbe2788aee94c3 0x2ca263cc4f118f1) (w 0x13c45964b2989e2 0x2d262788b48965b 0x2bc261fc4f1187d 0x13c46244af189e2)) (q (w 0x2d762788b5c9893 0x33f243fc4f110fd 0x13c45b94cfd89e2 0x349e2788d2696e7) (w 0x3782673c4f119cd 0x13c46ca4de189e2 0x37162788dc49b2b 0x38b26c9c4f11b25))) (q (q (w 0x13c45734e2d89e2 0x39162788e4495cf 0x1da244dc4f11135 0x13c40ef476989e2) (w 0x36de2788db683bf 0x31025a5c4f11695 0x13c46264c4189e2 0x2b161f78ac489e3)) (q (w 0x26ea626c47b0981 0x173a7a6c9670d8e 0x1b1c4ef4f4f9b6e 0x317c4834f5192de) (w 0xfe45464f53988a 0x1b3c31189e29eab 0x27fc36189e69eaf 0x3d462a28f509eb3)))))))) (q (q (q (q (q (q (q (w 0x13027adc6c312d9 0x3d7e3758f5d8af6 0x3d8649b86c31279 0x278a7b1c5150b99) (w 0x3d6a7b2c9730d8e 0x1b0c4fa4f5b8d8a 0x1b0c4ef4f6793c2 0x24627b5c9ed1ed3)) (q (w 0x27827b6c91f0d86 0x278a7b7c9710d8e 0x26ea7b8c9c10a6a 0x23fa7b9c9c10d86) (w 0x2b627bac8f90d86 0x170c4988ad98c8a 0x27144ca89bf1e4e 0xcb451b869d0d2a))) (q (q (w 0x1a7c34a89bf040e 0x1ee43488cd89eef 0x1a54103832d1d16 0x385266cc69d0d3e) (w 0x14ec65387af034e 0x13466c4e1589f2 0x266c36189a099b3 0x3d967ad8f649ef3)) (q (w 0x26627bdc57b1331 0x33dc3a84f7d8cca 0x3dfe2a78f6a99ef 0x266a131c1e904c5) (w 0x10cc7214f818d86 0xebe37183a7075e 0x390e48586c71231 0x3e0e1af85e30dfd)))) (q (q (q (w 0x35fc4318a8d13e1 0xe9c1e083bd077e 0x35fc4de48638e46 0x3e1639186d10c42) (w 0x1b4c7c28f7f1ee5 0x81c7454f7f8e46 0x246c22089eb009a 0x188c5458d7f06fe)) (q (w 0x218c39186d10be2 0x35fc7b548639efe 0x218e39188631d17 0x31e4498809f0861) (w 0x27141da83cb131a 0x369405f81d9151a 0x3d342148d2f08a6 0x26541d386c90216))) (q (q (w 0x188424589c710c6 0x198c4a141d98da2 0x34be4828e770792 0x3dbc47e8d8b1e65) (w 0x2b5c79f4f33933e 0x9e406b82eb11de 0x20ec3de879b0662 0x1a5402682070b86)) (q (w 0x241a56bc69d0d3e 0x239448b83c90cc6 0x3dac1c18ad69ed7 0x2a343228d2f1e66) (w 0x122c08586ed1d56 0x3b145034ad7874e 0x2bea697c5950916 0x269479e8ec59bb6))))) (q (q (q (q (w 0x39346ed4f339176 0xe9c1d78ddb95f6 0x1c040dc8590875f 0x3cfc7b5c42308aa) (w 0xf344c683af1e92 0x42c6978f33076a 0x16540ec8ad7074e 0x17c443186231516)) (q (w 0x3dda0ecc6c90da2 0xc9c7298f1f0e2e 0x2a2c31188630be2 0xebe0ec86d10c42) (w 0x1341038f2f1285 0x269c49289fb158a 0x36c47b74ac58916 0x36c44854ad7933e))) (q (q (w 0x336448c890f0d8e 0x2b162f88ac515ae 0x38a47018db11249 0x122c0858ac50706) (w 0x2b5c66c82c4958b 0xebc56285f11a5e 0x218c3118a8b03b2 0xe0c1624ad78da2)) (q (w 0x188c4318ac515ae 0xebc0ec8a8b0da2 0x26346c58f6483b3 0x2a347bc8f750766) (w 0xe9c43186c90216 0x364c67343af83b2 0xf34362890512f2 0x269c5038a011e86)))) (q (q (q (w 0x3dd2562c3a7117e 0xed41e6898d1ed6 0x2b141d38f791eb2 0x218c364848b075e) (w 0x3d2a1d7c1d90b2a 0x3de2562c48b03b2 0x3dca56bc1d910c6 0x33660ec86d30a92)) (q (w 0x303634f86951819 0x1346068b331ee9 0x764369852b1eda 0x339e66c8ad7075e) (w 0x3db2697cd5104c9 0x339e0ec8ce70706 0x7f439488230b19 0x5dc28f855d08ba))) (q (q (w 0x16742e085c30192 0x20ac51a811702ba 0x1eec3dc87730e7a 0x3034197802f0086) (w 0x15847ba80d7034e 0x1bb43778a8d0c8a 0x122c34e869f0d2a 0x194c1068a388193)) (q (w 0x13e406483ef1ec2 0x1a7434f86951ece 0x167c66c8ad70a56 0x42c5628ce71b42) (w 0x76436885f10da6 0x1c5c7ac40c9875e 0x27ca064c1d90192 0x36c44ce41779afe)))))) (q (q (q (q (q (w 0x218c3698f511afe 0x122c06486d102ee 0x1fba064c0c91d16 0x2fd450241779432) (w 0x2ae20ecc48b0192 0x3a421d7c61d14e6 0x2c844d1451f8cc6 0x1c844ef455d8192)) (q (w 0x157435c899b0b1b 0x208e58989208abb 0x2792431c3f91a01 0x280a562c9fd0d86) (w 0x1c6e4d189ef0e36 0x163256bc4770a35 0x29cc513458d8d72 0x30362ae80c917eb))) (q (q (w 0x19143dc8a351e51 0x1a5478a8a27065a 0x2d5c66cc69d0d3e 0x15741938c0d13ee) (w 0x303606489a31242 0x339e33486611d21 0x280a6c9c25f199d 0x268c6068db18e32)) (q (w 0x266c38f8c0d8192 0x3a42606cc0d0d72 0xebc65c4e8b9d56 0x1cec51a8f2713ee) (w 0x7fc17b8a5b0f72 0x3a2c1d383ef127e 0x1a7c34a8afb0cfe 0x1b1c4ba86c313fa)))) (q (q (q (w 0x122c0648a05181a 0x32e638b8a02875f 0x3cea78fc9ef0192 0xebc78f4f2f8afa) (w 0x24fa1d7c0c913ca 0x182c79385c315b2 0x240256cc69d0d2a 0x1a547a04f1f87e2)) (q (w 0x1c744ef4f278d3a 0x19fc57d4f338d72 0x3cfe33286ea9e77 0x3ccc1d74f418af6) (w 0x17440f88274875f 0x3d0e33584c09e67 0x3d260648bf51405 0x289c7a5c65f0981))) (q (q (w 0x1ae44f38f599e82 0x3cfe2ba8f3e9ec3 0x278c57d867f0981 0x3d9e35c86b718b6) (w 0x20ea7a4cf611e91 0x2b6448083a714d6 0x1a7c34a8b331d16 0x1b1c4ba8afb0cfe)) (q (w 0x279406486c313fa 0xc9c50189f716ae 0xcba535cf490192 0xe9c06b85c3146e) (w 0x289c37788f90c8a 0x1a7434f86951666 0x3d9c103860f0aea 0x1ae44f386b913c2))))) (q (q (q (q (w 0x30347a481d914d6 0x150c59a4a6b875e 0x140463c4ad98ade 0x52a63cc56f0b66) (w 0x2040b7816707ae 0x31e42868c77014a 0x3cca040c56f039a 0x3cc1b3823b0bc6)) (q (w 0x14ac02686170232 0x27f456c8c791386 0x3cce36389750d86 0x1cec7998c7714a5) (w 0xcbc3dd87b90ee6 0x20448080d7079a 0x19fc2c78e91189a 0x1a5457d8b690e02))) (q (q (w 0x10a436189fd0d3e 0x279406486c712ea 0xebc0ec8a6b0192 0x1c445354081981a) (w 0xbac5d540818102 0x29641968279127e 0x1a7c34a87bd0f36 0x2eac41d8f269757)) (q (w 0x2eae064804d0c22 0x3a445d58ad91385 0x35c48081cd1e76 0x1b1c4fe89751e56) (w 0x2d5c4f280c90d86 0x29ac064832713ee 0xebc0ec8c0d0102 0x2792040ca6b0e22)))) (q (q (q (w 0x208a1d7c9750d8e 0x39da040c0c90102 0x383c1b348238af6 0x2eae39189a294d7) (w 0x26142198a6b1649 0x29ae1df83a911f2 0x2c9632f86650981 0x198c2604c0d9572)) (q (w 0x184c30389be9e4f 0x3cce21983669e57 0x29aa264c4c90931 0x316c4f189e704b6) (w 0x344a535c6b90d6e 0x1b1c4ba8f4984b6 0x3d8604080c913ca 0x2047b08f4918b5))) (q (q (w 0x15762ae8f4983b2 0x2b1435b86b913c5 0x1576064855d158b 0x39627b0c65f0ba5) (w 0x3a42716ce2d0076 0x19ac3ae4f678cd6 0xc2456882211d22 0x10cc63881df0862)) (q (w 0xea4480893f131a 0x22dc1d383bf077a 0x29ac4cd475d9406 0xecc4774a6b8d72) (w 0xea44c74f6b92f6 0x2d8c2808e769edb 0x1fc403822100ae 0x30c421881cb0612))))))) (q (q (q (q (q (q (w 0xea448289431322 0x22fc4d383bf077a 0x1d763ae89a296c7 0x3dac1df83a911d9) (w 0x2d8c535875c9863 0x324245810b0dc6 0x1d725b1c55d0102 0x29aa3aec9a30782)) (q (w 0x29ae35c899b0782 0x25ea7b5cf6d1349 0xc9c7b58d230782 0x303c535875c9a47) (w 0x324245810b16c6 0x2ef4502475d8102 0x32478a89a296c7 0x2d8c040810b14d6))) (q (q (w 0x2b1424580c90eba 0x18c25a475d8192 0x17c430489c30a86 0xcb43dc8a350b86) (w 0x19ac4fb893f041a 0x29cc05284d709b2 0x163c33f86831d22 0x1a7c34a87010dfe)) (q (w 0x289c32288b70d3a 0x136428f8a2e94d7 0x140c3f784b50396 0x289c2a1862500c6) (w 0x30fc21c85710dde 0x19fc2f74b63916e 0x19bc26b85ae977b 0x28ba607c3f91432)))) (q (q (q (w 0x17bc37d8c0f1ece 0x2d8c72d8e65177a 0x289c3778a6b0872 0x20412d83270ae2) (w 0x1d7406488b70aba 0x1c7c4cd408183b2 0x2042aec6b903b3 0x268c0648db08103)) (q (w 0x146a3aec0810192 0x1c544f34a6b819a 0x1ae4040899b0d72 0x13bc2f440818eba) (w 0x2041d7475d8bde 0x2b140408c5b0192 0x3245628f490192 0x10a45e18d348103))) (q (q (w 0xdfc4d183271c92 0x3240408387140a 0x2060648ac50916 0x235a064c66b0b01) (w 0x122e04088e30d7e 0x1bb22c0cb271199 0x231435fceab1e4e 0x122a593c3a7077a)) (q (w 0x33cc502448b9492 0x1c644704b638916 0x4da78ac081181f 0x1840524f498386) (w 0x3d260308f489ecf 0xd8413081050149 0x3dae7268c3f06be 0x23627b6c055026d))))) (q (q (q (q (w 0x3dce52480810e46 0x2047baca491199 0x3de638b89a49eef 0x23727b9cf731eed) (w 0x29247bbc8d70d86 0x3e162a28aa49eff 0x2e82602c6211809 0x28d460288d10c22)) (q (w 0x1a54593832d0f72 0x31bc040869d0d3e 0x230c7018f8511b6 0x292478a8bad0102) (w 0x3dfc0408f751ee6 0x94c58e4b278102 0x393461f8b28963b 0x2046968f7e98df))) (q (q (w 0x97c2f64b27964e 0x3dce33385d29e2b 0x1c8c4f78bf51b61 0x29cc60f8e909eff) (w 0x1c8c66c89ee9f0b 0x3dfc5ab89f706fa 0x268c6d883271242 0x15fc6dc4cd9964e)) (q (w 0xc242108ad09b73 0x144c09b44219b7a 0x28bc26c8db89b7b 0x2ef4745835f1d22) (w 0x15c43f74f7f9cb6 0x74404d83271efe 0x31bc02f825b0842 0x22dc04088df158a)))) (q (q (q (w 0x27bc04088df0a8e 0x268c66c8db10e46 0x235a593cb63164e 0x20466cc8c90d8e) (w 0x1b3c2f18d6a9eff 0x3e266258f649f0f 0x367c3c98ae31741 0x3e1c5528f6f040e)) (q (w 0x390c7b2869d0d2a 0x1c6479e4ba18476 0x185c17e8ba11e7b 0x38042a68f891e9a) (w 0x2e867218f471efe 0xe9c7c3ceab0981 0x170c3228f5e9f17 0x3e2c19687b9146a))) (q (q (w 0x1a545528f6f040e 0x185c7b2869d0d3e 0x3e2e30d85ec9edf 0x396c5de8f6f1e79) (w 0x3d1c7008f891e9a 0x15345d08e431eca 0x3c9c49c4ba19efe 0x3d1e1f186ec9e7b)) (q (w 0x2e865938ba116c5 0x33627a6c1c30149 0x2c9c31180811512 0xebc5938f651742) (w 0x3e0c3684b27964e 0x2042458cd90852 0x29240408f771492 0x6f4052448b964e)))))) (q (q (q (q (q (w 0x8bc2e94ba1839e 0x3b2c5684cd988fe 0x4dc02a8f6a9edf 0x10a47b5cf6f01ce) (w 0x96c44d828e9edf 0x2f147a08f849eef 0x3b1467e845907b2 0x2d8c45b84291e76)) (q (w 0xae27bfc48b164e 0x2b427c1c65700ee 0x3dfc1d74f85804e 0x2e847b74f7f8916) (w 0x20446f8b6316d2 0x3dbe2458b27116e 0x13e42e18ae50d25 0x151c4e189ef0c12))) (q (q (w 0x3dbc34e86950a96 0x24fc1758653041a 0x2bec67e84590cea 0x2e847bf89f70852) (w 0x20446f8b6316d2 0xebc2458b27116e 0x122c67943af8916 0x2047b588de95cb)) (q (w 0x279436389750852 0x2c9c2458ae5140a 0x33ce12d889a96c7 0x280c2a3871713dd) (w 0x122c04088df075e 0x2da45d043af96c6 0x2c9c5728a05075e 0x20424588df116e)))) (q (q (q (w 0x27a21d7c48b158a 0x122e1d786b90d6a 0x1ae44cd858d075d 0xcc6f8458d875e) (w 0x39bc7a18ef08d6b 0x23e449b89850af2 0xefc1de83a90d72 0x3d642c643a9875e)) (q (w 0x183c1038a38930b 0x289c322898513c2 0x1ae434e869f0d2a 0x16341d483af070a) (w 0x279c38a83ae8753 0x266c1d483af0d72 0x27c21d4c3af0d72 0x16422c6c7150e42))) (q (q (w 0xfbc22c830f0132 0x1c0463b8ec51742 0x20462d88d70852 0x2da41d7826b0d72) (w 0x279a34ac48b0752 0x1ae434a89df0e26 0x163c63c4695875e 0x10a42a38b690e02)) (q (w 0x235c79d84c103a6 0x2041d786b90d2a 0xeba1d4c3a90916 0xeba1d4c3a918b6) (w 0xeba1d4c3a91626 0x2db4637455d8aba 0x235c2ae86958852 0x122c1d786b90102))))) (q (q (q (q (w 0x2b141d78c5b0752 0x257a040c3af0d92 0xcea1d4c0811d82 0xebe570833d1f0a) (w 0x122e10a822515a1 0xd9a2aec1c315dd 0x2122217c261085e 0x8c456840df81be)) (q (w 0x394568469d843a 0x1ae00f806a930b 0x2b9604c8187025a 0x2cc44a383ab124d) (w 0x2c9e754832c9627 0x3402598c4e71985 0x3a4c5934b6387c6 0x1576093855c964f))) (q (q (w 0x212262dc1ab1311 0x31e610e8c778462 0x992661cae5067d 0x33f61b3839d05be) (w 0xe726f8c3bf11cd 0x3d9a0f6c36703da 0x30f42914367806e 0x3aa61de8eda9d27)) (q (w 0x3b0601880350a4d 0x26920f6c1ed19f9 0x3a3a67ec99d0e26 0x15344804e8f85be) (w 0x6de0db8f4c9d8b 0x3b6e35486ad12b9 0x3cee10a8225156d 0x3d36394878b0495)))) (q (q (q (w 0x3d9e10a822510ad 0x2f627b5c2570511 0x2f644f5486190c2 0xc240524f6f8c52) (w 0x3dfe10982890602 0x2bba265c4cb1bf5 0x3e1609981310172 0x34f62da85f91a79)) (q (w 0x2c9e593831b1bd1 0x30326f4c21d0011 0x11fc6f44c0d8c3a 0x3e263598b649bd3) (w 0x3e3633586631331 0x3e3e241852d0a41 0x1acc35186a11471 0x2c7423c84b09473))) (q (q (w 0x39c56844798c56 0x22dc23c89f6963b 0x11d431584b088f3 0x2c327c9c0651f23) (w 0x2c3612d861f1bda 0x3d1a7cac0e7156d 0xe450b4f979696 0x3e660748133067e)) (q (w 0x16401b80e91c39 0x8341954e1d9f32 0x3e6e73187b29f33 0x20027cec6d31409) (w 0x22a7cfc231043a 0x172c3764fa189c2 0x179c0f48d389f47 0x3c0c2434d398bda)))))))))) (q (q (q (q (q (q (w 0xdc41c589749e07 0x258c1bc89a29f4b 0x942404fa59f4a 0xc4019834e804b) (w 0x874118881e869f 0x3ea634e83409f4f 0x322a7d5c0990115 0x39467f4fad848a)) (q (w 0x51e0c6814699ff 0xc9c3588edb1405 0x3ebe3138ab8831b 0x51e1ce81470745) (w 0x378a7a1cf430de5 0xa942604de38d66 0xf84004839d1e5e 0x197c7be4f2f83be))) (q (q (w 0x171434c85c89efb 0x1c34387899c8b8b 0x3a5e1808e968b93 0xcf27d8c2550bd9) (w 0x173a7d9cae1130a 0x20fc7094fb58cbe 0x17dc2da873713a2 0x175c2474e138906)) (q (w 0x3ee61228e8c9f6f 0x250a7d8c6231f61 0x269a7ddc9051eaa 0x17244f98fbd8e46) (w 0x3efe5368b788b93 0x1dc2706c52b1c19 0x18a47da4fc18eca 0x3f0e5a188ee9f6b)))) (q (q (q (w 0x1d3271ac2151c69 0x34c4485400d801a 0xe241c588de9f8b 0x3f2618e898c9f8f) (w 0x241c11582191001 0x8541128ac29f97 0x3f2e7e58fcd843e 0x20627cfc2271f3d)) (q (w 0x24827e7c8e5044a 0x4141b34fd18916 0x15445308131026e 0x8ac10c8ad09fa7) (w 0x290c5f08cbe9fab 0x3f5e12d875c97c3 0x336a7ecc05f026d 0x1d410780430036))) (q (q (w 0x83e192885e8037 0x9da189c29f0625 0x11842e04cdb809a 0x3f449b446188ba) (w 0x1dbc3ca8cd29fb7 0x3f7604c810899a7 0x2d0a604c22b1811 0x199449a4b438af2)) (q (w 0x3f8632f89169fbf 0x2f823c6c78d0495 0x2f8624188111842 0x3caa7f1c31b065d) (w 0x308e2f88a0d1846 0x9216fc2df1399 0xf9c775402589ba 0x3bae1f58ae0939b))))) (q (q (q (q (w 0x21aa764c26b1d91 0x204439486b8102 0x36ae0e78daa90e7 0x2eca7f2c5390669) (w 0xd45984bb38d86 0x3f166998fc49663 0x3ab2064c3f90191 0xafc72d4ead8d5e)) (q (w 0x39a60408e68857f 0x3b72771c2071dc5 0x1c7bf43ad875a 0x3dfe2fc8fac9dbb) (w 0x2dfa7d6c3711f71 0x2045344b7f8102 0x2a660408a9894d3 0x356231dc6df0c75))) (q (q (w 0xdf476c46df8d86 0x3b563598ed49ab3 0x32572c19115c9 0x3ec0d0400d8152) (w 0x37262fc8dc88343 0x330a76cc6c31f1d 0x11a400d4cc38322 0x384e3618e128037)) (q (w 0x3dca1a7c34f16bd 0x1b147bf4b5f8436 0x18ee324863a9ee7 0x32324c6b31ab1) (w 0x14c40d0400d805e 0x68635b8dc8805f 0x239a00dc0d50035 0x256a6acc3e507c6)))) (q (q (q (w 0x372649088df1f66 0xd601a80330bb9 0x3dfe0728231067d 0x41a6d9cdb30a4d) (w 0x54c2244f8f830a 0x3ece59286ea82a7 0x3db27dcc5530b91 0x3347984f6d81ce)) (q (w 0x3f9e01281669e63 0x3fa665d8a4118b9 0x21aa7f5c0e715ad 0x2eca7f6c23b147a) (w 0x4342924fef8476 0x15662ac8520821b 0x3fc629d853513bd 0x21225e8c3dd17a1))) (q (q (w 0x3ac0b74ff381de 0x3fde07e89e69feb 0x38ea7fcc0d714d1 0x3f468d4e3b8886) (w 0x17f42ff89129ff7 0x120c6c0876a9ffb 0x40062dd85d89fff 0x277c4b78e6113d9)) (q (w 0x14c44dd5003937a 0x40167f889bd1fe2 0x59a803c0ef10ad 0x72c57750098166) (w 0x19743268808a017 0x19760778ad08c9b 0xcaa404c72312dd 0x7a47254bdb97b6)))))) (q (q (q (q (q (w 0xcec19e8e4d199e 0x403e06b8bdaa01b 0x39e61798e79192d 0x23e44758e6111fd) (w 0x3e261038f88a023 0x404e103861119c6 0xe8a73cc3ab1cf1 0x2a7c77743a38c7e)) (q (w 0x18a46b04eef87be 0x39e60268e78a02b 0x278a80bc2170fcd 0x2c0a80cc8ff075a) (w 0x7c55f501b8c4e 0x12c425680bd00ce 0x19e2a4862708ea 0x3f82256c81b0a41))) (q (q (w 0x94c5684abf8cca 0x407607e89e49fc3 0xd4c124824717cd 0xc421501f86a2) (w 0x408e105832aa043 0x2a1e18b8a871495 0x4096191829716b5 0x250c49f859f120d)) (q (w 0xdcc71d8974a04f 0x19043a75029871a 0x40ae3b1849c8e9f 0x3b1a673cce7127d) (w 0x63c2c8502d81fa 0x27c2818c88d205f 0x32d22bbc9030aee 0x9c20f9c1f3047e)))) (q (q (q (w 0x1a1265ac60b0406 0x1302171c64105c6 0x3aac37690338c7a 0x25ba81bc6ff206b) (w 0x14a81cc987080a 0x20cc5bf405380e6 0x173281dc20d1067 0x246a81ec4d90cca)) (q (w 0x7fc4f5903f9b42 0x19ac3755041841a 0x38c419d50438aea 0x411e219835ea08b) (w 0x2e3e5c78d4d1981 0x1122660c83b0b89 0x153c36947db8fb6 0x2a1e36d8a869a9b))) (q (q (w 0x25827fdc6c71ff5 0x3d2a824c315062e 0x10cc81b504b9e7e 0x1bfa827c3e5209b) (w 0x41460528c3f0d06 0x78c13b8243191d 0x414e33a8f7283c7 0x174a54cc0fd1531)) (q (w 0x291c78450559b6e 0xef447450578d9a 0x37c449350598786 0x2a843804df1a0b2) (w 0x40b451950598866 0x160c33a8d70a05b 0x100c70d86ff20b7 0x417e3c28daea0bb))))) (q (q (w 0x41866bf871913e1 0x83473850639b62 0x419e2418ffaa0cb 0x41a64a9894d12b2) (w 0x27da835c72320c5 0x3b44106906d94e6 0x1acc836506f944e 0x30b43e08a1b20de)) (w 0x26344ad89e5080a 0x2d145138b39074e 0x1b8c78e8975151a 0xb39829a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(6,23576857594766550171230217),(13,2353017036080757964170407656497157),(18,125357748953229),(23,35666890738825816294236168),(26,13208400238713586335751),(39,9740061028098951421956),(40,9740205143287027277828),(41,12961433406298478186682942738137161732),(43,62870636635070970534658181),(51,9187509983536232071320),(52,900803498022609028),(53,900812295524974729),(54,900812294652502148),(55,900812294652559497),(61,212522434585259103273066868442397856799337966311882756),(64,974901),(68,465518653890705178656339263620),(74,14942214005766452543494),(81,103366643687583),(82,95668115996806),(88,1062181872851422762905601449992),(100,139101979648157),(101,15975105562108967944211),(110,163418362088262686699541282820),(111,9297888682611179692156),(131,10604445847),(132,12215107735),(134,846786653429897548216701984777),(145,977381735594664085),(146,53198971810228306418278551),(163,103366643761308),(169,6490532024114205700642424009957389),(178,56826376431345803499569292),(187,631417430230437543553942134918),(188,16711630906),(192,126940679326662691903455254),(197,869299194237894807),(198,138555109056565),(208,299614134304675812642107269161),(213,837725059920863261),(217,1947304459941199242945950717706246),(219,783714856385847430),(236,12885893206),(237,1008911880453062808),(239,102815948365981),(241,221502997050022458877900482694169319042982900651851780),(243,124825206662251983023669283),(246,69520245237368733740368022),(249,15237474508084322050083),(253,257522661737771761182796259363),(263,124826092412252981700288531),(278,125907034874029),(282,1026919682631073957),(284,869298094726373530),(293,10846928735012546469922),(294,10847144907794660253730),(295,10847144912193109418018),(305,819750800968704165),(306,1035923583082487970),(307,1035927981531660455),(308,1035927981531652258),(328,8560081978854747472005),(337,1058441031329284259),(343,128655344099495),(351,130855911088294),(354,138549740183592),(362,124825649438156246720266278),(367,100067035119783),(369,16040902827),(385,2040009),(392,70124781871093701105991844),(393,58035339221018021035573392),(399,14499438109751106387972),(400,93696104703966974746763283),(405,11363464596172608667668),(410,1116958684795838537),(423,3456755716564354659121853792878012351750733828),(427,8486529193584326156325),(434,855784545655709849),(435,905319193217540233),(465,1067482316921069722),(468,17047126135),(470,26296534919090384597655577),(471,1116996073828982904),(482,869299194237894814),(523,118479416146543790589607942),(524,105564659392553),(525,2555776748051376657561661292544006),(527,869299743993495686),(528,74959784150756118559260792),(535,1040434330542137494),(536,6899906537417474179206),(543,76773873933023404207931555),(544,1008898681950707761),(560,13134604257418583777347),(566,1459208065542299652),(567,1459221259950268420),(572,5030572432558413719957629421158500),(578,179226167279687),(579,179227241021511),(580,179227241136199),(581,1116992224732946552),(582,128106528039079),(583,1884359),(598,15938518356124035113030),(606,14942340130748496445506),(608,1917132),(612,812120101274010199155186147398),(613,32945885226412326380421124),(616,126941195970631135958433804),(620,16980222149),(630,114912656949392),(631,15637995689),(632,869298092914172041),(633,8744810645412660945059),(637,257520847316024669460018413585),(638,12396644407632368042000),(642,123159329734856),(643,1004400035360940166),(655,9335169524310440517752),(684,103367511427536988922372166),(686,977381735259152537),(687,15237560095721850101786),(694,262472305979671133941301526556),(699,9298154421375527026716),(704,9298023787845046935576),(708,8032096675049588280127517135863814),(709,14462814860124271362078),(710,138553498476609),(712,15034212510),(713,17047478430),(719,1148554805519777849),(722,107900983327660189825122374),(724,125907840114851),(738,13134568226422339960868),(739,107598235323386771469148165),(740,17047486656),(797,15495746963707577983021),(803,13134604256868827963428),(804,32644797613773472336879657),(806,123315045777652445849600045),(814,1116992224263053432),(822,138554371768492),(825,11363739317399145652249),(830,13503584176538450182190),(834,131407344877742),(835,139654017663150),(842,1148524020133863577),(846,1117018613817319544),(851,12655015938598263078962),(858,252563344060155608334577418256),(862,1139547060871864440),(863,16980082861),(874,136904701575337),(876,136904768561305),(879,15237474524030059487254),(909,1135043460573167736),(914,14351864145614343290884),(915,224496517633718386492145986908729745885438107503951876),(916,14499438098204019703812),(917,14647012050793696116740),(918,1582191373794258791636246970105860),(919,693275741697817797491660365832),(920,14610172612439680614406),(921,15089733908562725355524),(922,15089787958356128956422),(923,15385134061507276718130),(924,765084727195193116863389728804),(925,3481897),(926,3514653),(927,14351918195407746891782),(928,3547417),(929,15237542081323072151574),(932,3252489),(933,3318025),(934,1582216129874555527191914881269764),(935,131403183644839),(937,15384809751750262292499),(938,14462598659850004201478),(939,15827531609519291531283),(940,14794640053176776130566),(941,15237235799160585879571),(942,130857387237542),(943,15033958525),(944,128452426897000134244384806),(945,3481929),(946,3481959),(947,3481969),(948,797232802361991302),(951,3449113),(953,3514649),(954,693275741144415467583658205204),(957,16980344941),(958,3547421),(959,3514697),(960,732891937874158013240905506821),(962,3514711),(963,3416379),(964,3186983),(966,14646958014196714102818),(970,3449129),(971,2531625),(973,3547433),(974,3219755),(977,3350827),(978,3416365),(980,3481901),(982,3547437),(983,3449161),(984,2662665),(986,2531609),(987,1044961021121560709),(990,3547445),(991,19607897928538539447156311339269521416),(993,3449143),(996,3547447),(997,3383611),(998,14499618272979467206722),(1001,3547451),(1003,311984466277949303550063656966),(1004,401132468977764085492573405188),(1005,124521757776292553240739872),(1008,3547457),(1009,3252551),(1011,13355991172),(1012,3252549),(1015,631417430230437543553942159494),(1018,19275996696640531701773554442528407620),(1019,10872717391),(1020,15705145479),(1021,109962035494984),(1023,1076457628526428294),(1024,92369849450536),(1025,14610298737421724516418),(1026,732891937394506636878170759173),(1027,139648849444990),(1028,123157516656694),(1029,125355198283876),(1032,3383639),(1034,3449175),(1036,89070911914012),(1039,126454709911654),(1040,138555109671036),(1041,1144053409278304382),(1042,10872717398),(1045,3514721),(1046,100066430844982),(1049,2454438988526135712069999804194852),(1050,3449189),(1051,107901241636127014692552764),(1054,287233222680575848485231108116),(1056,3449191),(1057,89070643478552),(1060,138549337817212),(1061,14462814868371346866222),(1062,7969714099905477402633),(1065,3023149),(1067,123156175028320),(1068,31132238197548901095252000),(1071,15237560108917600305202),(1072,21103969179246096906742424397308043314),(1073,1139536614571483293),(1074,77078356111406828315222185),(1077,11437260579666835972134),(1081,11437260579666835972118),(1082,8412471988114417819676),(1084,3416445),(1085,6715335505642343530632),(1087,869292046472691846),(1089,3383679),(1090,14647012061241271173124),(1094,1148520721598988442),(1101,58337423101966889293914246),(1104,1008916277895307353),(1108,109961364316249),(1130,140203705983159),(1147,128656551936028),(1163,128656552034344),(1178,128656552067116),(1192,128656552132660),(1205,1139539363417735222),(1214,869298093518225553),(1215,127005875314838),(1217,299612925305010656780795355165),(1218,9150400301163202388088),(1222,12483231802),(1228,128656552230976),(1254,869294245496037524),(1256,2474746160557239868493734651248662),(1258,139103321989301),(1260,16711680125),(1262,1040432130646376611),(1284,864791196094103609),(1285,1116998272919068729),(1286,126459139006569),(1287,123155503849561),(1288,123158725075033),(1289,13208337187768711438383),(1290,12618009843414642122777),(1291,99517145063558),(1292,1013405584475791494),(1293,3416373),(1294,3088693),(1295,124828638062902165383823382),(1296,762606125446910048283285200916),(1297,3449141),(1298,139104060186805),(1299,16980476129),(1300,2150158270771006118228631549427716),(1301,864796144299327633),(1302,1693439229918904348),(1303,77076068507949713904205980),(1304,11363649242107258019859),(1305,93091568025198314727579668),(1306,3481957),(1307,2924853),(1308,304565894498710806495960145956),(1309,25942680003081725013854013281011702741382419578886),(1310,3383607),(1311,215421214094099937019488895001),(1312,2548021),(1313,3383655),(1314,2941285),(1315,3088695),(1316,2039961),(1317,11363757331797856657428),(1318,20771662175345689523722683625402441748),(1319,762606126775075623240781414441),(1320,93393984208784476141715512),(1321,1013416030708703366),(1322,77076142236374265314386054),(1323,762606126775075623240781414445),(1324,93091900251239226087456813),(1325,762606125262424593148619890729),(1326,7261870194180952373614738944606230),(1327,84630747841657307924733974),(1328,1013405584475758726),(1329,12148048025),(1330,1031417234474451076),(1331,140202632290487),(1332,287220829678273771193210421268),(1333,120960776175637),(1334,125906229436550),(1335,886400735498763035597200613417),(1336,108203177889075699699343401),(1337,1139547061073256568),(1338,139104060145821),(1339,1139536612423999645),(1340,113945612425733335698423846),(1341,13134626772667739963428),(1342,1071983720276500646),(1343,129757741818020),(1344,129757741351045),(1345,139101174407316),(1346,139101174407321),(1347,309520677413109710588884721684),(1348,16712007833),(1349,16711999717),(1350,16980082845),(1351,729666711377092697),(1352,127558718529700),(1353,100616656674968),(1354,140200484528279),(1355,2150158270771006118235229424582662),(1356,217903743338447538825491324948),(1357,2039957),(1358,1044931881915932808),(1359,139102785077397),(1360,14966554779),(1361,89767095790219430734381078),(1362,136904701681880),(1363,905323041172668552),(1364,8302025743848535761049),(1365,8301940162807540662408),(1366,990910678432129177),(1367,139102986444981),(1368,129757741654185),(1369,102265454100538),(1370,255046175978761042409321431052),(1371,105563988983872),(1372,129757943210185),(1373,16711753897),(1374,1071984270166646947),(1375,1139541013221933096),(1376,125907571646628),(1377,94568872706092),(1378,16644882551),(1379,125732749883475806565105720),(1380,98966919217204),(1381,7121258459103539544200),(1382,136349642924056),(1383,2531629),(1384,136350314561656),(1385,136902687924377),(1386,1062955073498193984),(1387,990910678767403141),(1388,123708817088672),(1389,139103590424749),(1390,1135009364772757533),(1391,1148524020469555354),(1392,103366241099939),(1393,3416421),(1394,60453338393663073563123860),(1395,9334921796641772249222),(1396,8560158545546373832840),(1397,869295345141858454),(1398,100616656674966),(1399,100616119697552),(1400,105015240040582),(1401,36573843362459620370456612),(1402,869295345141883030),(1403,106115020202153),(1404,93393799678285097522987044),(1405,140203706032311),(1406,9187491964736656031880),(1407,13134626775416653520932),(1408,11363739315200122454036),(1409,16712007881),(1410,91820294979716),(1411,140200686051478),(1412,99517144924294),(1413,3088681),(1414,1040457420286271624),(1415,140200014766230),(1416,557139516568430222437820596368),(1417,837768498280669245),(1418,846776247359135892),(1419,139102986444973),(1420,139103321989293),(1421,16711753881),(1422,1116981778298609784),(1423,881488572200419183259267137589),(1424,136354475212865),(1425,1135012670756855861),(1426,16980484325),(1427,65969186560206413511435385841876443142),(1428,7010586999660439797894),(1429,106115422937238),(1430,1148524020670529670),(1431,9408708775684785438854),(1432,3763460089245669244944),(1433,16980123805),(1434,8302025743848334500000),(1435,91270472294443),(1436,42041865961407699690879733369709895705),(1437,139103321890973),(1438,1031445275444060308),(1439,7416311779893550694536),(1440,140200283398294),(1441,139103321940125),(1442,16980074653),(1443,93469495549991),(1444,1148522920890466438),(1445,16980484269),(1446,139654017663153),(1447,846779546565206189),(1448,9335065917327674777753),(1449,1076487866035806344),(1450,725165861937872960),(1451,9150611980239077974053),(1452,107900909315477521983488036),(1453,94905362591999278646181930),(1454,58337570702943275355152518),(1455,1139536612960870563),(1456,13134644787066249322537),(1457,1139536614571597997),(1458,93091568047717962198982692),(1459,1134992876528148508),(1460,140203236270255),(1461,1134992876125298716),(1462,869299193029795985),(1463,138548935073820),(1464,1062976521021759651),(1465,8523265057397478129798),(1466,138555109138552),(1467,127558718136453),(1468,127008962584740),(1469,93091900048575593386975268),(1470,1139547610023493780),(1471,299612924825269210624536494116),(1472,17115595495868384975299036363312365576),(1473,855786744947376279),(1474,732891636823294734149783724068),(1475,1040457419816509606),(1476,255045572327589054522597621764),(1477,113643491624268672593748021),(1478,1143983578275848215),(1479,255046176052557030302132092969),(1480,99135496273106796059893768),(1481,93091568020694714965925929),(1482,11363757331797655191572),(1483,63145550647122476612680803369643114532),(1484,12483518615),(1485,93696104717478324525719593),(1486,71334187369106840803901597),(1487,104465886945443),(1488,869290396399902854),(1489,930967483902603384839660445752),(1490,66498484090646673965162644),(1491,1062976521021759652),(1492,66497856892333821625868436),(1493,136352327729249),(1494,16711950489),(1495,693273021061321334668216442900),(1496,136904567357641),(1497,13208332683068834390054),(1498,2924841),(1499,17281748935912820717339926705188552712),(1500,2048741263435771121737145893683208),(1501,217899512208696292325005139988),(1502,1148547113099509926),(1503,125907840041101),(1504,125906699329705),(1505,127006345191593),(1506,1053944579265757355),(1507,93998447118591790729068600),(1508,71334187369105191335133341),(1509,136904701575369),(1510,14966800539),(1511,477902286077347973616089956496),(1512,12550840477),(1513,930967483902603385389416095785),(1514,7268809891495854506117),(1515,12617949337),(1516,13208440770560342548553),(1517,1785000614852978234564148115701768),(1518,16783288447400322568032357254172934152),(1519,93694961032856553415655449),(1520,1022593785159867004039736254537),(1521,93091568007183366327926804),(1522,11363649243207575085076),(1523,1582191373794443236556237485244420),(1524,93091900048576693099929636),(1525,2352908083452993533514966081126408),(1526,20771540461079818391499949978937630756),(1527,104465886994601),(1528,812120101421584147896101642248),(1529,1013420430231576724),(1530,1139547060536352888),(1531,1143983582705623129),(1532,1143983582705557529),(1533,93696104703966975753502742),(1534,93091568047717962198982676),(1535,19275590939496133135402816916963885064),(1536,2353026940205645760928668862193700),(1537,70729171052472615723876506),(1538,136904701649097),(1539,89464237146016167670128648),(1540,842272647731642501),(1541,19275023022122803769221660138811850760),(1542,139103724937417),(1543,138548666179608),(1544,74961665948353913049776276),(1545,14623272676791084159497565653166112776),(1546,1139516821348917417),(1547,92369782481033),(1548,31133308239327159978106948),(1549,2393581853172072248880866102132744),(1550,12138489076939867480134),(1551,1148547663124029610),(1552,12618253054838158581830),(1553,68915524019091294072545385),(1554,693273021577830176428195479560),(1555,7084369445961398165557),(1556,139654890193016),(1557,103367511445551387431854150),(1558,93694961032856553415680025),(1559,8560194570494699421841),(1560,864793393506000949),(1561,56826413396899792099238028),(1562,837765198806908986),(1563,1148545463831879849),(1564,7261394823392441142168785481310263),(1565,62870636635070971071570060),(1566,3088727),(1567,1148522920622030982),(1568,869292046204256390),(1569,93091568025197764837482537),(1570,1026913077574344741),(1571,819747499278802997),(1572,869299743725060230),(1573,16711999689),(1574,15705350341),(1575,126457259958377),(1576,762607638485752462089067536425),(1577,93393356740225405496377380),(1578,19275915448145364442792380209073258516),(1579,36573732681995178113146921),(1580,819738703185780789),(1581,1026922973514604573),(1582,11437445230550093045801),(1583,1026915276597567525),(1584,1013420430030217351),(1585,2231322579062277784232364159156265),(1586,140203505017022),(1587,855787295844057244),(1588,837755300986986549),(1589,930967483902603383740148817976),(1590,140203639267518),(1591,1148518521636069520),(1592,1058450378654703789),(1593,1058450378587480221),(1594,7969898756287098986644),(1595,9298190436981158461564),(1596,1135033012326801532),(1597,756688308402593845),(1598,1135043460841013357),(1599,930967483902603376592316465193),(1600,107598678076773038303895588),(1601,5030607103040427188398313966993544),(1602,732891939128536614101445804040),(1603,7121204412059384684677),(1604,1148524020133920928),(1605,108203214782563847118823462),(1606,1612358492500041766),(1607,1764762774112797123438590556241924),(1608,12215083159),(1609,1148547113166889158),(1610,11437553315291949621286),(1611,732891031327367254858969456648),(1612,797232803100295327),(1613,837764099160416317),(1614,756688304644497463),(1615,13245293718063838445590),(1616,11474406286987721490454),(1617,1582191373794258791633498526580740),(1618,106179065807071620372715647736749119029252),(1619,12101501001654193168409),(1620,2190755283370137787889277928316969),(1621,99517144924293),(1622,103366241132707),(1623,2695465),(1624,742796666782169733297973993489),(1625,732891937394475107832152924165),(1626,89464237146013418689732646),(1627,89463204128345290686365721),(1628,138555109081185),(1629,11363649245956488470569),(1630,1121527164602753190),(1631,108203214751036998446268454),(1632,15938473325626191806500),(1633,60453338452211517986381972),(1634,1144042963783704774),(1635,1035928530884796566),(1636,255041944922841808748360679444),(1637,84930839253571485024460808),(1638,1008892082800304153),(1639,12282282136),(1640,131407546204334),(1641,69954335407304395606747253709308370952),(1642,881448370804924729788666847273),(1643,1139541013222031412),(1644,129757741424773),(1645,732891938021731965830582026265),(1646,13134568225872584024105),(1647,2941237),(1648,732882568219427143149739647001),(1649,93393356740225405496360968),(1650,10330573028832560971783),(1651,1117023015084687404),(1652,777463219122592087540249108499),(1653,12618577314011329257494),(1654,9297978751853001121845),(1655,1139539913710731452),(1656,6004182572265814688314935103266852),(1657,69822587350213336656715910),(1658,1062976521022054601),(1659,9924807708507631837218),(1660,12281438231),(1661,1135006622973657132),(1662,1135030264285569088),(1663,846776247359053957),(1664,1139536614571606189),(1665,15237560108917600051250),(1666,1139514621720789020),(1667,732891938021731961982089986073),(1668,107598678076773038303813667),(1669,59489240989732973237601372340115283993),(1670,732891937394493123879929782280),(1671,12396644407632099581968),(1672,138554170245244),(1673,140200686051494),(1674,93696104717478324525588505),(1675,732891939054749633958316810245),(1676,732891937394538163725098360867),(1677,15237542078024470020118),(1678,125906229436460),(1679,869298635421351964),(1680,8264992624863697272860),(1681,1135012671696379957),(1682,386269332112014665571836854288),(1683,9408708771837367287942),(1684,107598678072269438676475945),(1685,119686534117683002794442758),(1686,16711999657),(1687,1148544360092328098),(1688,9187343339902711832601),(1689,864791187838803993),(1690,1116991674909138969),(1691,8265010643660253265948),(1692,8560329690579020873893),(1693,106115020071060),(1694,13134644787066249257001),(1695,140203504681135),(1696,13245293721362440577094),(1697,11474406290286323621910),(1698,36573474423075646063558681),(1699,35062649252997782615466025),(1700,7261870194180952373618037546737705),(1701,309515537412151857676001026056),(1702,16711950537),(1703,2150175607069896720337866078683142),(1704,17114194087),(1705,257522661221276436268543451161),(1706,17047478433),(1707,16980385980),(1708,1139514622123278364),(1709,16783288479585856710620094892066676758),(1710,139103993372892),(1711,93392213042092835504160793),(1712,16712007905),(1713,125905692565638),(1714,12282282143),(1715,16980476101),(1716,10920801290145732263961),(1717,17114710240),(1718,1044961021121700003),(1719,126939609415521811590152224),(1720,2231322579063310946032723608133657),(1721,693275741697817783197606526996),(1722,1139536612759609513),(1723,89463204128343641418924057),(1724,17281749012667219031494766579553607688),(1725,777463219196379063835288641562),(1726,16980476053),(1727,2040033),(1728,15237542081323072151622),(1729,125906699329699),(1730,13023932792477925957702),(1731,16980476121),(1732,693275741144415474181533311001),(1733,1139516821147672728),(1734,96721112518173455911616544),(1735,881448370804924729788667109449),(1736,732891937394529156525843619848),(1737,127005875265688),(1738,9408708772936878891142),(1739,1040435979809480854),(1740,2393542236974530709961834781392904),(1741,99135717634043377827258376),(1742,1044943426788049029),(1743,89464237146016167670128678),(1744,16711983273),(1745,128452168759698135313883144),(1746,140200014782623),(1747,2150185509078721673959301611405318),(1748,59156893081821415007425472583243833380),(1749,7121204404911619604625),(1750,855784545655701656),(1751,103367511472571335861411862),(1752,138555109081153),(1753,846806301352297986226297430086),(1754,9408708769088655196294),(1755,15906676909),(1756,1139529466135158937),(1757,2109625641027444592700574591664150),(1758,972885832146034824),(1759,257522661221276436268543426585),(1760,8782501262124290380177451448999944),(1761,2039897),(1762,9408708775685926494342),(1763,140200014766233),(1764,9150431803264070909976),(1765,20106967047814817423504619951154987044),(1766,972877036053012616),(1767,139653010104416),(1768,1067482317055287450),(1769,103367511472574634463518793),(1770,12483272762),(1771,17047486585),(1772,1459221259950268425),(1773,140200686092471),(1774,869298093987963033),(1775,8449446548206787207213),(1776,869290396399935622),(1777,107598382910851808959569961),(1778,108312969625734),(1779,59156893081820205970776774724108591140),(1780,1031432628711235718),(1781,1032479775680781190503667769380),(1782,1040457419346722981),(1783,1135012669683114037),(1784,810742501396193341),(1785,70125076996477583451422852),(1786,139650862424128),(1787,972864940955304072),(1788,7969817686545936883848),(1789,22972247214591635689095172),(1790,89767206749940588617596984),(1791,139654889996384),(1792,864791195288018997),(1793,864783497632882741),(1794,59156893081821415007425472583042367508),(1795,972865490711134341),(1796,534850549461091679044652630148),(1797,127005875265686),(1798,693312008919003913056170483717),(1799,10403119255),(1800,8560194579840548241553),(1801,20273079950280167372304651842767740978),(1802,240188780772654427937049911321),(1803,13208400242012121243686),(1804,1071984270166532259),(1805,17114579007),(1806,118759403888793),(1807,864790090273464345),(1808,13134604257418516668452),(1809,1603350193733672996),(1810,869298094726373552),(1811,8264961099116549971993),(1812,819747494983802905),(1813,125356406186101),(1814,869297544702009501),(1815,139104060088493),(1816,1144013822497169534),(1817,125907571744937),(1818,815244452360814616),(1819,8560320671284265549957),(1820,103366241099909),(1821,1121496367135924249),(1822,1135006073687089211),(1823,819754099502686233),(1824,1121522766354907304),(1825,100066833391656),(1826,7121298999746523013254),(1827,140200014897321),(1828,1116992775226073113),(1829,99516675170438),(1830,1499271),(1831,815240603197677592),(1832,1603338098971156525),(1833,7379508369780556374041),(1834,1139540462862295197),(1835,102816619552937),(1836,106115422937254),(1837,1638599),(1838,127558852608166),(1839,139103993372860),(1840,3800421132487614603289),(1841,15237474524030059462678),(1842,1040457421292904614),(1843,7121289991998452113577),(1844,35061247111296446449762324),(1845,1040457421293019305),(1846,1117018613012013176),(1847,1139539913106366621),(1848,107598678076772488548261924),(1849,136903761068118),(1850,114912388489360),(1851,139653681873022),(1852,16782984223636575101623001793100513305),(1853,7969813182946242404488),(1854,7969813187894178947217),(1855,99135717674576323759620164),(1856,693275741660924309344107044884),(1857,139103993036973),(1858,810733705035423879),(1859,1058449279075852442),(1860,7969813179097481904264),(1861,1139547060871594104),(1862,89464310973526507952324644),(1863,126455314186407),(1864,136355146989688),(1865,13909376508015984435222),(1866,1067482317055295675),(1867,56826413392396192471875724),(1868,693273020434064477219409018897),(1869,693275741697817789794676293649),(1870,1031427680908894356),(1871,11400632832487955669028),(1872,1148524020469555370),(1873,2068969203979851894350259825983492),(1874,113943951975541531474165785),(1875,10367340416192292880404),(1876,90673421260580225223573545),(1877,16980222140),(1878,13134644787616005259300),(1879,125357748199465),(1880,13171245515396144726036),(1881,8707800064226497896588),(1882,138551351017593),(1883,136352327770232),(1884,864790092622274601),(1885,16644571261),(1886,139654620749944),(1887,17047224445),(1888,12618104422856315822087),(1889,544750442592055979787869225024),(1890,977366891315003420),(1891,93392766444406249623830548),(1892,1116992766971650089),(1893,127006345191587),(1894,9150449851755225620520),(1895,16712007879),(1896,93091568047718511887687716),(1897,3800484178484351377453),(1898,267426182052009765736313929769),(1899,107900909337997169589133348),(1900,12618036870511575359561),(1901,138550545686645),(1902,6383334649110935617672),(1903,20106967047813607907191011838309670937),(1904,732891939054745133107468615688),(1905,32644797613767974376046633),(1906,732891937394511141577309847560),(1907,12953493661),(1908,139104060186811),(1909,1139516820744904867),(1910,1582206226354241226135316910358532),(1911,139102785069237),(1912,1139540463197839517),(1913,93089501971846010809688084),(1914,16783288437495593327929696577313210376),(1915,104465886855320),(1916,100616388239512),(1917,16980025501),(1918,10604470301),(1919,123615100264523036400721926),(1920,1139516821349032106),(1921,252561531298705554139634515972),(1922,1139516821349032090),(1923,762606125114846136958980431892),(1924,93696215524046854884311065),(1925,99135717674576324699168836),(1926,15237474523479364001817),(1927,1878057676240756781),(1928,136904701190297),(1929,1139547057784029212),(1930,1044962120432017571),(1931,139103926198300),(1932,1135035763789889564),(1933,1134996177076527228),(1935,9335169500120177639452),(1936,16979828797),(1937,756693258285949060),(1938,1026932878649893001),(1939,139104127385773),(1940,107598678076771388835045412),(1941,125357748330601),(1942,129660541032841276372975624),(1943,7969849226587675009158),(1944,120960775135253),(1945,1148520721598955670),(1946,16980344893),(1947,100067101827116),(1948,990910679035838597),(1949,864790645600198720),(1950,9335119977567713230892),(1951,139103590686925),(1952,16980418765),(1953,1139539363350675629),(1954,1144053406190903422),(1955,139104060137645),(1956,7969898749689559416977),(1957,139104127590604),(1958,1338772745269375909803418336673796),(1959,127558718169252),(1960,1121515616441655392),(1961,1026915284315185189),(1962,16979959965),(1963,1121515065813286998),(1964,16980418785),(1965,12214788199),(1966,16980459741),(1967,16980476138),(1968,1139539913710534820),(1969,1062977070777999577),(1970,15436529783),(1971,1008905833676054624),(1972,123153289109600),(1973,6752301060730723270792),(1974,972865490711093381),(1975,59488003708314058966838066847687565385),(1976,1035937872303824921),(1977,13208364209366676987945),(1978,136902083084312),(1979,574474000815766656490729963654),(1980,138551350796352),(1981,1139539363417817152),(1982,1139541013222129728),(1983,125906229338245),(1984,105561103065152),(1985,90672277539926908315402269),(1986,972878135094853780),(1987,16980459708),(1988,93091014645395750912434217),(1989,1121523316177813670),(1990,1139541010738946112),(1991,10805772439),(1992,8449581673792694198408),(1993,8449581673792694198425),(1994,864780199165861952),(1995,16980074669),(1996,93091014622876103306747924),(1997,11400551756698472726550),(1998,139652473274488),(1999,125906229436456),(2000,1067447679351627908),(2001,1139538814198841509),(2002,1116998272918429737),(2003,1035953820524650598),(2004,9150616488240846372984),(2005,918828892655034500),(2006,10920936398135492943908),(2007,136905037226185),(2008,1121523314097201315),(2009,16980418780),(2010,9335174026812233949348),(2011,1630311),(2012,1144051209113960601),(2013,1144053402029096988),(2014,139650862661729),(2015,1040457421494329478),(2016,2941209),(2017,9335043398780720775196),(2018,9187343339895195615257),(2019,1116976274834137129),(2020,102262634897459),(2021,99516875636776),(2022,99517145063468),(2023,6678464537692284977180),(2024,1116992224464142376),(2025,68009493768694921906258054),(2026,1116992225001382008),(2027,130857387352233),(2028,7969754636150751002769),(2029,774649375430483991),(2030,12215050385),(2031,9335119983066949713964),(2032,9150409312211687211128),(2033,93091568025198314593091603),(2034,136345952133193),(2035,564567156213797136540489695380),(2036,31133566376635756515336233),(2037,990910678767444101),(2038,15237762740110479515701),(2039,13208620914545437368393),(2040,123151275597849),(2041,1135006622772535420),(2042,8117414157133615825029),(2043,1134975279509479447),(2044,2352913036724418733614780240830486),(2045,15237406969484752117785),(2046,109962437927015),(2047,84931392723451539549249609),(2048,108203214782565496453390406),(2049,69521499670006186899742745),(2050,123158724812825),(2051,1008905833206161504),(2052,66496823744058005491163273),(2053,1013410532278116502),(2054,103366375415960),(2055,1785000614852978234564148384178184),(2056,69519949945285684618297369),(2057,2048704128861775915107948880535560),(2058,136904567431337),(2059,1031433727417557124),(2060,569499569941668454443222695961),(2061,16711983305),(2062,1116958681976741911),(2063,3456776136164825906999493341162072378068566020),(2064,89070643503128),(2065,93089501971846010809516037),(2066,94905362591999278646140963),(2067,51989418621146989787971624),(2068,100059920670745),(2069,128452205653182433972502536),(2070,19275591006346104293335960376427356180),(2071,15034212507),(2072,9408848406516499669162),(2073,16040960204),(2074,16980500668),(2075,140204712640700),(2076,8264979114614571147327),(2077,2454438988526135712069999804194861),(2078,139103792046285),(2079,1121522216329805864),(2080,9187487407804002967589),(2081,139103322087597),(2082,1144017671593205886),(2083,140200283398310),(2084,102266795630643),(2085,139104127590625),(2086,1148557005818388663),(2087,1148557005751247005),(2088,9408879909721712230534),(2089,13208945173718607781929),(2090,125907236135076),(2091,164716274055689075976741813670809335906329),(2092,1148520721598873755),(2093,4848048047966142291586137914269721),(2094,5172271971592803125972180400529433),(2095,129661648049189520411271190),(2096,138555175993409),(2097,138546518949953),(2098,881448370804920226187361820717),(2099,124825391300854247319855129),(2100,1022607993063860274043172585497),(2101,16912416833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462495,get4 s2462495 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462495 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c76359820d1da1 0x41ac49f8b391641 0x14d42418ca09673 0x3d944ac80fd17be) (w 0x353436a894d12a6 0xbe451f4f658a8a 0x3d944aa81b112a6 0x3bec18e84051212)) (q (w 0x15147698f569ecb 0x36ba7abc9df13c2 0x1b544df89f50a6a 0x3c744f585451a9a) (w 0x1f043e38a1b0f0a 0x2047ab80fd185a 0x30b26d7c4050e46 0x3c743d98919147a))) (q (q (w 0x3ecc7b28daf123a 0x15fc5a2898d080a 0x20226d7d06b1672 0x25ca7b2c6291ac2) (w 0x25bc2a28e510daa 0x2d943dc8a350e46 0x3d944b886b3041a 0x242c4a28b45131a)) (q (w 0x2ce477d8f211b5e 0x1c8c49c4dafa0d6 0x3d963148d611e43 0x35845be8463163d) (w 0x3345718f2116fb 0x3f46168e690f82 0x3d9449d86b3126e 0x1bac4c68645080a)))) (q (q (q (w 0x241c493857f168a 0x2ce477d8daf1252 0xfdc1d74b39a0d6 0x36be5fa8b20875f) (w 0x1d342d98e0d1385 0x130c26b8ad9014e 0x163c7488a19014a 0x1bfc3808c650d06)) (q (w 0x53422484030812 0x38364e988b7116a 0x1a4c26284690e99 0x31923a6c6090b8a) (w 0x2b640bb8e910872 0x19f43a689c30a86 0x67c0d68735109e 0xa6414a8e0d0332))) (q (q (w 0x388415c82b513fa 0x28d43b387df05f2 0x1ee451187730f52 0x19144c68b650f76) (w 0x53437a8a27209e 0x15fc4e988b7116a 0x2c8410686b3077a 0xebc4ad8daf13ee)) (q (w 0x2ce4490893f1b62 0x6b62be84c0833f 0x11744d48e7f1361 0x41840cf43af88be) (w 0x3b5c728467d8e46 0x25544f686b3041a 0x34b46bf872313d6 0x1d346bf8f208e9b))))) (q (q (q (q (w 0x1d36827898d1b42 0x22427cabf0dd5 0xa4c5be80eb13ba 0x1c8c15a891f1236) (w 0x1ea451a82f91ca2 0x3d4c359832d0f72 0x1914427891d046a 0x24242bf83170dd6)) (q (w 0x2c4c3a68891120e 0x19f48278efb131a 0x1c020cfcb39033e 0x14a33ec6ff20b6) (w 0x14e15c853500ea 0x19c23a6cd7f11f5 0x1c8c830484f89be 0x26341d689e49363))) (q (q (w 0xa2a55fc97513bb 0x14c08b4b13842e 0x1dcc3d4840b081a 0x1eec3dc8c0b14d2) (w 0x27dc78e86b3041a 0xc5406b89e517ea 0x1bbc55f83df12b6 0x407451385710c8a)) (q (w 0x6941e1897513a6 0x24fc4808b2105f2 0x1d0a029d06b033e 0x45c70d876b0b06) (w 0x3f4295840b9532 0x326c51f440d81ae 0x3bbc3694b39931a 0x67c391874c96cb)))) (q (q (q (w 0x3f4205474d80a6 0x2df639189de8817 0x202479082f91672 0x3d5a5b2cd7f16ca) (w 0x254c39189df202a 0x417483487da97eb 0x25644ab85350b6a 0x3b4c4df47db929a)) (q (w 0x35c20585351ee2 0x1b542f886290fb6 0x1b1c17c81a50d9e 0x255406b840a8fb7) (w 0x1b1c0d2852b0a8a 0x1b3c31687da9817 0x1f6c3918c0a8fb7 0x18b449847db97ea))) (q (q (w 0x102c29585350d9e 0x3cdc49b892701ae 0x3ac23edc1a50fb6 0x25c45face51041a) (w 0x1b3c36a862912e6 0x1b542a288088dab 0x1f6c494894501ae 0x1d340d28b651be2)) (q (w 0x14e0cf906b00a6 0x10dc2c890350df9 0x1b561ef8d57206e 0x1b54484840d0da5) (w 0x246472182f91672 0x241c0d287191246 0x14c490890b11ca 0x392c5844053833e)))))) (q (q (q (q (q (w 0x22dc0858a93081b 0xa4c82c888c8e9b 0xcac3dc87a9056a 0x29cc4fb82f9041a) (w 0x289c377864507f6 0x24fc1e184430ae2 0x35c590895b1202 0x36c4480874d12b6)) (q (w 0x1d36029819f1242 0x10323edc72311f5 0x3ac4728440d9c9a 0x27ac4aa80d72082) (w 0x3c843ed872313da 0x35fc549840d1be2 0x67c0858d2d1b42 0x333a029c74d00a6))) (q (q (w 0x143419f419f9a5e 0x246a206cccf03d2 0x14c6bf87db8e46 0x35c51940538e9a) (w 0x16d42fb867c8e9b 0x2ce629889ee9013 0x2c84821851f144d 0x28ca28fc0531b62)) (q (w 0x1c40af4b219d8e 0x26c428f4b658ac2 0x326e33085ce9363 0x33226abc1df10ad) (w 0x18b48024daf81fa 0x25bc4ef86cf0816 0x23ec06b8ccd0102 0x23ec60589de9be3)))) (q (q (q (w 0x16b2605c545064e 0xd72706c167179a 0x1ecc0798a431fde 0x3b1e5fe8cc91c87) (w 0x112276bc4831f35 0x290c3ef85d90d1e 0x120c3d98a230806 0x3b1e5fe8ec70b6a)) (q (w 0xfd43698a9f0671 0x1c8c4aa4eef843e 0x289a777ceef1afe 0x37c2790d0431e4e) (w 0x3c84391896f1816 0x147c4d88eef1eaa 0xf8c8264c0b80a6 0x35c3598ec69be3))) (q (q (w 0x23ec4f589ed137a 0x2df43918ccd0102 0x17c46f8898d1862 0x34b46bf8abb0da2) (w 0x3d547778c0b1b42 0x147c4d880530886 0x147c79087da8a3f 0x13f228fc0531362)) (q (w 0x81c13c47db901e 0x5f60be88729363 0xd7a5beca8b1a5d 0x9f40624c0b83d2) (w 0x30fc0f4823704f6 0xfcc1b083631c9a 0x30c60b3816f1732 0x2c167268b0506c5))))) (q (q (q (q (w 0x3b4697ce4d1611 0x279459c88de9be3 0x307c2604b39941e 0x994154866d09c6) (w 0x2bba060c09b0182 0xa406081dd030a 0xfcc0b181610012 0xcfc7268ccf07ee)) (q (w 0x3b47738bd1067a 0x163467e40c19be2 0xe341c588c282c3 0x243c1c788cc82c7) (w 0x58438d416382c6 0x1424369871a8553 0x1636773857f0ae6 0x15cc2bf8ee702c1))) (q (q (w 0x2e640b341618b1a 0x1c6e38889a48b1b 0x5bc0a580231f55 0x28641544aef82d2) (w 0x37c411b8c0b0872 0x9424084d31862 0xf7472681611dce 0xa419e83f307ee)) (q (w 0x41a50cc0ed067e 0x30fc1b1850b1e92 0xcfc60581e90876 0x37945ccce4d01da) (w 0x3b419f8e4d1432 0x2aec5cc82369433 0xcfc014833d07e6 0x6da50cca1901da)))) (q (q (q (w 0x302c0c281070872 0x30c46f88237160a 0x2864012848109a6 0xfcc1ee8e4d02c2) (w 0x3b419f8029067a 0x3934076833f1bd2 0x383c587814a836f 0x35fc2a680c102ce)) (q (w 0x8dc011851b07ba 0x29b4584833d07e6 0xcfc7268161036e 0x383c0b340c181da) (w 0x59a50cc1bb161e 0x28640a581072016 0x163409645578aae 0x3042ab455d8aba))) (q (q (w 0x8dc00f80230aba 0x39345368b0907e6 0xf740db851b067e 0x3060768161067a) (w 0x3042a48bf30551 0x146c19e83f71dce 0x3060768161036e 0x333c2a3854d0551)) (q (w 0x6dc28d80c103d2 0x58419e833f07ee 0x2672060c0ed1dce 0x243a0b0c96f06ea) (w 0x6de4cf892d0406 0x3b72099ce890265 0x14fc5bf42a984a6 0x155e30683dd870e))))))) (q (q (q (q (q (q (w 0x32d22aec0eb156d 0x2d347eb458d85ee 0x286612d8065051e 0xad2582c709134d) (w 0x32c451d829505da 0x1b9c440877d0f5a 0xedc35786590db6 0x268a2b4c1a70ad2)) (q (w 0x267438d877d9afe 0x265c4c989a50ad2 0x243c4cf88cd113a 0x3a406686ef125a) (w 0x8640f080ed11de 0xcdc79d8ab7043a 0x25ea2b4c1f1004e 0x7ac0768569028e))) (q (q (w 0x14440138ab7066e 0x1bbc2b8899c8ad3 0x28ee388871d134a 0xccc41a86a51e51) (w 0x28ec54d89a2969b 0x1c444ec89a29477 0x2f625ccc9a51537 0x26625e8ce51148a)) (q (w 0x86c20c4c1f8cbe 0x38c4668ab7196e 0x2e12618c02703e2 0x32d67b9868b8d16) (w 0x266a67ec027156d 0x14dc4cd4de98a66 0x2a1a744c6cd1be3 0x333c5044a878b6a)))) (q (q (q (w 0x39444d04ec79512 0x267c7678fb11dbb 0x1ee451a892d042e 0x7c40f48ec70656) (w 0x33f410980cd074e 0x3b1e2b489491476 0x1b32635c53f18d5 0x286c4348df10c0e)) (q (w 0x33446683870656 0x267c35983a70102 0x2d244d34ee79292 0x140c55083a50e12) (w 0x3bbe44f85b30b5a 0x3bbc5308c371609 0x2bfc4d08e5d113e 0x38c4cf86eb0c8a))) (q (q (w 0x396a61bc5710a8e 0x3c5431e8a2f1432 0xfea50ccabd1d96 0x3b9c0718401186e) (w 0x31bc5824abd933a 0x12ce03284b30a06 0x12cc4ca853317c1 0x1bac50c89a1091e)) (q (w 0x151c20085711336 0x258c1c388cd01c6 0x20ec3de8b010656 0x7c44ce8abd1062) (w 0x28ec1d38081019a 0x267c0f5821303d2 0x15a44a48cfd042e 0x2e0a259cec71346))))) (q (q (q (q (w 0x12ca50ccf330866 0x12ce76389a30e3a 0x3b7255ec53d0d99 0x21a455e89a30c46) (w 0xcac3dc8a1b146a 0xe9c04080cd03e2 0x1acc109892d1476 0x252467e8217133e)) (q (w 0x233425985f10ad2 0xe1c2cf89a29707 0x23342b489491706 0x1c744d14b839bea) (w 0x2e0c6faca49186f 0x37a44ca4b83933a 0x28d457f89a10c4a 0x19145808af30f72))) (q (q (w 0x17c450c86eb12c6 0x1b4c4d18b050ae2 0x38c2a3840107f6 0x25244cf83a7019a) (w 0x286c4348e889433 0x1acc04083870656 0x2864466877d0be2 0x7ac4cf84b31706)) (q (w 0x33f410b81e90426 0x15a44a480cd03e2 0x3afa259ca3b074e 0x35f45cc477d8dea) (w 0x16fc51d8235057a 0x3c250cc4b30ad2 0x26543dc873b1862 0x2c06701901b0656)))) (q (q (q (w 0x86c2e58d7d0801 0x38c2a68ab70d9e 0x267c51d8569004e 0x28644cf8b011432) (w 0x252401380cd03e2 0x243c51d83a70ad2 0x185474445cb8966 0x286c43486ad0102)) (q (w 0x172c4d183850656 0x25240f884b3121e 0x28ec06683a70ad2 0x307c5134a19919a) (w 0x100438e8f41133a 0x28640718ab70436 0x15a42e589a3004e 0x1c4456a44019476))) (q (q (w 0x268c2008235057a 0x15a451d84b30b96 0x35c2bf88ee857b 0x12ce19287528803) (w 0x15a6496841919c1 0xcb22e5c4710981 0x1d4e18b820d0762 0x130233bc6772001)) (q (w 0x15fc72a4a199ec2 0x9146298b7a9477 0x2b560ff831506d6 0x2992580cd550b55) (w 0x2a3a532cb7916ee 0x2c16295851b08ee 0x1bfa5c1c2ad03dd 0x203a60fc39d05c6)))))) (q (q (q (q (q (w 0xbc454b480f8fd2 0x1a3c7b94c3185fe 0x34c4699890e98a7 0x1acc57c833299c3) (w 0x33f67e08bb295f3 0x16d42fc85a519b9 0x2ac0d945a58102 0x10047e1897a9a63)) (q (w 0xcb4195831701ae 0x336e3028cda9a67 0x1aec3078a5117c9 0x1fb424385249aab) (w 0xd5411e82450e52 0x3644338a3d1022 0x183c6aa86cd01a2 0x1ab407e85370d76))) (q (q (w 0x37a62858aa49afb 0x295a72ac59f1c05 0x20540c04a578d66 0x161e2c381390a4e) (w 0x46a40ac0d71d01 0x217a0d7c049035e 0x11fc28d4e5d8db6 0x120c6dd4ebf81d6)) (q (w 0x3b1e0ff82709b77 0x3b7633486611331 0xd8a773c2ff04ed 0x39544d343639842) (w 0x25ec1f288ee9843 0xcb4195831701ae 0x1348094eef874e 0x1ee451a8e509e2b)))) (q (q (q (w 0x3cce35987531e43 0x1e2412780f51cd1 0x37ec23680d10fca 0x27a23c4c033099a) (w 0x13342e247e58a3e 0x269a266c65b0572 0x3e7438f8e69955e 0x3cee2a185711e6f)) (q (w 0x3d26496871f127d 0x130404d84ff1621 0x15c42a1863f055a 0x12bc2f2848e9eaf) (w 0x13fc58880b9096a 0x320a2f2c4d9166a 0x75c1298d930172 0x1fbc0ca843d0b4e))) (q (q (w 0x15c46a886ff0dfa 0x75e00385430da6 0x267c29b838f0341 0x243c4d188cd1342) (w 0x2afc48041a19336 0x144c0eb4abf91be 0x1794260865f0c7a 0x150c2b88a2703de)) (q (w 0x2adc38f8ad083af 0xcdc3698f5703ae 0x1bbc55783f507be 0x3b40778f3b144e) (w 0x75e2b8854301d2 0x11b414e87a30fd5 0x342469482cf0f12 0xae472885c5099a))))) (q (q (q (q (w 0x28d46cf8805056a 0x182c3dc873b0f52 0x1acc106851f1442 0x29cc4fb837f05f2) (w 0x124438f895b11be 0xe9c5138645019a 0x150c36985710dde 0x1796303903a866f)) (q (w 0x267c79f84751431 0x233429b83870bca 0x266c4a482bd1346 0xe9c5138645066e) (w 0x150c36985710dde 0x1e267c6892c866f 0x3d223d1d0431e4d 0x289c3d186d3066e))) (q (q (w 0x31b451343378a86 0x12bc5b4848e9433 0x3c4001801d1b6a 0x2cd427f844f03aa) (w 0x15c4377854309b2 0x3a143f74c839666 0x130450c842b089a 0x150c19b8b331906)) (q (w 0x1bfa19bc5710dde 0x16cc2818c61165a 0x28662a181d30ae2 0x2862630c6ab1a8d) (w 0x74c56c84c10c7a 0x2ef44594ad9944e 0x22c444b82bf1da6 0x226444f88930076)))) (q (q (q (w 0x2a844468c6d1692 0x18fc2d985ad0a06 0x1c7c45b4c838c7a 0x1b4c6368b49113e) (w 0x320e32f8c8303a2 0x123c2f08b490dfd 0x4ac25784b5007a 0x136459a84ff03a2)) (q (w 0x2b641fd8c830982 0x1bbc3d1833701c6 0x4ae2b88543144e 0x150c59a84ff1601) (w 0x28dc51043378ae2 0x2eb450088e31ca2 0x83438f8a05180a 0x197c4a189fb0d66))) (q (q (w 0xe9c19b84c10cc6 0x3342b88a270dde 0x75c09589a712be 0x17861de8f98891f) (w 0x288611a81e90eb9 0x8ec12a858d1249 0x3fac4038a2103de 0x204366853711c6)) (q (w 0x181c4af86b31286 0x249256cc9e913f6 0xdbc1c289791fae 0x28045e58a0515b2) (w 0x1cec51a88691ca2 0x83419987b91436 0x18f418b89fb0d66 0x26444a1865f0c7e)))))))) (q (q (q (q (q (q (q (w 0xe9c1ec83ef0982 0x123c51386ef066e 0x3340eb812b12be 0x1632095c5710a86) (w 0x2494623883b0f36 0x8ec12a825f0b8a 0x288450281ef0c0e 0x27ec4af820d1796)) (q (w 0x12a409b41d79286 0x35c47181d30b66 0x28042da85f315f2 0x24144c8831703ae) (w 0xe9c1f883d9041a 0x110c73486ef12be 0xcde4a189fb08c6 0x385a247c3811f39))) (q (q (w 0x1e8414e867b059e 0x178418d80130002 0x1eb415a8a570ea6 0x20c441d8a430f7a) (w 0x1acc17c8e51156a 0x2802000c20d077a 0xea4247800103ae 0x27ec4db88bd12be)) (q (w 0x269c79b894303c2 0x198c31f863d066e 0x18e423b88070c8a 0x118c23a84710982) (w 0x150c09585710a36 0x1ae44a94001944e 0x11343f740138102 0x255a0ebc99f0856)))) (q (q (q (w 0x75a19bc6ad0d56 0x17920ebc8b10e3e 0x225c449812f160a 0xfea1d4c039000e) (w 0xea45a48b2d1c1a 0x16cc28184a90116 0x150c28d847108ee 0x10d41fd43a9874e)) (q (w 0x14dc46681c714c2 0x1e244a4889f0bca 0x1c7c1d4844d1336 0x75c1d387a30c8a) (w 0x150c2b8851b08ea 0x393421c817683af 0x286462c4177945e 0x231a1d4c36f12c6))) (q (q (w 0x39241d489491432 0xdd44a243a98d92 0x75c0bb83a90702 0x18f437f87a30dde) (w 0x146c23884c1144e 0x3b320ebc5430ae2 0xea67d28a0b1612 0x10e45848fd302c5)) (q (w 0x123e36483a91c9a 0x39347e98ef90011 0x150c28d8477067e 0x22f638f8ab68bc3) (w 0x1e222f0c4390bc1 0x12845de871f0342 0x128636486451622 0x258c4878c611341))))) (q (q (q (q (w 0x324c38f899f0f12 0x128409984ab0946 0xb9400481ef042a 0x1784515843d013e) (w 0x2abc1ef83f7091e 0x18fc23b847503ae 0x1bfc37e858f0dde 0x11c42608a270c7a)) (q (w 0x75e2b885430a36 0x27f409984ab0bd1 0x3f4417c8ca9157e 0x24fc4fb89750752) (w 0x240f786d31346 0x11d421e809f05ca 0x150c2b8851b08ee 0x17841fb83df0806))) (q (q (w 0x1e8c32286ef155e 0x1bf42c786ff0c7e 0x11c42608a270c7a 0x75c2b885430a36) (w 0x2ef4769881e842b 0x2b243f3882d0076 0x245618ab71016 0x27f476989f68753)) (q (w 0x123e4ad893f12ea 0x28843d98fed03dd 0x25d424783691da2 0x27dc49f820d0d66) (w 0xea46a689a312b6 0x15c428d847708ea 0x1fba1b4c4030a86 0x35fc215844d116e)))) (q (q (q (w 0x75c10a817706d2 0x18fc31e83a70dfe 0x451386ef0f46 0x4ac28d84710982) (w 0x3fe2000c5430ae2 0x405a095ce4901fa 0x2b043158f9316ee 0x75e824832c82ef)) (q (w 0x8561aa80fd13c1 0xda65f28a3716c1 0xea65d98a451ce1 0x20da247c0e90261) (w 0x381c70444a18cb2 0x4e409d8ca48947 0x178636e839716b6 0x116c22981cf083d))) (q (q (w 0x1abc2508d3c8f47 0xccc56782b88943 0xa323f7c1ff05ee 0x3f8a416c0650c4a) (w 0x11d45f9483781a2 0x2b8c43c8b96936f 0x28ae0d3900e9433 0x148c29080f71e05)) (q (w 0x28de20086ee945f 0x296c19889a5074e 0x23340ff87b314b2 0x2916359826b1c06) (w 0xcc61988eef146d 0x9ac70188cd03fe 0x28ba51bc6a50d66 0x1a4c4cd859b0b32)))))) (q (q (q (q (q (w 0x265411d8cbd0cea 0x1d9c65b858d100a 0x264c51b87b90e76 0x23340ff8081113a) (w 0x182c17b826b1c06 0x16d44d085b90ca6 0x268c7bc8a451022 0x3de22ccc6a50e3a)) (q (w 0x7fc46687bd0662 0x182c2cc8cd51076 0x9ac70186b30ca6 0x28de3598d328663) (w 0x28dc1e4904f11dd 0x1c347bc89a712c6 0x2e4c4bd8331062a 0x166466a883b0f7a))) (q (q (w 0x9ac70188cd03fe 0xcc6329860b0d66 0x147a2ccc5e30c65 0x1b2446e8a378b3e) (w 0x2cc42934a45923e 0x147c5004a618b06 0x20c7fa4ab58e1e 0x2b2638b89fe957f)) (q (w 0x2914206826b033d 0x1c3c5008a490da6 0x67e56483eb1342 0x67c206cd7f13d9) (w 0x3a477c881e833f 0x2b3e19d833d004e 0x3d2c375419f833e 0x2c0638f89a095b3)))) (q (q (q (w 0x27f2582c19f13fa 0x67e0cf8b118e22 0x116c22a84271881 0x27fc1f58ace9663) (w 0xcea0cfc19f160a 0xce2567c9f51f4e 0x38e440f4b0581de 0x1aac635481f95c2)) (q (w 0x26405d8e7a966b 0x1b442aa863296b7 0x27544f64b978da6 0x23fa4eac71113fe) (w 0x1c744ea4bf38afe 0x16fc1818e4093ab 0x2b3c4ea89fd103e 0x275652489fc903f))) (q (q (w 0x103440f83eb1591 0xfac4ff871113fa 0x35fc4fe481f903e 0x3e40cd8116959f) (w 0x31860d18e98980b 0x320e355860f1579 0x2c02402c2f71009 0xfd435f4b01903e)) (q (w 0x6c451f89e28d7f 0x262c1d5819f12e6 0x292452282f311ba 0x2c043878a0113fa) (w 0x1afc49e881f1342 0x27b459d90188363 0x237452282f30362 0x25cc35f893d1492))))) (q (q (q (q (w 0x28044fe898b033e 0x207c4d08b010e1e 0x207c38c89a0833f 0x67e0cf81b193fe) (w 0x28040cf86d50361 0x67e40f89a10e1e 0x6c629d804d201d 0x2c4a1d5c3170735)) (q (w 0x16471b46bf84a6 0xc5c1068556903f 0x2c0652488dc948b 0x2c4e18b83b50659) (w 0x1bba59dc71d13f9 0x167c48f4ca587b2 0x256438683831402 0x102a65ec8dd033e))) (q (q (w 0x41c575440b8102 0x2bec66880a105ce 0x25644f1840b12e6 0x69c46e80cd033e) (w 0x1bac46e8cbd11fe 0x27fc5008a491666 0x1c8c38b870d1342 0x278a575c71d13fa)) (q (w 0x27f452488dd0a62 0x2bae5758d338e3a 0x116c22a830b083d 0x24f41f78d009a9b) (w 0x35462a58f929a03 0x49e5d0812715e9 0x11bc00b80190665 0x382614f83c49c0f)))) (q (q (q (w 0x35aa706c71d13a9 0x280426c86eb2066 0x2bac2ca851b0e1a 0xd5c0ff8d0095d7) (w 0x256459988ff1456 0x3cd465e8d33033e 0x270470688dd009a 0x1c744fe8aeb0a92)) (q (w 0xd5c39189a086af 0x2bec7238cd086af 0x2564500840b12e6 0x1c3437588dd033e) (w 0x2ccc47f80d7034e 0xd5c48f8ab51342 0x34cc0cf895913c6 0x27f47068cbd11ba))) (q (q (w 0x3a0a1abcac90e3a 0x35c5f94ab587de 0x25ca564c19f12b2 0x1c044f184290816) (w 0x270427c859d0b06 0x25643dd882b0606 0x34cc5648561033e 0x28042bf88ff034e)) (q (w 0x268438e89fd06ae 0x1c3438b89ff0e46 0x247c7da89f48817 0xcac0f881ff041a) (w 0x130455a893d0816 0x2b240cf89590af6 0x27f41ab871713fe 0xd5e39189a10e3a))))))) (q (q (q (q (q (q (w 0x1bfc1d884231315 0x130455a863d127a 0xd5c1d386ed1d56 0x1c344d089ff1402) (w 0x67c4ac87230e2e 0x102e2118c6c86af 0x146628a8519026d 0x32021abc3571601)) (q (w 0x1acc52b820d0ca6 0xd5e1ab8b3a923f 0x237465e838713f9 0x67c4ac83571c1a) (w 0x25641c38ace86af 0x23741ab89ed033e 0x10361ab840c9593 0x27b2567c03f0511))) (q (q (w 0x27fa575c3571632 0x15c46524b018e22 0xd5c4f6871113fe 0x1b3258cc40d13fa) (w 0x1c2400088a9189e 0x2b241ab89ed0102 0x256420689fd0d5a 0x19cc50d8869033e)) (q (w 0x15c437783f111fe 0x27f446e835713da 0x262c0cf8959081a 0x10344fe8b011632) (w 0x103438f89fc91bb 0x237646e89a111ff 0xe7a4c5c0e71e71 0x107a4fec7011542)))) (q (q (q (w 0xf643d18455061a 0x10362068b109543 0x2b261ab8f5913d9 0x2b26564840d13fd) (w 0x2bcc0618c8912e5 0x270426b853309da 0x1c2450080010dd6 0x15c42d98f35141a)) (q (w 0x26840e985471602 0xd5c4f688dd11fe 0x67c4ac89f5041a 0x23744ea8ac913c6) (w 0x103457589fe833f 0x23fc4d0819f127a 0x1ac476d895a833f 0x28f45ef88aa86af))) (q (q (w 0x23762f788b2881b 0x22ea47fc7151175 0x393444c493d8e32 0x25663918ab69133) (w 0x2dfa4b9c57b0ff1 0x13464249a18a5e 0x15f62be87f89383 0x27560b780850ff1)) (q (w 0x4620abc1570235 0x229c01681171a62 0x229e1f089d4805b 0x22ea4eac3d71d41) (w 0x275477888bf0e0a 0xf5c0b7808b09c2 0x25c001871f113e 0x275604f80070556))))) (q (q (q (q (w 0x278e0ff860315e5 0xfc43788fa102c9 0x25c00187111176 0xc45e89d5013a) (w 0xfb45d44165800e 0x594453871f113e 0xf940a54165813a 0x39bc045816f02ce)) (q (w 0x59425f87111176 0x59604e80970006 0x1c00181cd1179 0x3c2407188888de3) (w 0x2ff43d98a3d1156 0x282c44b84050d5a 0xd0c1f883f7156e 0x1bc40b280cd0d92))) (q (q (w 0x1c0018ab3063a 0x38c0b244059132 0x3f401648a78de2 0x10344558a8f081e) (w 0x1dcc45390211a2a 0x28cc3d987bb147a 0x227c1f4889706de 0x101445d86a90e2a)) (q (w 0x1c0018ab3063a 0x16540a688990d76 0xe9c3788165019a 0xf9447f8ab6805b) (w 0x1c001802d07ae 0x7fc5bf402d951a 0x101638888ba82cb 0x227a016c573005a)))) (q (q (q (w 0x1c4c39088bb1666 0x1c001802d10ae 0x14ac5548a8e805b 0x412c26b88b10bca) (w 0x224c37586450ff2 0xdbc37783a707de 0x22bc00180071132 0x227c55788970e3a)) (q (w 0x22ba206c9730e3e 0x1bac378c71d0ae2 0x22be7908a56914f 0x224c45888bd8792) (w 0x67c45386630cbe 0xdbc3848807177a 0x227c5578897062a 0xec20686f10e3e))) (q (q (w 0xb440c8899007a 0x3a7a016c003000e 0xc541b78a57041a 0xb60168404881b) (w 0x22da202c40308a5 0x22da378c02d1afe 0x22aa44fc02d1492 0x23fe81088a79cc2)) (q (w 0x17324b9c0e90265 0xcec44b447388e6 0x22ec7118b6103e2 0x2b0c61a8ee907aa) (w 0x1c001858d192a 0x1f2404f809d012e 0x20fc57188470f36 0x275644c8245191a)))))) (q (q (q (q (q (w 0xddc44b8aa71111 0x11cc45889d506d6 0x22fc44c80370072 0xf401d85eb033e) (w 0x11ce04f84bf0d0e 0x225e57e870d10ad 0xdc00380030072 0x23fc45f802d116e)) (q (w 0x17ac0cf84731146 0x226401e803b000e 0x11ce04f84bf0d0e 0x22c431388a71145) (w 0x22dc44c837713aa 0x22222f5c8bf005a 0xc01c85eb112e 0xb445b8037000e))) (q (q (w 0x1a1c23988dd117e 0x12fc04f803d0076 0x11ce1bb8ef48073 0x17ae01686d3116d) (w 0x22cc30d847b0b99 0x22dc44c88ab1cc2 0x287c22c4897805a 0x356c13c81990f22)) (q (w 0x224c187820305ee 0xddc135809f012e 0x3f4363804d0c2e 0xfb45d248939132) (w 0x69c06688190afa 0xc08d81190332 0xd4a2bec4bf000e 0x15f43b58a3d1c36)))) (q (q (q (w 0x1b1c02683771126 0x1c021a9c89901fa 0xd4c18e8c350846 0xc2a288570b22) (w 0x27c04e8097000e 0xe401688b71132 0x225c45885eb0a56 0xc0c45b40399156)) (q (w 0xe601c88a3005a 0xe404bc89f1111 0xe449e8ab68073 0x1baa01cc0070006) (w 0xe601c83538af6 0x15f60168d2d116d 0x1bf22f5c70d117d 0x17ac2be86858d0a))) (q (q (w 0xc42b84bf013e 0x164401c8891000e 0x22da01cc6f1013a 0x147a2bec02d0da2) (w 0x22dc44c83431c76 0xc016870f100e 0xec7c54889800e 0x225e01688b7007a)) (q (w 0x398444886290af9 0x22dc44c8897033e 0x1c5c45d4897805a 0x229e003800310ae) (w 0x22ce003800312b1 0x225c458853b1125 0x1a142f548939166 0xc7444988911a5a))))) (q (q (q (q (w 0x229c3358ca51566 0x27445585911166 0xb445b8899013e 0x215c01c84df097e) (w 0x25e04b80070006 0x25c4518549095d 0xb445b803d006e 0x1bc401c84d709b6)) (q (w 0xe6545819e806f 0x18ba04bc5d70c69 0x175c318409d8bae 0x136e2eb8a0c813f) (w 0x67a2f3c5e7033d 0x17a40cf45eb8bda 0x17b62f7819e8bd3 0x992134c5d704d1))) (q (q (w 0x175c13342658bae 0x17be30e819e84cf 0x67a30ec621033d 0x188c0cf46218c4a) (w 0x187e30f819e8c47 0x18ca30dc61b033d 0x96c0cf46258bae 0x18be33f819e84b7)) (q (w 0x67a318c683033d 0x97c0cf45e38bc6 0x95612a819e84bf 0x67a12cc259033d) (w 0x2a940cf426184c2 0x18d6432819e8c67 0x67a33fcb79033d 0x324c0cf468396e2)))) (q (q (q (w 0x2196678819e8d0b 0x67a448ccf5033d 0x34b40cf489396e6 0x228e625819e912f) (w 0x67a453cd97033d 0x2da40cf48ab998a 0x22ce6f6819e9163 0x67a45dce65033d)) (q (w 0x175c74748bf970e 0x23fe788819e91bb 0x67a49ececb033d 0x1d740cf4959981a) (w 0x27567bb819e8ebb 0x67a4f6cbbd033d 0x2f0c0cf49f598ca 0x280653e819e93ff))) (q (q (w 0x67a505c5d71589 0x33cc0cf4a0d9b26 0x29f6705819e943f 0x67a217c42f033d) (w 0x175c0f64a8b9a72 0x2a3e586819e83db 0x67a552cfbf033d 0x25fc0cf4aa79cd6)) (q (w 0x2aa65e5819e92ff 0x4042559ce19033d 0x175c8014ac58bae 0x2bae828819e9593) (w 0x33421d7c5d7075d 0x20b40cf4afd8bae 0x2c062eb8c1e905b 0x67a0d0c5d70341))))))))) (q (q (q (q (q (q (q (q (w 0x2e9c0cf4b0d9bd2 0x2886510819e9623 0x67a58cc5d7198d 0x175c171419f94ca) (w 0x175e2eb8b9685c7 0x1fe245bc02d116d 0xbdc56a47f993da 0x210c73087f894cb)) (q (w 0xf401d88071492 0x200445b80371132 0x1c340038003104a 0x1c00186f110ae) (w 0xdc18187fa806f 0xde45b80070006 0xf401d86230bd5 0x1f6201dc037116e))) (q (q (w 0x69c7408587019e 0x26346cd88190086 0x108c3b587f31666 0x91c7fd88490806) (w 0x1c5c33e84fb0492 0x209407e8dbf0906 0x1b1401688070b3e 0x202c2da85f11132)) (q (w 0x14ec27c803b0c52 0x1bc442b862d0ff6 0x227c4218889156e 0x1c001803704d6) (w 0x215c386857d116e 0xe00380030de2 0xf3451940078012 0x35c6b9400981ae)))) (q (q (q (w 0xde23e8eb2805b 0xc5c0ff861907b9 0xec4522403b8762 0x11f61e48ef2807b) (w 0x178227dc61b0ba1 0x14cc5d1457d876e 0x19f68178ade8bc3 0x107a052c0030149)) (q (w 0xc218441f8006 0x1bc60018b2e8863 0x294a3ecc00314a9 0xc28347f98006) (w 0x1ffe00187fe8a0f 0x2cb2405c0031651 0xc5a448438006 0x22660018c3e9113))) (q (q (w 0x312244fc00315e1 0xc5ae48b78006 0x21fe001887e948b 0x349a449c0031125) (w 0xc6b14a538006 0x2b7e0018de094ab 0x3712578c0031b29 0xc6da4b298006)) (q (w 0x285e0018a16965b 0x3912573c00315cd 0xc44d4b2f8006 0x1da600187689137) (w 0x392a59dc0031881 0xc4ea4b498006 0x2d760018ba093ab 0x2c2250fc003143d))))) (q (q (q (q (w 0xc5524b098006 0x2da60018f2e954b 0x1e8a575c00315d5 0xc6f247a38006) (w 0x29b60018a6c96e3 0x35320cfc003033d 0xc0934b738006 0x2a860018aa0824f)) (q (w 0x19b2001c0031661 0x77c0a3466d8562 0xc1c61941478542 0x2de61868c3a9663) (w 0x3b8416680ad1dd9 0xd5462e817b170a 0x9141b583150102 0x61405f80a4815b))) (q (q (w 0x36620c2c45505b2 0x2fc2166c36101e6 0x1acc8324b878092 0x2ec472889ea972f) (w 0x35a44de85491146 0x11f43dc873b146a 0x2e861bf80d703fe 0x1b244ce8e5500a6)) (q (w 0x2d1447d8a4911b2 0x2e964f98f971272 0x2e9421183d913f9 0x35aa5d2c9f3168a) (w 0x1bbc7ae8ba78c7a 0x120c01c4ba98dda 0x1acc3c2852513d6 0x30b44de8a690f8e)))) (q (q (q (w 0x14ac4ef854901fa 0x10a4369896f1c4e 0x2ef604083270806 0xbdc23e8d5f1379) (w 0x368448d901b03fe 0x236459988fb01ae 0x228c6bb89bc9787 0x1bfc33a8f731797)) (q (w 0x277c40489bc97e3 0x2fc448d8abb112e 0x27fa404c8d912de 0xbdc4d84bf19ca2) (w 0x2fc448d804d17e7 0x1b4c2f88549137a 0x1cec51a88090da2 0x295c3d987b91486))) (q (q (w 0xc5c5e189eb041a 0x2ccc47d80d7177a 0x246a404c8d90762 0x2ef646c83830b3e) (w 0x228c4de48099012 0x23ec2bf8ad89787 0x3c544f58f411742 0x27aa5d0c2f3137a)) (q (w 0x2e84451901b1e66 0x24e4404899d00a6 0x2e940bc88d90d92 0x27cc4f88a49177a) (w 0x90c054807a80a7 0x57c22482791a2e 0x267466684411d1a 0x1cec3ef856107de)))))) (q (q (q (q (q (w 0x288c37586ed0e7a 0x191432887bb0f72 0x1acc76a8207065e 0x17c431689eb1236) (w 0x152445186cf1762 0x2ef418b88ad1396 0x292446c80d70562 0x27cc7aa88fb0766)) (q (w 0x2f7203dcba502f2 0x20264de804d1fe2 0x4725d0cff117fd 0x26f44ef90051ffe) (w 0x2ec64de804d0102 0x2ec430d8e5b0d09 0x27ac33386eb1eba 0xecc06b8ccd1012))) (q (q (w 0x1a162c18f5511f6 0x20261f78ab51f0d 0x1f7c3b78ff10239 0x1c0420184410892) (w 0x3334342826b009a 0x26f4404899d0a3e 0x23ec06b83b300f6 0x5e45de80531eaa)) (q (w 0x27cc52488d9174a 0x9e2029c9f10d92 0x1ee3dc873b05ee 0x7fc23e804d0c0a) (w 0x35c6d0891b0706 0x3dbc787883e8d0b 0xe0c368891b13be 0xf2434289eb17ea)))) (q (q (q (w 0x225c48d468581ae 0x2fca5d2c3830edf 0xcac3dc873b0c22 0x186c7b14bb1841a) (w 0x2ec44f5865f0c66 0x2e9444b891b009a 0x292446c80d70d0a 0x24e459988fb0792)) (q (w 0x26f4387899d156a 0xdac3598d4697bb 0x2fce32f8fae97e3 0x24e444b8bd113bd) (w 0x26f4387899d156a 0x2f74375865f13d6 0x1345d84bd18606 0x292446c80d70706))) (q (q (w 0x197c4f58bd11236 0xc0c4de8bdd0dd6 0x2ccc49c88fb0792 0x2ec6387899d156a) (w 0x1cec5e8c2f7192d 0xe0c35987530f72 0x29244de88d9009a 0x24e465281791146)) (q (w 0x26745d88f5d162e 0x292446c4bdd8e1e 0x3b525fec38317eb 0xc5c5ee8bfd0ef6) (w 0x5e458b89390762 0x26745d88f5d194a 0x1a1447d477b8e1e 0x389c55d8ae7137a))))) (q (q (q (q (w 0x5e419388d91e66 0x3d7458b8939194a 0x1dec48d88971762 0x27ac524870f133a) (w 0x185c671847c8d0b 0x2ccc47d80d705ee 0x2ff44de804d03fe 0x23646d0891b2036)) (q (w 0x2c5c49c86851492 0x1c3c4ce8bb11eba 0x177a029c9f100a6 0xecc1994685868e) (w 0x15562aa8aa88ef7 0x3b1a554c1050149 0x314c5c24b1785ee 0x2f763228ee89763))) (q (q (w 0x11625ffc3c91f31 0xf643d14c0d916e 0x17c40f88b7e983f 0x4d414782890a56) (w 0x10ac4218b5d00be 0x29a41a880f30476 0xdbc35680810806 0x389416b87689867)) (q (w 0x10741ce82390006 0xc5c4c382d787b2 0x10f6170843c8ed3 0x215a61acb4511f5) (w 0x1b3261fc2210426 0x310650d8869141e 0x14c624c71f13dd 0xc5c1d9832c9897)))) (q (q (q (w 0x314e55a899c989f 0x314c7ae83ef1e85 0x314e62589f1133a 0x319633282170ba5) (w 0x1945a98b5d0269 0x10342958a111566 0x2d4e1b786530bca 0x23ec27080e31d85)) (q (w 0x31b61d383c90de6 0x2d4e5768b5312dd 0x2d7405980bd1875 0x226c21288b7153a) (w 0x1a1a059c253173e 0x6440c98ab30e02 0x25bc084840d0142 0x2ce3298b530166))) (q (q (w 0x2bcc20686211421 0x10a46e74b53841a 0x2d4c4b78c81973e 0x27ac30386530166) (w 0x375a059c4bf18ca 0x4b4082859114ce 0x27aa642c12718cb 0x7c4106802b177e)) (q (w 0x184c642896f15e6 0x164295854b137a 0x2cc003898b01ce 0x27bc4ce893918da) (w 0x7c47b089ea8167 0x1ef418a8af314ae 0xdbc35686cd10e2 0x31b679a8bbf8102))))))) (q (q (q (q (q (q (w 0x10346eb862f1565 0x215c1e4865316a6 0x5dc7f588fb13d6 0x31b42958a111b72) (w 0x5de2a5817696a7 0x184c30389bd13d6 0x22dc5cf4b5396a6 0x2de6046885716f2)) (q (w 0xa22632c05918c9 0x38b457781291136 0x2de4576825307e2 0x14340938c6510ae) (w 0x47c57641278a0a 0x36e4073885716f2 0x49e28281270a36 0x152c7f58c8110ad))) (q (q (w 0x13045a9896f024e 0x27bc4ce89390166 0x73c212880a8167 0x22dc405412796ba) (w 0x49c09b812980be 0x15f2212c5090a22 0x194c2064509a04a 0x27aa5a9cab113d6)) (q (w 0x1036322865f081a 0x35aa5bcc9f51bad 0x3d746eb8c658c5e 0x26f455889ea98db) (w 0x2842558c6010bea 0x10345588bbf16a6 0xf24212896f18da 0x2cc7ae857f11f6)))) (q (q (q (w 0x2ce49c899d13de 0x27bc20686eb0a1e 0x2bec6e7440d9272 0x143c4ce86eb0c7a) (w 0x32440328b3e8a1f 0x5bc0b48cef004a 0x23ec2bf80e316aa 0x25bc20683a70792)) (q (w 0x2cc49c89ef0a1e 0xf2454688fa82d3 0x20ec3de8a57074e 0x83430386530b8a) (w 0x373a206c31506de 0x118c20689eb0c6a 0x96c45f450f933a 0x49c7ec8892917f))) (q (q (w 0x1ef419980cd0a16 0x83432985c51076 0xec445f89eb1846 0x96c72c8987062e) (w 0x5a4287896f143e 0x267449c89ef0d5a 0x30ea0b4c0b308c6 0x143e50f8893039e)) (q (w 0x120c2ec868d0931 0x277c5088a430efe 0x16d453d88311072 0x26f430684630a1e) (w 0x143c206896e8a1f 0x137426989eb041a 0x5a42608c4d0b96 0x27bc04080b308c6))))) (q (q (q (q (w 0x30d2059c939133a 0x2e4c52d89870792 0x1ab43c98a1b02d3 0x180c1228b17070a) (w 0x14c4f7838513e2 0x137618a8c531272 0x1c244f9842316f1 0x143e1ec86ef1eba)) (q (w 0x3d0442b823503dd 0x2e9c7ae84c11316 0x24e432282b50526 0x1bac6328f5c8d1b) (w 0x8ec4f9852b0d1a 0xbdc58b87090d9a 0x1cec0ff83270c2a 0x261c1d887b90f52))) (q (q (w 0xe1450d88690a1e 0x2044f786ad1236 0x246c26e899d1272 0x14c6258c530166) (w 0x25bc18a816913e2 0x246c4f783850d5a 0x27c40298c4b0166 0x3d720b4cc531272)) (q (w 0x107477486ef1d2a 0x143e5c9898707b2 0x2c5c11d8d131bad 0x185428787b90e76) (w 0x246c1c289390d5a 0x5a44ce89ef0166 0x314c62589f100a6 0x1854620850e8167)))) (q (q (q (w 0x23641c386ad0102 0xcba0b4c9ef133a 0x26741c386ad0ed2 0x236406b89390792) (w 0x17ec21489fe8a1f 0x286c43486cd1bae 0x2ce457388fb0a1e 0x1ab404081691236)) (q (w 0x23641c38939133a 0x18d4260416993de 0x17ec30389eb207a 0x21a450786cd0be2) (w 0xf2406b8a331436 0x1ab40408b3311f6 0x26746eb88d9070e 0x1b32287c96f13de))) (q (q (w 0x26f445082f71d4a 0x19942e688910be2 0x3552346c8d908f6 0x1ab44508c11019a) (w 0x12446be89de8ed3 0xe1c45689af0ed2 0x1da618a89ef11b2 0x27ac3b484630819)) (q (w 0x2047ae84c10d1a 0x27bc46c83870d5a 0x143c48d81ff12de 0x2bcc29b89de8d1b) (w 0x1da42bf88fb0792 0x2364307840d08c6 0x24e448d81ff13de 0x32dc5858c7e881b)))))) (q (q (q (q (q (w 0x1da646c89bd1142 0x1da4448c5ef1571 0xbdc20689eb0cbe 0x246c0ff84dd0d1a) (w 0xe1c0b4896f0a1e 0x2044f880b311b2 0x312c02989ef0d5a 0x2c12029cc531272)) (q (w 0x1bb2059c8571ece 0xfd4377857b1e7a 0x1c246b589f282d3 0x1bb43778f5d0c7a) (w 0x255438f899d07d6 0x8da206c9f100a6 0xcec54180271df2 0x2abc4f844dd87d6))) (q (q (w 0x2a0a287c05312aa 0x14c4aa89f10a2e 0x10344f786d30a1e 0x255415881688a1f) (w 0x28da0b4c9f100a6 0x2ea44f9468d84d6 0x143c4ce870f13e2 0x216473c8bc28ed3)) (q (w 0x246c1c4896f2072 0x3bec66689f30d1a 0x255452488d913e2 0x143c4ce870f00a6) (w 0x216620689ef02f2 0x26f473c8cf91ab5 0x2164369852b0a92 0x33343b483df02f2)))) (q (q (q (w 0x246c10183891df6 0xbe452488d90d1a 0x14c4aa81691272 0x267438789f313e2) (w 0x27ac20689ef0a1e 0x103452489ee8ed3 0xb343ef8d8c90b3 0xe46698f690906)) (q (w 0x1b540bc8a3f12de 0x33341c4852b13be 0x26f430b804d0882 0xf0c346891b2036) (w 0x27cc3b481691272 0x216446c8efb11f6 0x2554206870f13de 0x143c4ce89f100a6))) (q (q (w 0x14e20689ef0da6 0x5a602986e31bfd 0x3e3c0838c9908b1 0xd841af8b7d04ba) (w 0x5a611681690852 0x9761c48cd31add 0xf1c16684030882 0x27cc06088fb199a)) (q (w 0x5a44ce870f0712 0x246c564804d0c0a 0x3da4295810b00a6 0x277c2a489bd0906) (w 0x1a344f941698da6 0xf1e08586c90e1e 0x2a420b4cda102d1 0x5a4206c61b14da))))) (q (q (q (q (w 0x333c4b741698da6 0x325c13983770476 0x452287c04d0216 0x56c0ac8295191e) (w 0x32c415a82b91a12 0x1e945718a190ee6 0x23ec28787930f32 0x26741e983e902f2)) (q (w 0x8ac49c82f70e32 0x1abc4d789cb0016 0x7c402680530c9e 0x2e19e83a7067e) (w 0x2c11b83e70ebd 0x14c803833f067a 0x2e48d816913d6 0x5e44ce84410759))) (q (q (w 0x32b41ed8d2107ce 0x124c34941598562 0x17b433a82030b8a 0x1a941aa85250476) (w 0x2044571885519aa 0x1e443c98795147a 0x56449c82f7192e 0x25bc7a880fd06ee)) (q (w 0x193c026800b141a 0x42c2f886231236 0x14c0b489eb0d5e 0x396c4de89df0a56) (w 0x2e36986d10a92 0x401a0accae10165 0xcf419d8ccf03d2 0x8ec4088362846f)))) (q (q (q (w 0x80c69e83a91062 0x1abc1f389390cb2 0x8dc2418f6900a6 0x1dc427a902a8883) (w 0x3cc036811b018a 0x42c58c82bb0456 0x47411d8cfc80db 0x1b419f80cd199e)) (q (w 0x10cc12e83fd05d6 0x333416684031132 0xe244f980c103b6 0xe9c220899d0e1e) (w 0x9ac564804d046e 0x14ac08580530dc6 0x5a44f585f71ed2 0x2c2a489bd0906))) (q (q (w 0x2742036c6d313be 0x25bc060c0fd063a 0x14ac08590071526 0x1b6c4ef84831ed2) (w 0x2c2da83d302f2 0x246c1e3899d02b2 0x1b4c2a489bd00da 0x14c0b489eb0d5e)) (q (w 0x1b6c24180c0823b 0x30602986af0b6a 0xea46ff823b1a25 0x3044b7833f03e2) (w 0x5e449c8659023a 0x5644ce83d307ce 0x26f4036891b078e 0x14ac2a489df1ed2)))))))) (q (q (q (q (q (q (w 0x27ac357800b0da6 0x2fd402986e302d2 0x1b608284a28017 0x2fd2060c71113dd) (w 0x1c44029411d878e 0x5a638289f282b3 0x2fd20edc1f11581 0x2924060423786da)) (q (w 0x7fc81f425d80a6 0x32dc80d89bc8577 0x1cec6d0891b05ee 0xc5415d8b7b0f72) (w 0xaee46c836d00a6 0x28d47108bcb0edd 0x83452c87b90e76 0x5644f782bb13d6))) (q (q (w 0x195412e88d906da 0xc5402989390d62 0xaee7db8d5084bb 0xb360ac86d113dd) (w 0x225c5de8bcb1235 0x1cec51a8dff172e 0x195446c86e30f72 0xf1e4de820d00a6)) (q (w 0x411c5f085e311a9 0x2ef43a989df130e 0x204418870713e6 0x110629580530d62) (w 0x11045cb8ba5123d 0x195446c83cb078e 0xf1e24885f100a6 0x261c4468e0f1681)))) (q (q (q (w 0x286c15a8b930526 0x32dc4f987930f4a 0x246c1c182f70e0e 0x1ac41e389eb0c52) (w 0x14c32a88d90796 0x15244de43c7a082 0x27bc4b782cd078e 0x1b4c49c825d02b2)) (q (w 0x976524815913de 0x411c38088dd2061 0x9740ac89ee859b 0x188403289d484bb) (w 0x11063cb832a878f 0x4c401f80cd04de 0x1c144f7426f826a 0x128e0748b088927))) (q (q (w 0x98a287c54b0265 0x73c7ec46d585b2 0x1dbe18e8e5c8ed3 0x20b242cc62b0f6d) (w 0x22dc1af482d84aa 0x255400580c0911b 0x41a060c05304ba 0x97612d897f1aca)) (q (w 0x13f244cd007067d 0x1316262846d101e 0xa961528661058d 0x31ba163cd570181) (w 0x47462444fd80be 0x203e2198b00823b 0x26741f683071bb9 0x116a450c0c1023a))))) (q (q (q (q (w 0xfb418382e115be 0x235608e899d0182 0xa2c144862d00d1 0x124c22d8adf05ca) (w 0x20c03f884313e6 0xfb445083070582 0x235408e899d0182 0x2cbc0608c3f00a6)) (q (w 0x4744ce80c107da 0xf54183845a80d3 0x124e08e899d0182 0x3041ea83070f45) (w 0x277a450c11d133a 0x28f4229840317be 0x236406b8a330f66 0xc1c4b783151142))) (q (q (w 0x4744ce80c107aa 0x1a447d83cd0d62 0xf5473348a180a6 0x228408e899d0182) (w 0x228405989549143 0x4744ce80c107aa 0x22405a84928167 0x1a410983070542)) (q (w 0xf540598b31000a 0x226060811d133a 0xc1c059c3e708a5 0xa8657b8954823b) (w 0x236444b80d7150d 0x27ac03488fb1492 0x2040298da11c56 0x5644f7800b12aa)))) (q (q (q (w 0x1e32034c089130e 0x32fc2ec880305a6 0x2262da85fd0cee 0xe344aa8af71339) (w 0x236403480c1070e 0x27bc2cf8dfe82b3 0x1a402986e302b2 0x2c11b895482b3)) (q (w 0x58211bc96f00d2 0x8dc4f7836f0542 0x58603480c112de 0x26402f82a91131) (w 0xe044aa821f18de 0x1a4060899d0b92 0x2bd2034c15902c2 0x4965ae8257024a))) (q (q (w 0x5640b0869500d1 0x3032034c05302d2 0x29240ac416180be 0x31ba034c06913de) (w 0xc0405241598612 0xf9c19e41698612 0x32b442b421f8182 0x3041f3821f01ca)) (q (w 0xe2c46c8955133a 0x246c4f7838f070a 0x2ff44aa421f80d2 0x87c034891b0016) (w 0x8de29a8d9a843f 0x2afc0dc8e0915bd 0x3022150c0c1058e 0x35c0d942a981de)))))) (q (q (q (q (w 0x46c291811902ea 0x32dc17882ff191e 0x39cc295804d08d2 0x146c4de8de31a12) (w 0x20443b9873b146a 0x1eec3dc85611146 0x2c4c3738ed50f66 0x26bc45683b5062e)) (q (w 0x236438c821f1396 0x255435880811492 0x193c38889ef0016 0x1a448d860b00a6) (w 0x108c33e870082eb 0x1d7c0ba82c7930e 0x14c0f886e31bfe 0x1ef458982c68613))) (q (q (w 0x1b8c6ff821f1102 0x2c4aa86b10ebe 0xb1e029871113de 0xc221c5c6e51471) (w 0x246c305838b058e 0x25540f8864f00d2 0x87c38889ef0016 0x2c4c4c3430980a6)) (q (w 0x7ac41d8ea10f7a 0xc242318b711bc6 0x1b8c6ff875f043e 0x193c0f889550d62) (w 0x27bc005891b0c16 0xc2603480530e22 0x21f46f1846302e9 0x2e543dc8a23146a)))) (q (w 0x34dc1ea80d7130e 0x193c305838b0612 0x1a448d80c10562 0x23640058955043e) (w 0x1d7c38889ef1492 0x184c1f100a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103322054782),(1,869298094457823392),(3,1327236),(4,762608847411554063419445583897),(5,136904231526496),(6,23576857594766550171230217),(9,12080586871),(13,2353017036080757964170407656497157),(18,125357748953229),(22,693275741697817796392014520342),(23,35666890738825816294236168),(26,13208400238713586335751),(27,8707800064223880511621),(28,16711983206),(29,36572699533718812222627865),(30,36573732614440633812492313),(39,9740061028098951421956),(40,9740205143287027277828),(41,15033401440),(43,62870636635070970534658181),(51,9187509983536232071320),(52,15033770080),(53,900812295524974729),(54,534850550014530033901852893328),(55,900812294652559497),(61,93393356740223756228919304),(64,974901),(68,32702415019458784602056236196273637723269102895138),(74,14942214005766452543494),(75,1117020814115668071),(78,1117020815994978407),(79,1117020815994716263),(81,103366643687583),(82,11678236816),(86,231996578817230496323125107838576020989261883807678468),(88,1062181872851422762905601449992),(89,869299193835290797),(96,15033794656),(100,139101979648157),(101,15975105562108967944211),(110,163418362088262686699541282820),(111,9297888682611179692156),(131,10604445847),(132,12215107735),(134,846786653429897548216701984777),(142,869299193835266217),(145,977381735594664085),(146,58337423097463289532391577),(147,869295344739164313),(148,869295344739098761),(149,337590351573596019634615299846759575167001),(153,972877585339023496),(163,103366643785891),(169,6490532024114205700642424009957389),(171,5679304972468208996912593476165640),(172,9408663733642070401177),(176,58337423097463289263890569),(177,864783497633407033),(178,2454429080168605373436202959872041),(180,97318390276254),(186,7707870305768060558320444203556900),(187,125907571646617),(188,16711630906),(190,93695256180761732768505887),(192,126940679326662691903455254),(194,7121298999747059966103),(197,869299194237894807),(198,138555109056565),(207,1044961021121601638),(208,5030602140398166530661763015770157),(213,837725059920863261),(214,15705284765),(215,693275741697894359234678800401),(216,16118370213362903162159385742875533337),(217,1947304459941199242945950717706246),(219,8412580083309285474341),(235,762627285965543622970643488804),(236,12885893206),(237,125907571646501),(239,102815948365981),(241,221502997050022458877900482694169319042982900651851780),(243,124825206662251983023669283),(246,57430913249740347497693287),(249,15237474508084322050083),(253,257522661737771761182796259363),(263,124826092412252981700288531),(266,6288111513456933244507123521732633),(271,15033172025),(278,125907034874029),(282,1026919682631073957),(283,99135717629535929439035400),(284,869298094726373530),(293,10846928735012546469922),(294,10847144907794660253730),(295,10847144912193109418018),(298,92919941062758),(300,96218610196582),(301,100616656707686),(302,100616656584806),(303,100616522457190),(304,100617059360870),(305,819750800968704165),(306,783718705347706983),(307,819750800968704103),(308,819750800901554279),(311,294030552683186600256258494181516897468452),(328,8560081978854747472005),(336,554663635641228167507147464800),(337,1058441031329284259),(338,71032841357924768882655372),(340,102816485318789),(343,128655344099495),(349,1031434826929086567),(350,105564190449728),(351,130855911088294),(354,138549740183592),(355,1715994615947722788),(358,77077285997564377586532455),(362,124825649438156246720266278),(363,1139516821147672745),(367,100067035119783),(369,16040419431),(385,2040009),(388,1008897036173221984),(392,70124781871093701105991844),(393,58035339221018021035573392),(399,14499438109751106387972),(400,93696104703966974746763283),(405,11363464596172608667668),(408,475414917993410568711016128553),(410,1116958684795838537),(411,125356406153333),(423,3456755716564354659121853792878012351750733828),(425,16980476109),(427,1135043457619828853),(433,103369909833044187369103430),(434,855784545655709849),(435,905319193217540233),(436,37782732347130148368490516),(453,309522188275263368383508684836),(465,1067482316921069722),(468,287234733911822009344501006372),(469,94905178115550792137392154),(470,26296534919090384597655577),(471,12101964888910299070531),(482,869299194237894814),(483,7416460412975978848358),(494,299612924271866886763781062681),(512,76472712416232191306178581),(514,106115489988671),(517,1148548212879532219),(518,1121522215860740198),(523,118479416146543790589607942),(524,105564659392553),(525,2555776748051376657561661292544006),(527,106115691405456),(528,74959784150756118559260792),(530,995401632803266713),(535,842273747377504358),(536,842273747243344016),(542,7084410014100092182686),(543,76773873933023404207931555),(544,10957636226550998532116),(560,13134604257418583777347),(566,1459208065542299652),(567,1459221259950268420),(569,2048741264040418498981349084528648),(572,5030572432558413719957629421158500),(574,93089354384378223936118804),(578,179226167279687),(579,179227241021511),(580,179227241136199),(581,1116992224732946552),(582,128106528039079),(583,972877036053012630),(592,309521885859327508242703425577),(593,12148088985),(598,15938518356124035113030),(601,15384850284146908626963),(606,14942340130748496445506),(608,1917132),(610,3542139693309100163076),(612,812120101274010199155186147398),(613,32945885226412326380421124),(614,7221280614359363798183568682098724),(616,126941195970631135958433804),(620,16980222149),(621,125352446599271),(622,626466575771387923662957248664),(630,114912656949392),(631,15637995689),(632,869298092914172041),(633,8744810645412660945059),(637,1121522214451314790),(638,1148518521636069513),(642,123159329734856),(643,122607426191521),(644,28683385836118142332272794581310229677458281512964),(647,905323590928466056),(652,995403830282887304),(655,9408379945285042110489),(682,136902687793254),(683,299612017577502175791900033049),(684,103367511427536988922372166),(686,864780199434297408),(687,15237560095721850101786),(692,6004068663642483787838929785659417),(694,262472305979671133941301526556),(699,9298154421375527026716),(702,28683385836118142332270315980964047803659843584004),(704,9298023787845046935576),(707,160629395861199314706343932094713879044118),(708,8032096675049588280127517135863814),(709,14462814860124271362078),(710,10920927385987764789286),(712,15034212510),(713,17047478430),(716,8818593131304091713703),(719,1148554805519777849),(722,33249445000048515221987369),(724,125907840114851),(738,13134568226422339960868),(739,107598235323386771469148165),(741,15705120965),(747,1121521662816362599),(752,930967483902603384839593336888),(753,131407277252710),(754,299614134230830274158950522925),(755,130857454583910),(756,130857454321766),(757,127556637737062),(758,130855172620390),(759,128108474212454),(781,136904835899494),(782,136904835670118),(783,128108473950310),(784,128106594902118),(785,136904835407974),(786,1049464070926041191),(791,140203773485158),(792,140203772993638),(793,136904567357542),(794,77078356111405726387478630),(797,15495746963707577983021),(803,13134604256868827963428),(804,32644797613773472336879657),(806,123315045777652445849600045),(814,1116992224263053432),(822,138554371768365),(825,11363739317399145652249),(827,13208400240362920927302),(831,125907571605606),(833,1062975417483550822),(834,7261394825205866787596874396655639),(835,139654017663150),(837,6003868098316644868581595545935908),(838,77078208240173225207144473),(842,1148524020133863577),(846,1117018613817319544),(851,12655015938598263078962),(858,252563344060155608334577418256),(862,1139547060871864440),(863,8560320675133026279587),(874,819752450236145829),(876,136904768561305),(879,15237474524030059487254),(888,1148524020469334160),(909,138551350992960),(914,14351864145614343290884),(915,224496517633718386492145986908729745885438107503951876),(916,14499438098204019703812),(917,14647012050793696116740),(918,1582191373794258791636246970105860),(919,693275741697817797491660365832),(920,14610172612439680614406),(921,15089733908562725355524),(922,15089787958356128956422),(923,15385134061507276718130),(924,765084727195193116863389728804),(925,3481897),(926,3514653),(927,14351918195407746891782),(928,3547417),(929,15237542081323072151574),(932,3252489),(933,3318025),(934,762606125262424594248332714009),(935,131403183644839),(937,93091568209847548784320557),(938,14462598659850004201478),(939,15827531609519291531283),(940,14794640053176776130566),(941,15237235799160585879571),(942,130853226463334),(943,15033958525),(944,128452426897000134244384806),(945,3481929),(946,3481959),(947,3481969),(948,7969862727489610219665),(951,124826203092717423957598263),(953,3514649),(954,693275741144415467583658205204),(957,762606125225517592552111579156),(958,12885942397),(959,3514697),(960,732891937874158013240905506821),(962,3514711),(963,3416379),(964,1139541010738053164),(970,3449129),(971,2531625),(973,3547433),(974,3219755),(977,869298094726316185),(978,3416365),(980,3481901),(982,3547437),(983,3449161),(984,2662665),(986,2531609),(987,1044961021121560709),(990,3547445),(991,19607897928538539447156311339269521416),(993,3449143),(996,3547447),(997,3383611),(998,14499618272979467206722),(1001,3547451),(1003,311984466277949303550063656966),(1004,9408708769088655433885),(1005,14610253696477514235920),(1008,3547457),(1009,3252551),(1010,38085590923783815135821849),(1011,13355991172),(1012,3252549),(1015,2353026927207922285613233324851212),(1018,19275996696640531701773554442528407620),(1019,10872717391),(1020,123708011561121),(1021,109962035494984),(1023,131403519107230),(1024,92369849450536),(1025,14610298737421724516418),(1026,89464347826476211411034117),(1027,139648849444990),(1028,16980123821),(1029,855784545856987280),(1031,1148521271623344231),(1032,3383639),(1034,693275741660924309345717690393),(1036,89070911914012),(1039,8560320671284265689221),(1040,138555109671036),(1041,1144053409278304382),(1042,10872717398),(1045,3514721),(1046,7416352316139158839398),(1049,2454438988526135712069999804194852),(1050,3449189),(1051,93091568025198314593132563),(1054,287233222680575848485231108116),(1056,3449191),(1057,140200686117008),(1060,138549337817212),(1061,14462814868371346866222),(1062,7969714099905477402633),(1063,1135037413930541228),(1065,3023149),(1067,123156175028320),(1068,1031434826929176709),(1071,15237560108917600305202),(1072,21103969179246096906742424397308043314),(1073,1139536614571483293),(1074,6004182572261129206313013622415396),(1077,11437260579666835972134),(1081,11437260579666835972118),(1082,8412471988114417819676),(1084,3416445),(1085,6715335505642343530632),(1087,106114751766686),(1089,3383679),(1090,14647012061241271173124),(1092,140200551866512),(1094,106115154362512),(1096,129757741654118),(1097,869295343665283174),(1099,16711491686),(1101,7121267468501817540761),(1103,12819243169),(1105,16711753830),(1107,855784545454309478),(1108,109961364316249),(1109,1144042963783434342),(1111,31133566367626358103097389),(1112,140200685985894),(1113,1031417234541813862),(1115,106115691372688),(1117,1031433177661751398),(1118,31133566349610310124806173),(1119,1031424931794329702),(1147,128656551936028),(1151,136900540309606),(1163,128656552034344),(1167,881506399096678746057687343149),(1178,128656552067116),(1182,104465886896230),(1192,128656552132660),(1196,139103590490214),(1205,1139539363417735222),(1209,972877587218112648),(1214,869298093518225553),(1217,299612925305010656780795355165),(1218,9150400301163202388088),(1222,12483231802),(1228,128656552230976),(1232,2454429082889684609765146897039396),(1240,732891939054749636707565772808),(1243,1031448023216136340),(1248,6003850765341599136528846695989273),(1254,869294245496037524),(1258,70124818805112594830000230),(1260,16711680125),(1262,614074478963672038512452149273),(1265,299612622593814306417486962729),(1270,1148547110884655206),(1274,140203504681062),(1278,1148522371202113692),(1279,104465886945382),(1280,1071982616738316390),(1284,864791196094103609),(1285,16643973223),(1286,100616253931622),(1289,13208337187768711438383),(1290,12618009843414642122777),(1291,12148088997),(1292,8458074324795401645828788655194148),(1293,3416373),(1294,3088693),(1295,7121267468501817434214),(1296,71939498793110549451530342),(1297,3449141),(1298,139104060186805),(1299,16980476129),(1300,2150158270771006118228631549427716),(1301,1967611627137079826317532117278728),(1302,1693439229918904348),(1303,3813588059175486950821526881412918122066788356),(1304,11363649242107258019859),(1305,93091568025198314727579668),(1306,3481957),(1308,304565894498710806495960145956),(1309,139104060137629),(1310,3383607),(1312,2548021),(1313,3383655),(1314,7121285486199130292377),(1315,3088695),(1316,2039961),(1317,11363757331797856657428),(1318,20771662175345689523722683625402441748),(1319,762606126775075623240781414441),(1320,93393984208784476141715512),(1321,1148524019999678624),(1322,15369347237),(1323,93091014622876103306788909),(1325,762606125262424593148619890729),(1326,7261870194180952373614738944606230),(1327,84630747841657307924733974),(1328,465543332571803222146343073465450558046224),(1329,12148048025),(1330,37782769249625495042367529),(1331,140202632290487),(1332,287220829678273771193210421268),(1333,120960776175637),(1334,15369412773),(1335,886400735498763035597200613417),(1336,108203177889075699699343401),(1337,1139547061073256568),(1338,139104060145821),(1339,1139536612423999645),(1340,113945612425733335698423846),(1342,100616253915238),(1343,129757741818020),(1344,129757741351045),(1345,139101174407316),(1346,139101174407321),(1348,16712007833),(1349,8560181062994285076582),(1350,16980082845),(1351,1031424931324297318),(1353,100616656674968),(1354,140200484528279),(1355,2150158270771006118235229424582662),(1356,217903743338447538825491324948),(1357,12885925952),(1358,1044931881915932808),(1359,139102785077397),(1360,9334921798840795529369),(1361,89767095790219430734381078),(1362,125907571744870),(1363,1031433178601300070),(1364,824254399589310608),(1365,8301940162807540662408),(1366,990910678432129177),(1367,139102986444981),(1369,1071984266005733478),(1370,139103993077933),(1371,105563988983872),(1373,16711753897),(1374,930967483902603385390020100121),(1375,8117414164280642871429),(1376,125907571646628),(1377,94568872706092),(1378,55011880640527521374502937),(1379,125732749883475806565105720),(1380,67707225415760481077239833),(1381,7121258459103539544200),(1382,136349642924056),(1383,792726454291169289),(1384,136350314561656),(1385,136902687924377),(1386,309516445692932055387276156969),(1387,990910678767403141),(1388,139103590645964),(1389,139103590424749),(1390,1135009364772757533),(1391,106114550341789),(1392,103366241099939),(1393,3416421),(1394,60453338393663073563123860),(1395,1139516820879122589),(1396,8560158545546373832840),(1397,1148518520897798246),(1398,100616656674966),(1399,4462635249165772413813401645719700),(1400,1148524020133896349),(1401,36573843362459620370456612),(1402,869295345141883030),(1404,2109620692288900978903601092263956),(1405,140203706032311),(1406,131407545745511),(1407,13134626775416653520932),(1409,16712007881),(1410,103366241058949),(1411,140200686051478),(1412,12148088980),(1413,3088681),(1414,136904567201894),(1415,140200014766230),(1416,1062975417483559014),(1417,93091900318794869966807076),(1418,846776247359135892),(1419,89464347826480609726111782),(1421,16711753881),(1422,1116981778298609784),(1423,881488572200419183259267137589),(1424,19275590939496133209203304010684219412),(1425,1135012670756855861),(1426,16980484325),(1427,65969186560206413511435385841876443142),(1428,1148524020469473449),(1429,106115422937238),(1430,1148524019664142480),(1433,16980123805),(1434,113643491687321266400198681),(1435,91270472294443),(1437,106114751733918),(1438,1031445275444060308),(1441,139103321940125),(1442,16980074653),(1443,93469495549991),(1444,12148031637),(1445,16980484269),(1446,69956870547573856363903789071744663572),(1447,846779546565206189),(1448,9335065917327674777753),(1451,9150611980239077974053),(1452,107900909315477521983488036),(1453,7969813192292225458321),(1454,106114550341785),(1455,1139536612960870563),(1456,13134644787066249322537),(1457,1139536614571597997),(1458,85841887288559785981747220),(1459,1134992876528148508),(1460,972881985667440797),(1461,1134992876125298716),(1462,869299193029795985),(1463,138548935073820),(1464,13221798050),(1465,869298094726291616),(1466,138555109138552),(1467,127558718136453),(1471,299612924825269210624536494116),(1472,17115595495868384975299036363312365576),(1473,70729023419972130977382563),(1474,732891636823294734149783724068),(1475,812120101421584147896101707793),(1476,255045572327589054522597621764),(1477,113643491624268672593748021),(1478,1143983578275848215),(1479,255046176052557030302132092969),(1480,99135496273106796059893768),(1481,93091568020694714965925929),(1484,16913006656),(1485,93696104717478324525719593),(1486,71334187369106840803901597),(1487,104465886945443),(1488,304912276047864215341543994716572512059400),(1489,930967483902603384839660445752),(1493,136352327729249),(1494,16711950489),(1495,693273021061321334668216442900),(1496,886454532439467932923250155556),(1497,13208332683068834390054),(1498,2924841),(1499,17281748935912820717339926705188552712),(1500,2048741263435771121737145893683208),(1501,217899512208696292325005139988),(1504,125906699329705),(1506,1053944579265757355),(1507,93998447118591790729068600),(1508,71334187369105191335133341),(1510,14966800539),(1511,477902286077347973616089956496),(1512,89464237222579010401542152),(1513,930967483902603385389416095785),(1514,7268809891495854506117),(1515,12617949337),(1516,13208440770560342548553),(1517,1785000614852978234564148115701768),(1518,139101174456429),(1519,93694961032856553415655449),(1521,93091568007183366327926804),(1522,11363649243207575085076),(1523,1582191373794443236556237485244420),(1524,93091900048576693099929636),(1525,2352908083452993533514966081126408),(1526,20771540461079818391499949978937630756),(1527,104465886994601),(1528,3800484172986658955305),(1529,1139547610694852809),(1531,1143983582705623129),(1532,1143983582705557529),(1533,93696104703966975753502742),(1535,93091014604860054992822292),(1536,2353026940205645760928668862193700),(1537,70729171052472615723876506),(1538,693273020434127527064704851988),(1539,89464237146016167670128648),(1541,104465886912675),(1542,869295345208918160),(1543,138548666179608),(1545,14623272676791084159497565653166112776),(1546,1139516821348917417),(1547,92369782481033),(1548,31133308239327159978106948),(1549,2393581853172072248880866102132744),(1550,12138489076939867480134),(1551,1139516821147615385),(1552,75262716505351387481579573),(1554,693273021577830176428195479560),(1555,7084369445961398165557),(1556,139654890193016),(1557,103367511445551387431854150),(1558,93694961032856553415680025),(1559,8560194570494699421841),(1560,2150158270771006118236879430336518),(1561,28319437831028782846133358319997957222068501495828),(1563,136352327540800),(1564,7261394823392441142168785481310263),(1566,3088727),(1569,93091568025197764837482537),(1570,1026913077574344741),(1571,819747499278802997),(1574,15705350341),(1575,93091568020694714965852189),(1576,762607638485752462089067536425),(1578,19275915448145364442792380209073258516),(1579,36573732681995178113146921),(1580,819738703185780789),(1581,1026922973514604573),(1582,11437445230550093045801),(1583,1026915276597567525),(1584,693273020434064475570141577233),(1585,2231322579062277784232364159156265),(1587,855787295844057244),(1588,837755300986986549),(1589,930967483902603383739142045721),(1591,1148518521636069520),(1592,1058450378654703789),(1593,1058450378587480221),(1594,7969898756287098986644),(1595,9298190436981158461564),(1596,1135033012326801532),(1597,756688308402593845),(1598,1135043460841013357),(1599,930967483902603376592316465193),(1601,930967483902535827544567259161),(1603,7121204412059384684677),(1604,1148524020133920928),(1605,108203214782563847118823462),(1606,1612358492500041766),(1607,1764762774112797123438590556241924),(1608,12215083159),(1611,732891031327367254858969456648),(1612,797232803100295327),(1613,1058473471150235812),(1614,756688304644497463),(1615,13245293718063838445590),(1616,11474406286987721490454),(1617,1582191373794258791633498526580740),(1618,139102986444987),(1619,12101501001654193168409),(1620,2190755283370137787889277928316969),(1621,99517144924293),(1622,103366241132707),(1623,2695465),(1624,742796666782169733297973993489),(1625,732891937394475107832152924165),(1626,7261835531557584025568037801631780),(1627,89463204128345290686365721),(1628,138555109081185),(1629,11363649245956488470569),(1632,15938473325626191806500),(1633,60453338452211517986381972),(1636,255041944922841808748360679444),(1637,84930839253571485024460808),(1639,12282282136),(1643,1139541013222031412),(1644,129757741424773),(1645,732891635790277062173288349721),(1646,13134568225872584024105),(1647,2941237),(1648,9187343339895665401881),(1650,10330573028832560971783),(1651,1117023015084687404),(1652,777463219122592087540249108499),(1653,12618577314011329257494),(1654,9297978751853001121845),(1659,9924807708507631837218),(1661,1135006622973657132),(1663,846776247359053957),(1665,15237560108917600051250),(1666,1139514621720789020),(1667,732891938021731961982089986073),(1668,107598678076773038303813667),(1669,59489240989732973237601372340115283993),(1670,732891937394493123879929782280),(1671,12396644407632099581968),(1672,138554170245244),(1673,140200686051494),(1674,93696104717478324525588505),(1675,732891939054749633958316810245),(1676,732891937394538163725098360867),(1677,15237542078024470020118),(1678,125906229436460),(1679,869298635421351964),(1681,1135012671696379957),(1682,386269332112014665571836854288),(1684,107598678072269438676475945),(1685,119686534117683002794442758),(1687,100617462030484),(1690,1116991674909138969),(1691,8265010643660253265948),(1693,106115020071060),(1694,13134644787066249257001),(1695,140203504681135),(1696,13245293721362440577094),(1697,11474406290286323621910),(1698,36573474423075646063558681),(1699,35062649252997782615466025),(1700,7261870194180952373618037546737705),(1701,309515537412151857676001026056),(1703,2150175607069896720337866078683142),(1705,257522661221276436268543451161),(1708,1139514622123278364),(1709,16783288479585856710620094892066676758),(1710,139103993372892),(1711,93392213042092835504160793),(1712,16712007905),(1714,12282282143),(1715,16980476101),(1716,10920801290145732263961),(1718,1044961021121700003),(1720,2231322579063310946032723608133657),(1722,1139536612759609513),(1723,89463204128343641418924057),(1724,17281749012667219031494766579553607688),(1725,777463219196379063835288641562),(1726,1349332573044153710279585373461421762084544518),(1727,2040033),(1728,15237542081323072151622),(1729,125906699329699),(1730,13023932792477925957702),(1731,16980476121),(1732,693275741144415474181533311001),(1733,1139516821147672728),(1735,881448370804924729788667109449),(1736,732891937394529156525843619848),(1741,99135717634043377827258376),(1742,1044943426788049029),(1743,89464237146016167670128678),(1744,16711983273),(1745,128452168759698135313883144),(1746,140200014782623),(1747,2150185509078721673959301611405318),(1748,59156893081821415007425472583243833380),(1749,7121204404911619604625),(1750,855784545655701656),(1751,255041944922841821393214185492),(1752,138555109081153),(1753,846806301352297986226297430086),(1755,15906676909),(1756,1139529466135158937),(1757,2109625641027444606211373473775638),(1758,972885832146034824),(1759,257522661221276436268543426585),(1760,8782501262124290380177451448999944),(1761,2039897),(1763,140200014766233),(1764,9150431803264070909976),(1765,20106967047814817423504619951154987044),(1766,972877036053012616),(1768,1067482317055287450),(1769,103367511472574634463518793),(1770,12483272762),(1772,1459221259950268425),(1773,140200686092471),(1775,8449446548206787207213),(1777,107598382910851808959569961),(1779,59156893081820205970776774724108591140),(1781,1032479775680781190503667769380),(1783,1135012669683114037),(1784,864757654881828889),(1785,70125076996477583451422852),(1786,105563384717376),(1787,972864940955304072),(1788,7969817686545936883848),(1789,22972247214591635689095172),(1790,89767206749940588617596984),(1791,139654889996384),(1792,864791195288018997),(1793,864783497632882741),(1794,59156893081821415007425472583042367508),(1795,6572263317709879471558744112275506),(1799,10403119255),(1800,8560194579840548241553),(1801,20273079950280167372304651842767740978),(1802,240188780772654427937049911321),(1803,13208400242012121243686),(1806,118759403888793),(1807,864790090273464345),(1808,13134604257418516668452),(1812,819747494983802905),(1815,139104060088493),(1816,1144013822497169534),(1817,125907571744937),(1818,815244452360814616),(1822,1135006073687089211),(1823,819754099502686233),(1825,765104375006768962043948638231),(1827,140200014897321),(1828,1116992775226073113),(1831,815240603197677592),(1832,1603338098971156525),(1833,7379508369780556374041),(1834,9408960979462403858485),(1835,102816619552937),(1836,106115422937254),(1837,1638599),(1839,139103993372860),(1840,3800421132487614603289),(1841,15237474524030059462678),(1846,1117018613012013176),(1848,107598678076772488548261924),(1850,114912388489360),(1851,139653681873022),(1852,16782984223636575101623001793100513305),(1854,7969813187894178947217),(1855,99135717674576323759620164),(1859,1058449279075852442),(1860,7626661416522473662848391411335193),(1861,1139547060871594104),(1864,136355146989688),(1865,13909376508015984435222),(1867,56826413392396192471875724),(1869,693275741697817789794676293649),(1870,1031427680908894356),(1873,2068969203979851894350259825983492),(1875,10367340416192292880404),(1876,90673421260580225223573545),(1877,16980222140),(1878,13134644787616005259300),(1879,125357748199465),(1880,13171245515396144726036),(1882,138551351017593),(1883,136352327770232),(1884,864790092622274601),(1885,16644571261),(1886,139654620749944),(1887,1031445275443699845),(1888,12618104422856315822087),(1890,977366891315003420),(1892,1116992766971650089),(1895,16712007879),(1897,3800484178484351377453),(1898,267426182052009765736313929769),(1899,11400551756698472751126),(1900,12618036870511575359561),(1901,138550545686645),(1902,1067479018654507072),(1903,20106967047813607907191011838309670937),(1904,732891939054745133107468615688),(1905,32644797613767974376046633),(1906,732891937394511141577309847560),(1907,89464347826474012186386440),(1908,139104060186811),(1909,1139516820744904867),(1911,51180409762775086089909533531787526169),(1915,104465886855320),(1917,16980025501),(1918,10604470301),(1919,123615100264523036400721926),(1920,1139516821349032106),(1922,1139516821349032090),(1923,762606125114846136958980431892),(1924,93696215524046854884311065),(1925,99135717674576324699168836),(1926,15237474523479364001817),(1929,1139547057784029212),(1931,139103926198300),(1932,1135035763789889564),(1933,1134996177076527228),(1934,93091014645396300601139245),(1935,9335169500120177639452),(1937,756693258285949060),(1938,1026932878649893001),(1940,107598678076771388835045412),(1941,125357748330601),(1942,129660541032841276372975624),(1944,120960775135253),(1945,3800484175185883602989),(1952,16980418765),(1954,1144053406190903422),(1955,139104060137645),(1958,1338772745269375909803418336673796),(1959,127558718169252),(1961,1026915284315185189),(1962,16979959965),(1964,16980418785),(1965,12214788199),(1967,16980476138),(1968,1139539913710534820),(1973,6752301060730723270792),(1974,972865490711093381),(1977,13208364209366676987945),(1978,136902083084312),(1980,138551350796352),(1981,1139539363417817152),(1982,1139541013222129728),(1983,125906229338245),(1984,105561103065152),(1985,90672277539926908315402269),(1986,972878135094853780),(1987,16980459708),(1988,93091014645395750912434217),(1990,1139541010738946112),(1991,10805772439),(1992,8449581673792694198408),(1994,864780199165861952),(1998,139652473274488),(1999,125906229436456),(2001,1139538814198841509),(2002,1116998272918429737),(2004,9150616488240846372984),(2006,10920936398135492943908),(2011,1630311),(2012,1144051209113960601),(2013,1144053402029096988),(2014,139650862661729),(2018,9187343339895195615257),(2019,1116976274834137129),(2020,102262634897459),(2021,99516875636776),(2022,99517145063468),(2023,6678464537692284977180),(2024,1116992224464142376),(2026,1116992225001382008),(2029,774649375430483991),(2030,12215050385),(2031,9335119983066949713964),(2032,9150409312211687211128),(2034,136345952133193),(2035,564567156213797136540489695380),(2036,31133566376635756515336233),(2037,990910678767444101),(2041,1135006622772535420),(2043,1134975279509479447),(2044,2352913036724418733614780240830486),(2046,109962437927015),(2050,123158724812825),(2052,66496823744058005491163273),(2054,103366375415960),(2061,16711983305),(2062,1116958681976741911),(2063,3456776136164825906999493341162072378068566020),(2065,93089501971846010809516037),(2066,94905362591999278646140963),(2067,51989418621146989787971624),(2068,100059920670745),(2070,19275591006346104293335960376427356180),(2073,16040960204),(2082,1144017671593205886),(2083,140200283398310),(2084,102266795630643),(2089,13208945173718607781929),(2090,125907236135076),(2091,164716274055689075976741813670809335906329),(2093,4848048047966142291586137914269721),(2095,129661648049189520411271190),(2097,138546518949953),(2099,124825391300854247319855129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462495 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac117821b10ad 0x78a184c0c10612 0x46424d82eb0f02 0x1dcc3bf873b08b2) (w 0x1eec3dc81990346 0x35c18b8a4b1742 0xb3447d8c69130e 0x2b242418af10852)) (q (w 0x272c4d789df200a 0x2554358821f0182 0x26f402686170016 0x292446c80691236) (w 0x1b8c6ff871113de 0x406c0f1c0530ebe 0xb36029871113de 0x27bc1668b0d09f5))) (q (q (w 0xb3618480530e22 0x30b458987d7196d 0x28f43de879b1b82 0x13435888311076) (w 0x27d40d64309862a 0x5d44c384230542 0xc246f18463058e 0x11cc06b88fb1a6e)) (q (w 0xac44e588ad01fa 0x193c1c587070182 0xb344f582070c16 0x13410f800b12aa) (w 0x277c034891b137a 0x292446c88a3200a 0x1b8c6ff871113de 0x32220bac0530ebe)))) (q (q (q (w 0x352c5ed82eb0332 0x23ec1e680d7035b 0x40140ba896f15e2 0x27ac103821f0182) (w 0x1340058955059a 0x1a448d88a3137a 0x1c444f78a4911b2 0x14c3af86e31bfe)) (q (w 0x25bc1ea880e82eb 0x1e6c5898bb1130e 0x20c441d8a430f7a 0x27ac103817516c2) (w 0x1a448d80c1059a 0x1b8c6ff875f043e 0x27bc00589550d62 0x6b20bac0530e22))) (q (q (w 0x13430d89eb040e 0x23ec4de81e3079a 0x2bc4368852b0a92 0x1a448d80c10da6) (w 0x23640058955043e 0x37fc38889ef1492 0x334029875f0dc6 0x401423940c182ea)) (q (w 0x90417f846917ce 0x3b8465b8de31a12 0x2f943dc873b146a 0x272c4d7864f040e) (w 0x5d406686b1043e 0x2c4aa80c112de 0x246c4de804d0c2e 0x27bc52488d900d2))))) (q (q (q (q (w 0x27aa0d6c0530e22 0x27bc45181ad0072 0x78c0d6c0530e22 0x406c1b489ea83c7) (w 0x3044b781ad03c6 0x2c4aa8175019a 0x246c029871113de 0xe04466400b80d2)) (q (w 0x18f42e64053870e 0x1762034c5e71156 0x2722060c4e709d6 0x14cc6e941758a42) (w 0x78e29f8ba2835b 0x26e410fc5e11391 0x1afc40f87f68543 0x1c2458789da858f))) (q (q (w 0xb1e1638b3b020a 0x33409b80650541 0x2a844c083b1065e 0x14ac56d81d31266) (w 0x1c7436689d70016 0x25a41b783150e22 0x211c3de86ad058e 0x17ec0608a4310ce)) (q (w 0x44eb42a18102 0x1c4438489b90016 0x2041c381e3157a 0x226a163c5fb0d5a) (w 0xb360e98c890506 0xb344b4836f043d 0xb1c46986ad0102 0xb3438489da859b)))) (q (q (q (w 0x18ac4dc871d0016 0x219c16388d30542 0x2042fd80c11486 0x1a4c5ee89808543) (w 0x2b6c49982f71726 0x24541c2871113ae 0x1ab427584e50542 0x290c42888470f7a)) (q (w 0xa8604085fb0182 0xa84166c71f132d 0x16943488b848543 0x24546238969040e) (w 0x2c1f78b511bb6 0x1c744eb89db132e 0x234c38887090e3e 0x139c72882c71266))) (q (q (w 0x2b8c423879b09d6 0x3045218867107e 0x20415089cf0bea 0xc261e48a568543) (w 0x234c4b48695132d 0xe1c1b78381122a 0xda638489db070a 0x10a4380858f1675)) (q (w 0xfc55589b88703 0x14a413c821f01e6 0x204439d88691392 0x7fc3d987b91436) (w 0x371c43f893318a2 0xbac1d38381122a 0x2042148c8908aa 0x1a9435684e909ce)))))) (q (q (q (q (q (w 0x276c2fd83690542 0x9ba10fc1d30e12 0x278c12281ff0a56 0x21fc1d389151266) (w 0x116422a82eb1676 0x2904619426f86d2 0x116c06683a7065e 0x318c48a8b3b1b56)) (q (w 0x139c13784031086 0xa8435286ad09d6 0x9be1b4870913b6 0x1f1c3c285291391) (w 0x139c040840310e6 0x9bc079836909d2 0xe063cb8b1684df 0x2454499824518a2))) (q (q (w 0x115459d887f074e 0x1a94356826f08b2 0x9be2fd83690542 0x9bc2c7842d0e01) (w 0x25a40e9870913b6 0x2b6c4eb421f843e 0x275a137c7111266 0x273c56d838b8e22)) (q (w 0x26045a188f48927 0xf2c1d883c913ae 0x26e4454849889f7 0x23d43f589b71c0e) (w 0x28cc06680d71dfe 0x1394249893309f6 0x1ab44d584b7114a 0x16d44e785bd0d4a)))) (q (q (q (w 0x21c43de83690542 0x234c163886f0efe 0x124e2fd84e7043e 0xcb441b820b1e99) (w 0x24c45284fb18a2 0x124c13786ad1356 0x21c452187bd0bbe 0x87c46982c710ce)) (q (w 0x1a9427584e70102 0xa842da89cf0b7a 0x87e16685fb06d2 0x6b60d68c3d0bc1) (w 0x87e10f871d0015 0x204427484e702e9 0x27246a080c082eb 0x3d642f889cf0b6a))) (q (q (w 0x20427484e71ac2 0x306a137c21f13a6 0x139c272804d0c0a 0x1c3400542a189d2) (w 0x24ca137c9d704de 0x2b8c2148e51182a 0x3046b8883f12d2 0x273c2f889b90b6a)) (q (w 0x265c6d086d11576 0x2924469851f1392 0x13a42758081122a 0x30610f89d313b6) (w 0x2041508a4911a5 0x26e2150c21f13a6 0x87c4e982a10606 0x275c13780c11392))))) (q (q (q (q (w 0x30610f89d31b86 0x9be10f86d313a5 0x9bc10f854513a5 0x9bc38b800a84df) (w 0x337c7b940c18182 0x35fc005426f9976 0x276c163c70d0543 0x234c1c189150b3e)) (q (w 0x306060821f13a6 0x302166cbad0015 0x30610f89d31492 0x1d9c349421f912e) (w 0x2d144c643698f72 0x401460e8ca68927 0x26e46bf800b1392 0x13a427380810c3a))) (q (q (w 0x24540608a4911a6 0x153c005421f843e 0x87e10f86d089f7 0x87c4e985331391) (w 0x1b340ba88668a53 0x274c1c286ad0102 0x274c30c8529043e 0x1c744e94529843e)) (q (w 0x1c7c4e9454f843e 0x289c1c545a5843e 0x87c4e9854f0016 0x2040ba88508b93) (w 0x87c4e989c90a66 0x2cb46448e7c82eb 0x3b7a33ec7f90a8e 0xbac33e88d3070e)))) (q (q (q (w 0x272429981750d26 0x1bbc47a83d91302 0x275c59985711162 0x1914384871113b6) (w 0x13ac27280810b92 0x14a448a86ad0182 0x274c309854f0016 0x5d62d28997043e)) (q (w 0x20cfc621033d 0x274c38e800b0e12 0x60ba89b9043e 0x2a10fc5430015) (w 0x151400541cd839a 0x14a62a9800a89cb 0x2a2a1c5710015 0x15e400545458a8e))) (q (q (w 0x72e0e5800a8a8f 0x2a0e3c1c70015 0x13fc005454f8ae6 0x154e2ba800a89ff) (w 0x2a2b7c56f0015 0x168400545718b1e 0x15d62d1800a8ae7 0x2a281c5030015)) (q (w 0x140400545798b4e 0x15462a8800a8a03 0x2a0e9c1d30015 0x6fc00541c18382) (w 0x6ee0dd800a837f 0x2a0eac1d50015 0x16cc00541d183a2 0x16862d5800a8b1f))))))) (q (q (q (q (q (q (w 0x2a2d1c5ad0015 0x16c400545a58b5e 0x16462ca85908017 0x772282c5950a09) (w 0x1b8c1ab41dd8b2a 0x16562a58fea86af 0x3c722d3c37d1f11 0xdb461645ab877a)) (q (w 0x16be35987528b5b 0x6ba2d8c10b0d19 0xdb440a41af8a76 0x172636185e08b67) (w 0x374a2f0c3831b11 0x14ec5c3467d8d86 0x12b636184ac8d1b 0x28622f2c6530bc9))) (q (q (w 0x18144e046bf8d5e 0x6b636181ac8c0b 0x39e2372c6b31bcd 0xdb459047538712) (w 0x1e361b6902c8ebf 0x6c22b4c3830ad1 0x6742c341b18706 0x4ae193812a833b)) (q (w 0x14222c3c6c5203d 0x74c2c74509876e 0x150c37747f78aa2 0x1fe2407c3eb0ff3) (w 0x253c1f588158e3a 0x228c4e940018002 0x207a42bc001103f 0x207e42b89970e3e)))) (q (q (q (w 0x349242bc80f132d 0x150c2bf88d31c2a 0x23c27484e717ae 0x12e425b80930122) (w 0x15840ba894f0976 0x26e43778897122a 0x20544e9408f903e 0x1c8c150408f811e)) (q (w 0xfac4cb89d30123 0x26e40ba894f011e 0xfac4cb871f103e 0x26e40ba894f011e) (w 0x204433e408f903e 0x289432f8f868127 0x12de4cb817587d6 0x1c7c25cc2a113a5))) (q (q (w 0x23c060894f10ae 0x439089968977 0x2aec48a40018976 0x23c2fe85ff1372) (w 0x274a273c00113a6 0x12da40fc0010da2 0x23c060894f0e46 0xc0c4e944b78976)) (q (w 0x12dc40f86250002 0xfac6ed4857811e 0x1c8c6b8899712d2 0x1c344ed8a4911a6) (w 0x13a4275862d1372 0x44e980c1129e 0x12dc4e785b5103e 0x272404784bb09ce))))) (q (q (q (q (w 0x12e41c5800190ae 0x3061c78bae811f 0x12d21c5c56f0b1d 0x1c5c04744b78b96) (w 0xa2a000c00113ae 0x2f044ff825b0896 0x2a047c61f044e 0x29225cc50303aa)) (q (w 0x2bf438144bb8382 0x114c22a83050a0e 0x21fa273c3eb144a 0x13a622a845b084e) (w 0x1772275c503095d 0x2dfa1a5c6a50696 0x357c23e4507988e 0x207e1c182f703fe))) (q (q (w 0x215e17b8d5f0655 0x3262440c14d01e1 0xfac19d48998142 0x229630989129143) (w 0x992455c25b1401 0x41a7426583d2 0x22b60008be6869f 0x1f5a469c0011711)) (q (w 0x439847d78002 0x200e00088028e63 0x1cfa46ac0011945 0x404a473f8002) (w 0x1d560008754812b 0x1cd23acc0010eb1 0x43e647358002 0x12f600084bc8f9b)))) (q (q (q (w 0x15b2393c0010e4d 0x454b456d8002 0x105e000841691b3 0x34aa0d9c0010365) (w 0x464748dd8002 0x106e000841a91eb 0x369a396c0010e59 0x400648fb8002)) (q (w 0x161e0008586801b 0x193248ac0011451 0x42be464d8002 0x246e0008c308afb) (w 0x2b235ac0010d69 0x428440ad8002 0x600080888a13 0x1cc2044c0ab0365))) (q (q (w 0x139436741b38e56 0x3d042a18ad89267 0x199432f8e769273 0x25562a186eb129f) (w 0x25a637587230a85 0x200a4b7c0e91629 0x2606236897f8fd2 0x329a4c3c3eb0671)) (q (w 0x164a4c5ccb7195e 0x35c40f49978326 0xe0c17b898a903f 0x51c003499d83fe) (w 0x14cc4f442a98552 0x1b604c806c9357 0x3a44d7ca6d067d 0x114c0ea841e936f)))))) (q (q (q (q (q (w 0xe5a20fc3d516e6 0x2a420487270286 0x13340088295001a 0x26c415a82b91bc6) (w 0x1f2c39d87a9146a 0x169c18b87b30f72 0x2a6103837d1472 0x29320a1c2e10149)) (q (w 0x2a8c77044098db6 0x292393c3150102 0x50a4dcc1c103aa 0xb2416180b5030e) (w 0x21fc42184528287 0x168a161c1c103aa 0x15c438042c98326 0x270672d85e6937b))) (q (q (w 0x114c22a81c11675 0x4ec09f89149393 0x22dc0ea80029397 0x274659d8458939f) (w 0x2cea0c7c18f0b21 0x28e22984550146 0x1b5a4e9cd4f0cf9 0x72c05246d789f6)) (q (w 0x276e1068af293af 0xcaa4efc5430dd5 0x139200bc019002e 0x278e36980198e2e) (w 0x2abc28b8e31130d 0x3ef436989e3140e 0x28124f5c6d309ca 0x27be4f589a70e3e)))) (q (q (q (w 0x27ae4f587111409 0x41144f583eb140d 0x32ac00349eb93de 0x27c6459867e93df) (w 0xb740b488b30621 0x22ac30f88bf1aca 0x208c377416984b6 0x22ae38f89a68623)) (q (w 0x269a459c607123d 0x11c77348bf9666 0x27ce0408bfa923f 0x1b32500c2091965) (w 0x2ad41884a0f97f2 0x1ce465d4311934e 0x2846397872c8e73 0x2f8a50ccb5d026d))) (q (q (w 0x106a102c20501b2 0x301408c875f0156 0x35c51987bb0ee6 0x3962055c34d05a2) (w 0x2ed4302434d84b6 0x106e1bb82031a7a 0x289e40c822b1609 0x22608b80890231)) (q (w 0x273c0e08b3b08a5 0x32b451349cf8006 0x1942a58136944f 0xf7c1f5897a9453) (w 0x21661148858946f 0x130251fcb3311c9 0xc145ae44df89be 0x1d0e07e8742860b))))) (q (q (q (q (w 0x239a526c1010a45 0x154463a4a27944e 0x396072898694b3 0x239477588191f9e) (w 0xf7e1ef87f894f7 0x16e073805b025d 0x2f245ce80bd0625 0xa942608669006e)) (q (w 0xf8423f80830056 0x7fc30c8b7e806f 0xc4e281858e854b 0x2a543c25b0eb9) (w 0x292548c1d10a06 0xac41fd4a978a06 0x94c24183629547 0x6fc052416982d2))) (q (q (w 0x85c56041bf83a2 0x1bce2a186f29557 0x3c602e806501e1 0x146c73a80bd026d) (w 0x2ae672d8aa69563 0x586144812502c1 0x2b2638e870d1409 0x1c2456cc711140d)) (q (w 0x151257bcc2915e3 0x2a1c34384bf0a0a 0x9c0118057026e 0x26c50f83c7000e) (w 0x27fc2148893039e 0x15e21286ea8047 0x38c09b8ac90a89 0x188c1a6800307fe)))) (q (q (q (w 0x1a1c31e805713aa 0x10a401182131442 0x73c04d8a8f13fe 0x224a011ca171126) (w 0x8e011805780be 0x287c01180570511 0xec441e402384b6 0xd36073884880af)) (q (w 0x39c1e3c70b100d 0x27a464689e0884b 0x1da45548130897f 0x37e459d468796ba) (w 0xc14092476988b2 0x10962128b1c824b 0xf1e5688695078d 0x4141ad8b6d0149))) (q (q (w 0xf1c02c812d107b 0x1a5412b8253084a 0xd921e3ca49024a 0xc0b08b3b0896) (w 0x95c41e4003824a 0xf1c00141618006 0x1942a8813486cb 0x17c1408c0c878f)) (q (w 0x15f2001c003024a 0xd942a24425a04a 0x4940b08003026a 0x49638689048007) (w 0x9f402f88b706b9 0x2bb458e41618006 0x2bd45ae8161025a 0x2d740b081350a9a)))))))) (q (q (q (q (q (q (q (w 0x85c04e416195ea 0x12440118a4915a2 0xd6c1478003004e 0x5840828b3b0ed2) (w 0x5860948127026e 0x1c342a243658a9a 0x1a54502416182c2 0x1dea0b0c36502c2)) (q (w 0xf646144365862e 0x7ac0f4839d208e 0x4b20f5c41d0006 0x1a1a096caf516ba) (w 0x2b44013854b1cae 0x5844e1800303d6 0x270c0938a2883d7 0x15c49f412782c2))) (q (q (w 0x49c0668b1d0426 0x39b44fb86b30046 0xc7e8895b062e 0x29240f5898d04d6) (w 0x49c364809c824f 0x58600182170046 0x7ae0e98545026d 0x84e232865b0fe9)) (q (w 0x8c00182290139 0x49a225c1270d92 0x16440e9457d8e12 0x414214870108b2) (w 0x584403842906ba 0x9fc142844b0afa 0x14642c741618006 0xc5c02b428583a6)))) (q (q (q (w 0x112e3648ac880af 0x10a45cf4519824e 0x2dc425382850a32 0x2232142c54b0006) (w 0x3edc2a584af0a06 0x344c56440238046 0x9fc0b082850046 0x8e09386c90006)) (q (w 0xc0f4889b1539 0xa3c1ad8b6c82c3 0x4b40828b3b014a 0x2ba40018007004e) (w 0xe094802302c2 0x4d2011c0590521 0xc047b541298a8a 0x395c02f80a4825b))) (q (q (w 0x1c8c1664161826e 0xa164f280031336 0x762147c1ef000d 0xd7a0ecc2850006) (w 0xe62142c137113e 0xe5a148c3930d46 0x256a180c6a50d42 0x4e446c435b8e42)) (q (w 0x8a40154393827e 0x29241ad439988fe 0x15146de85d286b7 0x1f342c545198c7e) (w 0x162e38f895a8afb 0xd6c38f82cd12b5 0x330c2a5813086b7 0x4140748361030e))))) (q (q (q (q (w 0x8ac10c8006830f 0x150c5b8851a8cb7 0x396c2f646878a8a 0x4dc05e858e8d2b) (w 0x94c2108c6e8d47 0x268c3878a0509fa 0x27412d4421824e 0x16411082890046)) (q (w 0x268c3878a0502b2 0x31ba011c5bf024e 0x281458e839900fa 0x49c4d184210e1e) (w 0x8e01189f700b2 0x37dc015807d0149 0x8c2a58b1d08ee 0x2b4402c8221025a))) (q (q (w 0x3db2011c9210842 0x2eaa02cc1d10a8a 0x248402c807d824e 0x268c3878a0518de) (w 0x39fa02cc921024e 0x174c40b84630ec6 0x120c5e2863f02d2 0xa2454781ef1416)) (q (w 0x31bc02f8fe5208e 0x27b45c1412d83b2 0x4b428c8bc482b3 0x2fc4e1809d03de) (w 0xa3427781590512 0x391c8238c6f00be 0x49c4d1870f140a 0x15e3598056813b)))) (q (q (q (w 0x11e470e80cd06b6 0x56404e854b1452 0x13bc05f8ad1131a 0x3f841468289208e) (w 0x31bc02f8e47127e 0x49c4d1870f140a 0x28147f09046813b 0x2fe09389a30e1e)) (q (w 0x8c49080590139 0x2761fd8e8a80b3 0x1694375850109e5 0x1c8c0e8809d0a8e) (w 0x1bec4d187191406 0x31bc3ae8b9f0c5e 0x268c3878a0504a6 0x1c8c2a2409d824e))) (q (q (w 0x5a639181d082b3 0x15c0668159026e 0x31bc02f898d013a 0x268c1ad870f140a) (w 0x24fc73689f7024e 0x28140b48c6e813b 0x56609389a30e1e 0x56409b807d0a89)) (q (w 0x3f4404e8ad1004e 0x31bc02f802300b2 0x49c4d1870f140a 0x1c8c2a8407d9242) (w 0x1acc1d489c30962 0xd6c4fb8fb70ca6 0x96c13e827f0052 0x2fc7e88e6d0476)))))) (q (q (q (q (q (w 0x1640f8807d208e 0x268c3878a0503b2 0x8c49f8921024e 0xdfc28f8a048047) (w 0x3c7c4e740598e1e 0xc5c199870d01ae 0x1f64ad83b10d66 0x276490802304b9)) (q (w 0x109c45b8b3b185d 0x2fe12d862113fe 0x96c093cd651675 0x5a60148bd482b3) (w 0xcfa0ecc023199d 0x94c13d825d8cba 0x256c13fc1d904fb 0x237c49089a300b2))) (q (q (w 0x9fc490428d8046 0x281454a8b0684ff 0xe662138a030e0e 0x1086583819314cd) (w 0xd840c985430b49 0x13b433285d488ef 0x39444fb84771cea 0x7042ef883f15c6)) (q (w 0x1084502870d0cf2 0x12444f284830732 0xa0c04085fd084e 0xc3459d823b04f6) (w 0x256c6b28307127e 0x24841468b3b04fe 0x108459d427f813a 0x2632146cb75140a)))) (q (q (q (w 0x20ec16b87bd00fa 0x1f61938e51041a 0x385a093c1271241 0x20c45218afb0cea) (w 0x20403e8e51140a 0x27dc42c8ad080fb 0x9ec450895b00fa 0xa34093823b04a6)) (q (w 0x237c4908307127e 0x9fc4e1809d0046 0x256c13e8cce80fb 0x248403e89a300b2) (w 0x27ba03ec02311be 0x256c12981278cba 0x8c46f89a300b2 0x1660118ccf1242))) (q (q (w 0x97449080231525 0x10a4564425d9fa2 0x9f60ea845884f7 0x9fe13e84bb08b1) (w 0x15c4fb8a730dd5 0xf64480898d01ae 0xa364e7854307e2 0xe7c228818318cd)) (q (w 0x29cc540439987b2 0x15c4fb8ad11cda 0x240406b8399131a 0x24fc4ad825311be) (w 0xfc456f84508733 0x24fc146827b0732 0x3af4501895b11be 0x3e3c1b0428d84ae))))) (q (q (q (q (w 0x273c13d84510733 0x3af4501828d07de 0x27403e805903b2 0x299c011c9210046) (w 0x64c583409d80b2 0x8c052809d04f7 0x24840ec805904ae 0xa3604c8590813b)) (q (w 0x10a404e827f0e02 0x95c02c807d0046 0x97402cc92103b2 0x3f4432e833880fb) (w 0x109204ec92115c2 0x1d403981d9863a 0x15142a785a284af 0x1534462425d838e))) (q (q (w 0x10961c184218da6 0x24ec62f86b3189e 0xcac06b842088a3 0x2634652892d06fa) (w 0x108662f893f08a2 0x24ac1f886491259 0x1ef42108d5911ce 0x19141d38cdd1076)) (q (w 0x24c2228c93b0dd2 0x24b446288a31ad2 0x118c2a68db888ef 0x155449886111bc6) (w 0x1ee439d8a3508ee 0x24ac1f8892d0b4e 0x24fc3228d5911ce 0x11de2288c5f1276)))) (q (q (q (w 0x1ee451a8b1f0da1 0x23d429a811888f3 0x9d416582ff126e 0x24c40268469196e) (w 0x1b442f8861d1a12 0x292446280d708f2 0x1dcc39d8a35084a 0x11dc21087bb0f72)) (q (w 0xe9c4978c5f08a2 0x1acc49f86e90c8a 0x16c44a144219276 0x225c49f44258e1e) (w 0x1096212893e88a3 0x120c2d98c2b0001 0x7f423284e5126e 0x1dcc51a8e71163e))) (q (q (w 0x1ee449888111486 0x18b429587b30f76 0x409c36886d3065e 0x239c18b80d7058e) (w 0x24b41ec83f11256 0xe9c49788c5084a 0x1acc040893f0c8a 0x108448384511276)) (q (w 0x2314524893e8003 0x177408088d28843 0x20445218d1b1856 0x6542c844258d8e) (w 0x24fa23bc6fd08a3 0x197c7ef44798542 0xfac7d188a08963 0xfc425886ec8977))))))) (q (q (q (q (q (q (w 0x1d8c6cd893689df 0x12ec49385e10ee2 0x14ac49884f9009a 0x1b4436980390c4e) (w 0x13bc47384790842 0x24fc6d08907127e 0x2ca4386894289df 0x1e3420183a708a6)) (q (w 0x24ec35985311532 0x35c23c81a709de 0x24da279c9370842 0x2f943dd87730b66) (w 0x11e406b84f3120e 0x13ce21084ef1276 0x13ce2798b3311cd 0x1bac41585610b39))) (q (q (w 0xcbc2c180010f76 0x250c8138a671bb6 0x35c18b83b3058e 0x24ac49884f9034e) (w 0x2b9c16b862d11ce 0x11e4210810b04d6 0x1b44277893b0d66 0x13cc49486d30a56)) (q (w 0x15244984001927e 0x250c6ed83a70362 0x24fc27989290da6 0x448384ef1ea6) (w 0x1c342108479034e 0x6599847911ce 0x1b4c37785170679 0x449383eb127e)))) (q (q (q (w 0x10860778ac28003 0x4496872308f1 0x250438b84788003 0x9144f940018002) (w 0x34446a847288f3 0x34439644ef8e5a 0x262c5f1827505fe 0x8143cd804d0c2e)) (q (w 0xdb465387fd0f7a 0x13f6388894089e7 0x2d2228cc001168a 0x285c19f80e91526) (w 0x169e25889de8aab 0x2f3409b900918dd 0xfec071825d038e 0xfee2a285430ff2))) (q (q (w 0xc6418d80170995 0x132e19686e51b52 0x300a2eacf411269 0x18460838e0f0142) (w 0x17642ee82d30495 0x8ec645825a8497 0x438f892c8c3b 0x15140838b068c5b)) (q (w 0x163c0e983988c93 0x277c2b884d70c92 0x1c442b7894114ce 0x18b421480010e3a) (w 0x192638e89de8733 0x18b40008afb0c7a 0xe64000893509fa 0x12c625886ea8733))))) (q (q (q (q (w 0x250c316c7090001 0x1c144a143998732 0x6160c284528dcb 0x109c45b85931521) (w 0x74c2a884550852 0x18641c78d06884f 0x1aec3018a6e8e43 0x3c00a82748ed3)) (q (w 0x27cc168824c801f 0xc5407e8bdf1e1a 0x24da126ca3d06de 0x6b2168c0010a66) (w 0x8409941ad8b06 0xe6428984d90902 0x1bf422886fe8ef7 0x1ff638f80008feb))) (q (q (w 0x201e28d871d0a89 0x334403850b0ef5 0x1b3443887bd1466 0x24b4557892706de) (w 0x1aac37783a70ffa 0xe6449486bb0b7e 0x4309849105a2 0x1dec258893a8ef7)) (q (w 0x1dee558858e8963 0x241c57084210679 0x201e4218bce8843 0x20ae0008b3309f9) (w 0x2bba320c6410bd9 0x146c23883410a32 0x73410f80ed0a9e 0x18d42ea4519924e)))) (q (q (q (w 0x1864300893b120e 0x1ff449680010c1a 0x1c7400045d59286 0x231425885430c6b) (w 0x21c43de8a3301ae 0x2ccc47385d50d9a 0x1ab43fe892d0d76 0xe64494800106de)) (q (w 0x12c649882d10c5a 0x17564a087110001 0x1c742d344b18962 0x169e00084fd0002) (w 0x168c2c78571152d 0x3c4257483d9372 0x19bc2e584ff0a36 0x3b544838fb71a7e))) (q (q (w 0x191441e88b10856 0x1c7410f854313be 0x169c49d85d51666 0xdbc31689430962) (w 0x24a40008327062a 0x3c63fe892d0732 0x28421585910e05 0x2640c488068963)) (q (w 0xfac27387030b22 0x164437e44b18962 0x3aac49a863d0ff2 0x24b421683eb144a) (w 0x12c44fa44e78ffa 0x3aac49a863d09ce 0x24b41f58a250ff2 0x18450c44b18ffa)))))) (q (q (q (q (q (w 0x203c27e44e781d2 0x249c3fe892d0002 0x4da078c63501e2 0x2a8227ec55103a6) (w 0x14644734305860a 0x1ff449683bb076a 0x1fe22d3c0f1074e 0x425889430e16)) (q (w 0x24aa258c0f1074e 0x239c1d989350816 0x250c3768b331d56 0x24b400087f90e16) (w 0x249c07883a70ffa 0x10b42c8440b8962 0x27f2258c6fd0dfe 0x3c41d383270a32))) (q (q (w 0x25042d3892b0846 0x14663fe892d0816 0x249c1e6882b11cd 0x3c43fe892d0a32) (w 0x4372840b1282 0xcea28cc40b1282 0x1c4c28c45a79f96 0x102e000840b1282)) (q (w 0x46c0f888d50e41 0x33406a81550682 0x4620aac04d074e 0x1d0402681551fb6) (w 0x1aec63f88710f36 0x249c5eb88c50d52 0x102c49882d1079a 0xe6449480f1074e)))) (q (q (q (w 0x31820aac92f0002 0x21c43a081551fb6 0xe6449486bb18fe 0x1aa4205893105a2) (w 0xe9c5eb88c50002 0x108407883cd124e 0x3c41d383cd124e 0x55440a894082ab)) (q (w 0x239c00080f1074e 0xde42d3892682ab 0xe64494800106de 0x552078c0f1074e) (w 0x1ff449680f11056 0x55610685c481e3 0x237a168c07d12e9 0x27ca1ccc53b0a72))) (q (q (w 0x225c487440b8476 0x108618b88af0662 0x120c4ce8da1121d 0x10844cf80391336) (w 0x37d461b88cd1292 0xfdc1f2897b074e 0x43424d442187e2 0x3d842618998821b)) (q (w 0x14664cf84631c0e 0x120c553824d12c5 0x266c72d8519021a 0x3bfc39487eb0f16) (w 0x1ef43bf832f106e 0x7c40fc820b1022 0x2dfc433887110de 0x243c4cf86130d9a))))) (q (q (q (q (w 0x14fc356803b007a 0x22741d384911346 0xf944bd83171326 0xfc41fb89490102) (w 0x3c454684210542 0x182432981548077 0x14cc30986cc821b 0x21a436989a30d5a)) (q (w 0x1b7a126c0811436 0x1a0c43380dd018e 0xcb448786cd002a 0xa9430981e1065e) (w 0x1c32f86ad0a66 0x1b4c75f8c4d1346 0x53412685af133e 0x20418b8993113a))) (q (q (w 0x15fc071851b1336 0x108401d88cd0a8a 0xfdc1f8897b1292 0x3c454683a707ca) (w 0x2f347f38db8802b 0x15fc12e81c70a8a 0x153461b403b81c6 0xa1409940c78a8a)) (q (w 0x2f6470f40dd818e 0x268c72a8623134e 0x367406e88cd00a6 0x84075832702d2) (w 0x3082010c47f133e 0x187412d89a30cf2 0x2041938a0900a6 0x96c61389a281bb)))) (q (q (q (w 0x3744cd8bb311fe 0x20c452180210476 0x11fc4cf8609021a 0x29244d1402188c6) (w 0x94c4b1836f01bb 0x1c745a2803a82d3 0xfec21f403b8922 0x1c3409689a683c3)) (q (w 0x5141d1412d842e 0x58426083e51476 0x4b40e3854503c2 0x258c01d847b042e) (w 0x5a452489a306de 0x282201dc0e3064e 0x8455b803b1526 0x372010c32701e2))) (q (q (w 0x844878e03070a 0x1574272851a8043 0x39544d38a930e1a 0x380c50480531346) (w 0x31c6dc403b864e 0x542bf80210076 0x5477d8948802b 0x392462c88de802b)) (q (w 0x31ec46f4021864e 0x5201dc3271a6a 0x125c34940159666 0x301c0aa88650cea) (w 0xbdc3298e510c6e 0x21c43cd82030922 0x21b43b3886915c6 0x37638687f8818f))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c2a48b331329 0x2ccc4d1412d802a 0x3924463412d825a 0x181c0aa41618042) (w 0x3bbc0ed899e82d3 0x243c46680530b5e 0xc5c1d386ad18a2 0x7867be899e83b7)) (q (w 0x23340298df10bc9 0xfdc4a483a701c6 0x71c52c424d87e2 0x1ef462881db121e) (w 0x146c23181691076 0x1ab41d3857f049a 0x25241f2897b062e 0x191410f83f107ee))) (q (q (w 0x277c0f0871d13be 0xfc44ca871d07e2 0x3c400a812d151a 0x1ef45718e04825b) (w 0x97c32081ee83b7 0x11fc0038e5b012e 0x173c2e98c4d08ea 0x29b44a441e194da)) (q (w 0x17340f885f115e6 0x277c29c8d670ba6 0x1762126c995074e 0x2cf212ec699193e) (w 0x2bcc295852f0a86 0x17c40f882bd1292 0x17342e9899b14da 0xa167be83a708ea)))) (q (q (q (w 0x9361428f7d0499 0x275a142c1bf0b1d 0x151c43141bb8376 0x1cac08187308747) (w 0x217c2ad867c87f7 0x2bc08d44219022 0x11ba057c049093a 0x263a21fc45d12fe)) (q (w 0x2ffa237c3d507de 0x15c000451981ae 0x8c6d089fb0622 0x110c13580d70e3a) (w 0x27ac4af82d71322 0xc6ed88e3139e 0x241422188be8003 0x316a000cddb0002))) (q (q (w 0x2b244e740238ce6 0x16bc07883ef1bb6 0xe1c51688710f7a 0x14be00188c10d92) (w 0x23a47758fcf1141 0x23a2297c26b0a5e 0xdec1b788c114f6 0x1bbc55a8f168a73)) (q (w 0x21c43de85af01e2 0x14bc4758539145a 0x2c1440c455b84d6 0x23a4775855d9f9e) (w 0x156e13588fd0ab6 0xfbc47485af01e1 0x21c43de855b1a0a 0x14bc4758539145a))))) (q (q (q (q (w 0x14be47e844304d6 0xdbc460800311d5 0x14bc5b74539870e 0x156e55d88f28a5f) (w 0x16d4359808110c1 0x225c18b86dd11f2 0x3c22adc8e90ab6 0x194c37685a787de)) (q (w 0x22bc07845cb8c8a 0x12c22eac3a707de 0x1bb43778f170c7a 0xa84762859f0baa) (w 0x23f448088970da6 0x278c481855b120a 0x240447e88e9062e 0x34142ae455b8a5e))) (q (q (w 0x167e221826b1dd6 0x15761358ae10ab9 0x156c2cf87171205 0x14be29789010542) (w 0x156e1f581d308a9 0x1cda2cfc42313f9 0x2542316c6db063a 0x3d1c07846359d56)) (q (w 0x1aa632286530c83 0x1bf2372cc170b1d 0x15c459d45738ae6 0xf561ea80f08e6f) (w 0x1fe23fec5350a45 0x15244a6480787de 0x20ae52488c69033 0x1fca41bc48312a5)))) (q (q (q (w 0x2444a440938126 0x216633a84b0907f 0x179a42fc6451b0d 0x2bec4a28e610c36) (w 0x20fc42f86930cea 0x396c4a9861709f2 0x1c5c4ae485f8922 0x329a42fc85f10c3)) (q (w 0x217c42a87af106e 0x64c2c848378072 0x8ec2148a6706ba 0x80c64b82731c7e) (w 0x9ac37783ef01e2 0x18bc4a8485f809a 0x257442f857b0962 0x20fc42e879b0e2e))) (q (q (w 0x217e41b89570c2e 0x25742e588590d25 0x20fc27c85cb8e2e 0x20de41b89570c2e) (w 0x217c3d78d9b12a5 0x14ac026883710aa 0x11944e9483789f2 0x39fc33b85d905a6)) (q (w 0x120c3618bb30092 0x290c3d789531b36 0x225442888551022 0x16d42f984f91296) (w 0x172c6d08957112e 0x368444b89570be6 0x13e429588371212 0x3f482f42d3907e)))))) (q (q (q (q (q (w 0x36942c845cb8d86 0x172c4a28a671912 0x116241bc953107e 0x1a3c2ec48598312) (w 0x120c3618837108a 0xbac29585b512a6 0x304a41bc60905a6 0x251c474831d034e)) (q (w 0x100c21584230fb2 0x251471f80fd0dfe 0xbac295895315f6 0x242417b80f1009a) (w 0x20dc169883f112e 0x25741f786348fb3 0x3c43ec862f0e2e 0x20dc44b890905ee))) (q (q (w 0x218231ac2d3107e 0x242417b80f115b6 0x255c41f82d31b42 0x9ec2c842d38c6a) (w 0xb4c40c427b94ce 0xb4e41586d309ca 0x18d642287850cf9 0xa84169870d12bd)) (q (w 0x20661ec87f88fb3 0x1f644ad853712a5 0x9fc39b87009057 0x16ee2dd863a8e6f) (w 0x18ee688854711ed 0x15de31d85530aed 0x3c231dc51f1185 0x3a6c50842238446)))) (q (q (q (w 0x1bfc23b87f8906f 0x20fe1fa8f4508ef 0x100c1aa86ff1719 0x194c6a38ca90d36) (w 0x28f41bb86c505ee 0x3dcc33a8245191a 0xed43eb485f9486 0x16d401a8ee31daa)) (q (w 0x91464686c50c16 0x2cc4cd47d78c9e 0x24ca059c2eb05fa 0x121424887170c4a) (w 0x8240fb87330fe2 0x1f5c16980b31802 0xc842df826b0692 0x177422f8035147a))) (q (q (w 0x290c30585b50d8a 0x351c078864f048a 0x3f407c83770d5e 0xc5441f82d28167) (w 0x28f442f80f11a16 0x16fc25f860b0b6a 0x3dcc33a8245191a 0xf6c15442099486)) (q (w 0xc7418a898d05a6 0x100c05942a98d92 0x351c07882a906a2 0x12fc10489e70d5e) (w 0x3f41bb8a3d1486 0x2ce12286c50b7e 0x336c34987171a1d 0x1c94178867b101a))))) (q (q (q (q (w 0x193c68485c1115a 0x16d407a80310d5e 0x182c1bb8a01123e 0xfd419d40f5848a) (w 0x367c138895303e2 0x1634078860b05e2 0x3d44f38377048a 0x2cc3c8883110a2)) (q (w 0x2e3a104c0fd135a 0x266c24283ef080a 0x2e147d6860505d6 0x22b418f87e303ee) (w 0x279c10487550e62 0x163450080f101ea 0x1e444188851123e 0xc41bb82450166))) (q (q (w 0x182c07e89ad01f2 0x16cc06b8ea68063 0x3d65b480f08167 0x3c207cc4df1679) (w 0x1b9459e41f78436 0x29cc57b4209896a 0x154c748421b9122 0x12746ec84988553)) (q (w 0x1d643c181b485a7 0xe341ad88c6836b 0x162a18fc7d912b6 0xaf419e43218fb2) (w 0x315c48c43498676 0x27844a989e512da 0xcac0f2829a86b7 0x1de43e58a230756)))) (q (q (q (w 0x4fc370815d0eee 0x25446c87a10ac6 0x27c472d41e58766 0x236a14dc25b154e) (w 0x17bc3db43ab964a 0x273c63d43db8462 0x199c4ef445f98b2 0x150c5a586ea890b)) (q (w 0xa84566449d81e2 0x1c2446f44bf919a 0x20f445444df8542 0x17542f288b10a56) (w 0xeac1f780f1074e 0x232c18b84df11c6 0xa8446f87f907b2 0x150c3758543097e))) (q (q (w 0x154e280858e89bf 0x234411d83a904b5 0x146c46b821f199e 0xa8446f86ad019a) (w 0x9f4575425b8c8a 0x238c53384290ae2 0x232c02b81590e12 0x3c463d8c5905ae)) (q (w 0x237c26f845f07de 0x96a0acc4bf0542 0x1bac63d8c5909b2 0xfbc078820d0a86) (w 0xa8446f84df08be 0x1c24471425b897e 0x96c337863d15f6 0x117c1f78c5902b2))))))) (q (q (q (q (q (q (w 0x150c37584bf09be 0xeac15088df0b7e 0x56646385430dd6 0x12fa12dc8b708a5) (w 0x5660ac87f907d6 0x56213ecf5501e1 0x1c2c0ac43a98e3a 0x7b670781ec8757)) (q (w 0x1443aa8ee5180d 0xfd4078445f8e8e 0x12fe2a4862487eb 0x564386827b11c5) (w 0x2334391815889bf 0x1a9c29044df89be 0x84e27b82128b17 0x2bec2e0c5e306bd))) (q (q (w 0x38d44c345d58852 0x238a2eeceeb1c9e 0x18f40ac83ab0962 0xfac75584c10dda) (w 0x1b5417284528757 0xce472d85ed04c6 0x15242ee85170c4a 0xeac46f86d30da2)) (q (w 0x3aac37684c10c7a 0x1302131c4df07d6 0x2abc13183eb1cbe 0x2382131caaf0af6) (w 0xea61d482e58e22 0x1b341d5c53713c1 0xde435d82148963 0x12c210ac6a5048a)))) (q (q (q (w 0x1aec10a8a3d10ce 0x85634c860306f2 0x14dc1aa869b0d99 0x211c3e486bb01fa) (w 0x2784258ca4310ce 0x180c1bc82150ed2 0x201c4cd4215848a 0x12c407889e70af7)) (q (w 0x8543558f731a8e 0x1c7c122860306f2 0x85638883a90e3a 0x290c4368a710d99) (w 0xde435d87910e76 0x24e410a45dd8c06 0x18167a780f0842b 0x856388821513cd))) (q (q (w 0x12c452e8a71178d 0xde435d80fd0a6e 0x852258c2450c06 0x8561d484b10e3a) (w 0xe9c1f78a5b01e1 0x12c682a80f08753 0x1722007c00f0159 0x2f92056c48314f2)) (q (w 0x1ef43e4879b001e 0x9147b98207108e 0x27cc28e85de801f 0x3e2327ca3d1486) (w 0x7c406685d30cc2 0x1a9e23a832d1466 0x1ecc50d864f158d 0x91430183790d76))))) (q (q (q (q (w 0x154400789f90d4e 0x271476d895d063a 0xf9c23788b913ce 0x180c1bc83a707de) (w 0x1c4438e82150216 0x74c22d86a781e2 0xbdc175871d042a 0x1b967c68e2e8dab)) (q (w 0x25240078485133d 0x1b5444e89a50dca 0x854085860306f2 0x3c438f87110e3a) (w 0x2b42bd400f85ee 0x121607886030d5a 0x121440386e51291 0x294c76d448581e2))) (q (q (w 0x269450380ad03a6 0x3c4007848513ce 0x180c1bc86bb05ee 0x1c4438e8215048a) (w 0x210a007c7090e3e 0x74c22d84550616 0x294c76d80ad0d4e 0xde435d82450562)) (q (w 0x1c2450389e70c06 0x1c7c38889a503a6 0x1772056c2150e3a 0x1aec58b87910c9e) (w 0x1216122860306f2 0x284216889904fd 0x25740e9848e8af7 0x269405680f1090a)))) (q (q (q (w 0x1c444f385450e3e 0x15ec08482150e3a 0xd0c4d28a07015a 0x1c7c388871d04d6) (w 0x147452e40ad8e12 0x177451e8a430bbe 0x180c1bc86bb0f22 0x151410a4485848a)) (q (w 0xea44a9451d8e3a 0x1a94201855b08aa 0x286c36587691a92 0x1e4c2ee8a3d1486) (w 0x2b430183790f22 0x1c7438f899b03a6 0xfbc378455b842a 0x4a22bdc0990af6))) (q (q (w 0x9dc01f857b0212 0xd0c4cd89e90ab6 0x914301837904d6 0x1c2438f871d042a) (w 0x22622adc0ad001e 0x64422c845507de 0xd0c28e81350212 0xfc056821504d6)) (q (w 0xde42ad848504ee 0x14760078603048a 0x4a408481911379 0x9dc01f851d134e) (w 0xde41a1855b090a 0x1c7410a82450c06 0x4a6384800f0e3e 0x3a44cf826f1291)))))) (q (q (q (q (q (w 0x1fe409983a7049a 0x121413b803f0a8a 0xd0c09481d31336 0x854122860306f2) (w 0x2b4007871f0e3a 0xea427a8368801f 0x277c3fc858f0c8a 0x2b60e985450a86)) (q (w 0xfbc1d4838101e1 0x230407e88f88253 0x281c1d48f448323 0x33fc4b78848842b) (w 0x20ac463426f87ce 0xb0616080f086d3 0x307a0bec17f02f9 0xa7c078417f860a))) (q (q (w 0x94415381ee853f 0xc160d381b0854f 0x2c2d184d509d9 0xdb43588a688703) (w 0x67439843a981ae 0x206c29243ef91ba 0xc9409d80cf0196 0x10a47238736890b)) (q (w 0x14761e98bc089ab 0x6122adc0471a19 0x107472c8b2b07a6 0xf9e1f380f08af7) (w 0x3c21f9c3f301e1 0xfb407843e187c2 0xc2e18580f087db 0x3c2117c22f01e1)))) (q (q (q (w 0x864078422b8456 0x88611080f08433 0x3c21f1c3e301e1 0xac41ff45dd8cce) (w 0xff615883fc87ff 0x3c211ac2b10469 0x19a4078464f8cd6 0x21604280f08ccf)) (q (w 0xaaa156c2b10559 0xac418742ab8562 0x22e158808a861f 0x8ca043c2b1010d) (w 0xc1c07842338562 0xfe61fc80f0860f 0x19ba041c08301e1 0x198407846698562))) (q (q (w 0x198e33180f08cc3 0x232335c2b10ce1 0x1fc078408d8562 0x19be56580f080ff) (w 0x3c2218c43101e1 0x31cc0784671969e 0x1b2e63880f08d4f 0x3c236aca4501e1)) (q (w 0xac420c46e590fe 0x8b611680f08833 0x3c2378ca5301e1 0x16a4078472594aa) (w 0x1cde6db80f08b53 0x3c23acc9cd01e1 0xac459141df83be 0x1dde5af80f08ed3))))) (q (q (q (q (w 0x3c2064c0c901e1 0x2d8c07847839faa 0x1d3e158874e8f6f 0x3c23ebce8701e1) (w 0x3a5c07847e39936 0x6de15881b6900f 0x3c2406cb1501e1 0xac42b442a38546)) (q (w 0x20ae76e80f08ad3 0x3c241ec2b1109d 0x29dc078483f957e 0x211e55a80f09087) (w 0x3c2427ccad01e1 0x13a4078411d823a 0x137615884dc89d3 0x22620a3c14701e1))) (q (q (w 0x50c078485f8562 0xde01b80f08287 0x3c2430cf4501e1 0x107c078486399b2) (w 0xc4618880f0883f 0x3c243fc2b11c79 0xe8c07842c38586 0x11be23780f08747)) (q (w 0x4b200ac2b10029 0xac4308412d8562 0x184632d80f08563 0x3c232dc80901e1) (w 0x9bc0784215842a 0x9be7e288c881e3 0x1fe2404cce11ee9 0xb0c378488d87ea)))) (q (q (q (w 0xb8416d82c08587 0xd04115800685b7 0x39844e2422b901a 0x16d431642e193ce) (w 0x2d2456b462d8d5e 0x327413746f1800e 0xb84470426f8886 0x18f43fa42e192ee)) (q (w 0x20361f3833a8feb 0xa84406871719f5 0x1bbc04882a11ef2 0x2034288822a901b) (w 0xfd41f38f78901b 0x20361508091101a 0x1aac466805318d5 0xdec82b40538102))) (q (q (w 0x4b413e48958d76 0x238c001892484fb 0x29244614899934e 0x228626f88c89137) (w 0x7fc0d383c90361 0x22b617089228363 0x26ea326c7350c99 0x1eec3b985b30eea)) (q (w 0x2d222d9c0d717ca 0x12c219ec33d109e 0xf3c35f44b183ee 0x241235fc2030cb2) (w 0x240c1ec870d0b3e 0x368429788ed0e2e 0x2924460452f8542 0x23bc38789050b62)))))))) (q (q (q (q (q (q (w 0x23da297c6c90a5e 0x13ba2cfc6630c9e 0x3b84603846905fe 0x1dfc39d872f093e) (w 0x182c3dd87b90ee6 0x11a629d84f9009a 0xbfc244802f0e59 0x1cec3b18c071722)) (q (w 0x1fc429d8081009a 0x814518823d0e66 0x6ba017c6b308d2 0x13cc396848901fa) (w 0x1fc401787710e5e 0x14ec026823d0e66 0x11a451886b3040a 0xbc0c88726805f))) (q (q (w 0x64639188ee805f 0x1a6767850b00d1 0x14bc472827b1589 0x2b1401741af9182) (w 0x23c4445804d0542 0x239446083830c16 0x1a2017c8eb0a5e 0x19a2034c6330c36)) (q (w 0x289475584770c5e 0x241439188ef1a0a 0x278c481880d058e 0x642102c2a10072) (w 0xbc15086d10baa 0x228c479852f10ea 0x1f6401c88fd1492 0xbe1508125040a)))) (q (q (q (w 0x1b2476281af0321 0x23ca017c6d3005e 0xa84369802f0a92 0xbc09282a0805f) (w 0xde43458afe805f 0x14e44724125801e 0x6460178901070a 0x2dfa0d7c4ff0b1d)) (q (w 0x24020fac1f50632 0x816477802f0e3e 0x132213dc863000d 0x11a62ac856d098e) (w 0x23a223bc59f13bd 0x12261028191101e 0x289a24fc09b09cd 0x8140c888e91a3e))) (q (q (w 0x24042448b66898f 0x2ec1874489805e 0x344c0f5845905b2 0x23ac07481d30852) (w 0x9ac1c783791182 0x644474802f1202 0x8142448905098e 0xdec26a88ea898f)) (q (w 0x131c47284a31182 0xbc4808489120a 0x1226102819111d2 0x110c2ae8d0516d5) (w 0x2404102819111d2 0x2daa263c489005e 0xe3c46080e91506 0x23a424484c711ca))))) (q (q (q (q (w 0x81401789010322 0x12263568b928323 0x150c7a08d5d11ed 0x2dbc01789010e3a) (w 0x93a263c02f1202 0x1c4448042f185e2 0x169c3fc44c9805e 0x240c38e847689ab)) (q (w 0x11de01789010992 0x1c441d388151205 0x21c43de84771166 0x644516886915c6) (w 0xbc48084c711fa 0x110c68288148323 0x23a40178901040a 0xbc4808b6f0322))) (q (q (w 0x6ac1038c4e805f 0x3b469d802e8323 0xfac54f4205805e 0x28143698717140e) (w 0x1b447d1833888ef 0x131e38b8a0707d6 0x25e41bb8b8d1ab5 0x281c18184dd138e)) (q (w 0x80c36987170a56 0x69c23b84c713f6 0x27ac49282f7040a 0x3ef40858a05101a) (w 0x281223bca050542 0x292447144c78542 0x11de50284770993 0x11da0e6c1cd005d)))) (q (q (q (w 0x1c7c23b44dd95b2 0x1b2456487f889cf 0x139c4d383eb08ee 0x397c411447789ba) (w 0xe8e1d1802e89bb 0x3e0a076c0ed005d 0x1bba273c2f703fe 0x14b478544dd89ba)) (q (w 0x271a279c46309df 0x11dc4af8303103e 0x117e394845e8a17 0x2812297c3f91085) (w 0x283a29cc71f0122 0x142c50286ad0c2a 0x11f450d88690102 0x11dc4af838301ae))) (q (q (w 0x15665248af68a17 0x19d42c784a50bd9 0x4a405685430476 0x109c1ec8991062e) (w 0x74c135809f0c6e 0x182c1668a05070a 0x11dc4af89fb0d66 0x22bc39d88650a56)) (q (w 0x39dc18b87b90c7a 0xf6426b89910322 0x150c3fc89df0b1e 0x182c35985e50a56) (w 0xbdc1e481ff13f6 0xb34502838503a6 0x27e49c847712be 0x156404f8a491591)))))) (q (q (q (q (q (w 0x14e44d3850b11c6 0x9f41508af6813f 0x2b604f802f0a72 0x14e438b812d140d) (w 0x27e056809f005e 0x2b64d385a710c1 0x1c5c50384278e46 0x142e15084a5813e)) (q (w 0x129404f84d515b1 0x142c502871f134e 0xa8402c409f92f2 0x25e423b871f094b) (w 0x2fe42f2450b813e 0x277c4a789fb0a73 0x238c1508a05070e 0x273c00183a70b4e))) (q (q (w 0x11dc4af850b134e 0x142e04f892512f2 0x142c50387110949 0x129604f897908ee) (w 0x4dc098805f1551 0x153c017450b837e 0x2ddc55580068abb 0xb5c4c8456d8c56)) (q (w 0x2b24252459f934e 0x27c4928da10b63 0x1ef40118fba8bab 0xe1c01e8abd10e2) (w 0x110c16b88991322 0x25e4040860d1156 0x271c252809f124a 0x257c2ea89fb0d66)))) (q (q (q (w 0x2b9c7de403d88ee 0x25e404f8925094a 0x18ce2d38fbc8c57 0x167a213c4270949) (w 0x12944af872300ae 0xf402c8925112e 0x27ec4bc809f08ee 0xbc06b84270baa)) (q (w 0x109e23b895f0c56 0x109c47180031f71 0x11dc01e80590da6 0xf604f892512f2) (w 0xf601e83030b61 0xf450387170949 0xf24096802e807b 0x27e5a2802e80b3))) (q (q (w 0x23743aa81390521 0x4b617782fb0566 0x1b32148c94f0c91 0xdbc35680811356) (w 0x181c01e847712be 0x295a213c9c713f6 0x22ac3fc85a7074e 0xc5421388710f7a)) (q (w 0xf423b895f06de 0x77c017442793f6 0x168c4cb8134894b 0x19438f89a703a6) (w 0x1c742a18545084e 0x18344ed42918522 0xa461488ad8884f 0xdbc35683150429))))) (q (q (q (q (w 0x269c01e847712be 0x1c4414889250e3e 0x286c4348b8a842b 0x257c30c821513be) (w 0xa44492803d08ee 0x8563888a070bba 0x271c23a877704f5 0x1c4450385dd042a)) (q (w 0x9143018b16842b 0x11dc4af836f1122 0x1c44503894f007a 0x85462187b90e76) (w 0x11dc4af803d0d5a 0xa9213dc291124a 0x85413d89c71356 0x11dc4af836f062a))) (q (q (w 0x8561488925007a 0x137202cc3bd00b1 0x1c445038215074e 0x281c38f80ac842b) (w 0x2d1c58b40ad8e22 0x146c31f80e7000e 0x55426b84631cee 0x277c0e986450b1e)) (q (w 0x315c29582350a86 0x269c3dc8a350e76 0x2b402c8cbb0e3e 0x27ec3078711140e) (w 0xdbc1488925042a 0x2fdc23b895f007a 0x27ec056805918ae 0xf423b895f042a)))) (q (q (q (w 0x1c445038291124a 0x27ec4aa8af6842b 0x14e213dc44b0d92 0x257c01e836f00b2) (w 0x854471827b08ee 0xba056c0ad15e2 0x2b4263421587da 0x6ec01482da84f7)) (q (w 0x3ac041883f0a36 0x77c1f080f5000e 0x292450240f58a9e 0x2b47ce41bb815a) (w 0x9f6391827c8523 0xbc0d380d70ebd 0x3f423b895f04fa 0x164430427d807a))) (q (q (w 0x1c5c503827d074e 0x14ac2a688e313d2 0x11dc4af827b0522 0xba13dc0ad140a) (w 0x1642978311077e 0x27ec3588a07074e 0x9f623b895f0d66 0x177418887230de5)) (q (w 0x1acc4fd86b1140e 0x281c319847712be 0x277c23b895f0d62 0x281c35989fb0bba) (w 0xa4623b895f0d62 0x281c359895513f5 0xa9623b895f0d62 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76471679380615093789114471),(1,106115154387097),(3,1327236),(4,762608847411554063419445583897),(5,999917878492004448),(6,2804112281281264459785),(7,544996034964021289),(9,12080586871),(10,1139497022286987309),(11,11363505130768479723525),(12,16711884925),(13,2353017036080757964170407656497157),(16,1116992773347024949),(17,93095700663360112709312537),(18,125357748953229),(22,693275741697817796392014520342),(23,1277980),(24,75259432755183651978944535),(26,13208400238713586335751),(27,4645147224734799024778822619799596),(28,16711983206),(29,1116985076765630517),(30,17046683702),(39,9740061028098951421956),(40,9740205143287027277828),(41,930988943590302658417379508277),(43,3800484175185682210836),(44,139092314988589),(45,7969898751338826875013),(51,9187509983536232071320),(52,139654688710758),(53,900812295524974729),(54,65289373781070560779034777),(55,900812294652559497),(61,93393356740223756228919304),(62,136351723749416),(63,86321394720812),(64,974901),(65,86321126219820),(66,112710479093804),(67,702640716170428461),(68,3122235010845991046696866956687952678718963718),(69,918813498284212269),(70,918820095353978925),(71,8449478081104519176294),(72,2039873),(73,12138421522945456922697),(74,1823983139865886726),(75,1117020814115668071),(78,1116996073828581416),(79,16980074524),(81,869299194305142953),(82,11678236816),(84,1204381814968135006812474627566420835306905628),(85,94294990495681769595479826117851418414160926902263814),(86,17046683769),(87,54504027159388700489705331246229536785),(88,1062181872851422762905601449992),(89,1967609151257001264573527892402201),(95,905329640255856742),(96,693282995252812038763859615764),(99,513187020009449904216407551535125105057833),(100,139101979516972),(101,15975105562108967944211),(110,16980082815),(111,9297888682611179692156),(114,9334921795541925044357),(118,12147925020),(120,9298028307393767505964),(122,972880334386102316),(124,8744810659159710703764),(131,10604445847),(132,12215107735),(134,13134536684180303421485),(142,869299193835233324),(145,977381735594664085),(146,881502772946418230415463882788),(147,1116992224732921976),(148,42040750339727866788792286309932933158),(149,41209759555108642202486530587324817433),(150,539072407743385173188781625335310996185094),(153,972877585339023496),(161,71333670860272776332451884),(163,103366643703852),(169,6490532024114205700642424009957389),(170,107598382910851808959569965),(171,5679304972468208996912593476165640),(172,139098422247448),(176,1116992775226851385),(177,864783497633407033),(178,2454429080168605373436202959872041),(180,107598862544212123917393965),(186,139103590424757),(187,125907571646617),(188,16711630906),(190,11437409198454539198495),(191,1139516821147558041),(192,126940679326662691903455254),(194,869299194304979095),(195,824258248886706329),(197,869299194237894807),(198,138555109056565),(199,14966546529),(200,762627283530505849047347437597),(206,19608080549462806970989249523213377558),(207,125907571646566),(208,5030602140398166530661763015770157),(213,837725059920863261),(214,67402079078055601664237624),(215,8117540282665146777696),(216,29319144589005041095122969),(217,163421989087109479419942584324),(218,237703832053155936910694285318),(219,8412580081103282741285),(221,17046904958),(223,95668317397088),(224,106113677910112),(227,88521223381088),(229,88521223315552),(230,106113677393948),(232,88520954880096),(233,106113677860960),(234,106113677795424),(235,762627285965543622970643488804),(236,3501389870579092293152167917558535875079487492),(237,71952923323898028316200825788630859796),(238,7084274890716094791777),(239,102815277228076),(240,9150648035978360823976),(241,930967483902603384838653673497),(242,649850700287322060135753443740021314423839282720751616006),(243,124825206662251983023669283),(245,869278850655256672),(246,470474041341872926701439352935),(249,15237474508084322050083),(250,299612924825269210624536420387),(251,125905155678252),(253,257522661737771761182796259363),(258,12953493532),(260,4706086071084070251625349798756448),(263,124826092412252981700288531),(265,19275915559573570128121376235560943661),(266,106115556016156),(268,99516876611628),(269,9372063008059611349094),(271,14564270176),(272,92919806599212),(273,125905424130092),(277,103366240927788),(278,125907034873900),(279,125905155432492),(281,6641584561993418833965),(282,1026919682362613805),(283,99135717629535929439035400),(284,869298094726373530),(293,59488916131983744046680402108340305954),(294,76473007564206094699462711),(295,10847144912193109418018),(298,92919941062758),(299,427415755685924352191426747748844711288838),(300,96218610196582),(301,869298094457880720),(302,2393614044449387315098881907802134),(303,100616522457190),(304,100617059360870),(305,1139516820744765464),(306,783718705347731559),(307,819750800968704103),(308,819750800901554279),(311,9187298296208715948089),(317,17046683764),(318,139646433402941),(319,869299193499730016),(322,8117540284312602222688),(326,14966464609),(327,93469629776004),(328,139646433402924),(333,125906363687014),(335,102816082649132),(336,2039904),(337,1058437182904361004),(338,139646433402976),(339,1058442131042238627),(340,9335169522662313492576),(341,1053937981793255469),(342,1053944579064422445),(343,128655344099495),(344,70729171052466017311842349),(349,1031434826929086567),(350,105564190449728),(351,130855911088294),(352,6936768498718703976492),(353,9408708775686194331692),(354,138549740183592),(355,2039935),(356,8117540257923316506720),(358,16711360608),(360,136347495350312),(361,6653432566578965880628686281580614),(362,124825649438156246720266278),(363,1139516821147672745),(365,7047503009105268801580),(367,100067035119783),(368,76169706153089825214619689),(369,16040419431),(370,138548666638360),(376,88859811120687601754103842),(384,11585001168741595570202),(385,2040009),(386,240182432731419742480669843481),(387,106114751733804),(388,93091014604860055328497693),(389,106114751537196),(391,797232802831663149),(393,8117540280463371935840),(399,98960409042996),(400,12080128052),(405,11363464596172608667668),(408,475414917993410568711016128553),(410,1116958684795838537),(411,125356406153333),(414,12617949228),(420,105565734215744),(421,886400735277397584968231051287),(422,1134996176808091772),(423,421967250557142487829745633899468225118212),(425,16980476109),(427,136351522463861),(429,614087174972692233341010362428),(433,103369909833044187369103430),(434,93091568020693064557502484),(435,905319193217540233),(436,98966247776308),(448,8191327256208454320224),(453,972891882479943776),(457,2150123604822501389363800002658310),(460,1116976276981882953),(465,1139536606248927260),(468,309503750385406111440645070870),(469,1026887242205569049),(470,26296534919090384597655577),(471,12101964888910299070531),(482,869299194237894814),(483,7416352313939464470624),(490,106115557187628),(493,1031434827734229094),(494,299612924271866886763781062681),(495,139100771754080),(496,103916399468588),(497,139100906020908),(499,106115557138476),(503,36173481399950742170327273072377849018314704158726),(505,103915996815404),(506,139100905971756),(508,139100905775148),(509,14456693229382109350876470473903882244),(510,9298023808194401501229),(511,9298010295745849294893),(512,76472712416232191306178581),(514,106115489988671),(516,2535588435189964611970150275915796),(517,11437733457627709874198),(518,1121522215860740198),(523,14462819345579271913478),(524,105556404969513),(525,309516143387771241327747211289),(527,869297544231649324),(528,68623788893962735405804080137983565874),(530,4605245458076990846494016517830145034728554500),(531,299612018130963048646968778797),(535,842273747377504358),(536,842273746169495596),(542,7084410014100092182686),(543,3911160153072286081028),(544,10957636226550998532116),(552,14966841441),(559,14864814503124410421552690804467909150394094185410805930967044),(560,13134604257418583777347),(564,31243254980791500466034391425224895981476261675036),(566,1459208065542299652),(567,869298640253304876),(569,2048741264040418498981349084528648),(571,17047134334),(572,93695551301644764466978838),(574,93089354384378223936118804),(578,2393542236974530723470984396062739),(579,179227241021511),(580,93091752488135452061442089),(581,1116992224732946552),(582,128106528039079),(583,972877036053012630),(585,139098757988410),(590,16979329068),(591,7969898769482647806097),(592,309521885859327508242703425577),(593,12148088985),(594,102815276302364),(598,15938450802129624555590),(600,125907236053036),(601,15384850284146908626963),(603,8634121180370836201608),(604,8191327256760424734816),(605,1139538814198882485),(606,1824016129241743426),(607,9187528012779423596647),(608,1917132),(610,3542139693309100163076),(612,139654687866904),(613,484613268126271127312750912492487255031814),(614,7221280614359363798183568682098724),(616,126941195970631135958433804),(618,139101173710892),(620,16980222149),(621,125352446599271),(623,139100503080984),(626,16711884896),(627,90672277539929657094512669),(628,869298094457749548),(629,65289410742128094764662880),(630,114912656949392),(631,12101528036447238037572),(632,869298092914172041),(633,12101951378111416950857),(637,136903761928288),(638,7416460396481895006304),(639,114912724066400),(640,114912723607648),(641,114912455172192),(642,114912656949345),(643,3691814532291647267390386076008484),(644,427415755685924351888863206407067406483460),(645,65288746551240207293907040),(647,905323590928466056),(652,93091014604860054992822297),(654,1031430430090764457),(655,9408379945285042110489),(660,136903761535072),(673,16980353120),(674,14563876960),(675,139103053258848),(679,14832345184),(680,119310501748832),(681,8117540282662395191392),(682,12282405033),(683,299612017577502175791900033049),(684,17047715993),(685,732891937394493123879929847825),(686,14831845404),(687,15237560095721850101786),(692,732918534389799519218492055577),(694,15369576617),(695,14832738400),(696,140202699120736),(697,1148548761695952992),(698,122610378874976),(699,1053963817161850908),(700,122609573568608),(701,106115422937269),(702,311992929976338370547667189790),(704,9298023787845046935576),(707,51509674088281491799233474916081860612),(708,8032096675049588280127517135863814),(709,2474746160557239895515883312300082),(710,10920927385987764789286),(711,990910679237263456),(712,14966571105),(713,17047478430),(714,120959769190533),(716,8818593131304091713703),(720,999920078052524128),(721,999920078052130912),(722,999920077515260000),(723,139101174472748),(724,125907840032812),(725,11363649248705267540013),(726,11437373172956055117849),(727,11363649245406799765549),(729,4056732013936787140323112151916569),(733,1891570674280390701),(736,1076488416798367846),(738,13134568226422339960868),(739,107598235323386771469148165),(740,113643491678315167596748856),(741,129661094579312764018679833),(747,1121521662816362599),(750,139104127590444),(752,84628386370166254490329113),(753,131407277252710),(754,36573732681995178180255789),(755,130857454583910),(756,130857454321766),(757,127556637737062),(758,130855172620390),(759,128108474212454),(770,127558718095404),(776,12148056108),(781,136904835899494),(782,886420382720331309042683936869),(783,128108473950310),(784,128106594902118),(785,136904835407974),(786,1049464070926041191),(790,126035128912324906508050487),(791,140203773485158),(792,140203772993638),(794,13245226167368030019657),(797,77075219791054494717378600),(800,139104060137516),(803,13134604256868827963428),(806,2535571098588289134630544395599878),(807,139104127393836),(813,16980123692),(814,1116992224263053432),(816,130307900350508),(817,139104127639596),(819,130307497500716),(820,1067481769849749549),(821,1135037413930401837),(822,138554371768365),(823,7121258456904314716204),(824,846779546565206060),(825,11363739317399145652249),(827,13208400240362920927302),(830,12618036868861905264713),(831,125907571605606),(833,1062975417483550822),(834,7261394825205866787596874396655639),(835,9334795684306259968096),(838,99135754568056224639819793),(842,130855306838118),(846,1117018613817319544),(849,66498889792904510087241824),(851,1058450378587349036),(852,139100771164261),(858,30829600855720030204313616),(862,1139547060871864440),(863,1032479775533247787902085439517),(869,1058450378654703660),(874,7121285486198257819692),(875,136904768561248),(876,136904768561305),(879,15237474524030059487254),(882,106114751643692),(888,990910678767673506),(909,138551350992960),(912,89464975092333711976595481),(914,15369281580),(915,2109620679594700226072283042725896),(916,14499438098204019703812),(917,14647012050793696116740),(920,1783450743219552262),(921,15089733908562725355524),(923,15906676780),(924,20771378191898561837303293966025039908),(925,3481897),(926,3514653),(927,1751925545827958790),(928,3547417),(929,124825944730198607065964569),(932,3252489),(933,3318025),(934,762606125262424594248332714009),(935,131403116503085),(937,2048704128861886609078791503609881),(939,15827531609519291531283),(940,869294245227429932),(941,15237235799160585879571),(942,130853226463334),(944,128452426897000134244384806),(945,3481929),(946,3481959),(947,3481969),(948,1135012663307706413),(951,124826203092717423957598263),(953,3514649),(957,66498889973052343808327776),(958,12885942397),(959,3514697),(960,732891937874158013240905506821),(961,1116992224464142380),(962,3514711),(963,3416379),(964,1139541010738053164),(966,2352977417766858429740411802296340),(970,3449129),(971,2531625),(973,3547433),(974,3219755),(977,869298094726316185),(978,3416365),(980,3481901),(982,3547437),(983,3449161),(984,2662665),(986,2531609),(987,1139536614571597868),(990,3547445),(991,19607897928538539447156311339269521416),(993,3449143),(996,3547447),(997,3383611),(998,1769972933713297474),(1001,3547451),(1003,1058449279075696684),(1004,16711581748),(1005,14610253696477514235920),(1008,3547457),(1009,1058473471150161964),(1010,38085590923783815135821849),(1011,13355991172),(1012,3252549),(1015,2353026927207922285613233324851212),(1018,140203639267425),(1019,8117504251668567629920),(1020,16980082784),(1021,109962035494984),(1022,103367511432038388519346198),(1023,131403519107230),(1024,92369849450536),(1025,1783483732595408962),(1026,89464347826476211411034117),(1027,56826413392393993112879148),(1028,1121501872545857593),(1029,855784545856987280),(1030,16711589932),(1031,139101174407264),(1032,3383639),(1034,16980082809),(1036,139101174456416),(1039,2693463350283608498201),(1040,138555109671036),(1041,1144053409278304382),(1042,10872717398),(1045,1067479018653614124),(1046,7416352316139158839398),(1049,2454438988526135712069999804194852),(1050,3449189),(1051,25577360359223290226873537351674039774811464466436),(1054,1135037413930541101),(1055,8117414157133615767596),(1056,3449191),(1059,139103993077804),(1060,138549337817212),(1061,14462814868371346866222),(1062,7969714099905477402633),(1065,3023149),(1067,1480764470798203218742284533309460),(1068,1004408832527827103),(1071,97318054649901),(1073,129757741097004),(1077,11437260579666835972134),(1081,11437260579666835972118),(1084,3416445),(1085,6715335505642343530632),(1087,1135006066237988909),(1088,810731505810702365),(1089,3383679),(1090,14647012061241271173124),(1092,140200551866512),(1094,139100368404524),(1096,129757741654118),(1097,869295343665283174),(1098,2454458795566284658305981558964249),(1099,16711491686),(1101,136900472274968),(1103,12819243169),(1104,139098421903384),(1105,16711753830),(1106,900812292571865128),(1107,855784545454309478),(1108,109961364316249),(1110,76169706153098623186862183),(1111,31133566367626358103097389),(1117,1031433177661751398),(1118,31133566349610310124806173),(1132,262470491963644309505084358662),(1134,14610105065593773359110),(1146,215421515808933400127878594564),(1149,262473817026188621641226010630),(1151,136900540309606),(1162,262470491963644302907209203716),(1163,128656552034344),(1165,262470491963644311155090112518),(1180,16980418656),(1182,104465886896230),(1191,1144053409479696510),(1196,139103590490214),(1204,16980475969),(1205,1139539363417735222),(1209,972877587218112648),(1214,869298093518225553),(1216,32039854976034099578814468),(1217,299612925305010656780795355165),(1218,9150400301163202388088),(1222,12483231802),(1228,128656552230976),(1230,29319144665570633075466265),(1232,2454429082889684609765146897039396),(1239,15369412756),(1240,732891939054749636707565772808),(1243,15369412761),(1244,106114550341728),(1248,130857454600294),(1252,869299194304995424),(1253,2150123604822501335320604474130436),(1256,869299193029853342),(1260,16711680125),(1262,614074478963672038512452149273),(1263,16980476000),(1265,2039933),(1280,732891939054749630109824786437),(1286,100616253931622),(1289,13208337187768711438383),(1290,12618009843414642122777),(1291,12148088997),(1293,3416373),(1294,3088693),(1297,3449141),(1298,139104060186805),(1300,905316444572688532),(1301,1967611627137079826317532117278728),(1303,3813588059175486950821526881412918122066788356),(1305,93091568025198314727579668),(1306,3481957),(1307,1139514621720789050),(1308,304565894498710806495960145956),(1310,3383607),(1311,1139516819871432732),(1312,2548021),(1313,3383655),(1315,3088695),(1316,2039961),(1317,11363757331797856657428),(1318,103367511432038939214929939),(1319,762606126775075623240781414441),(1320,93393984208784476141715512),(1323,93091014622876103306788909),(1327,84630747841657307924733974),(1328,465543332571803222146343073465450558046224),(1329,12148048025),(1330,37782769249625495042367529),(1332,287220829678273771193210421268),(1333,120960776175637),(1334,15369412773),(1336,108203177889075699699343401),(1337,1139547061073256568),(1338,139104060145821),(1342,100616253915238),(1343,129757741818020),(1345,139101174407316),(1346,139101174407321),(1348,16712007833),(1349,8560181062994285076582),(1356,217903743338447538825491324948),(1357,12885925952),(1361,7084401006900703100973),(1362,125907571744870),(1365,125907571646627),(1366,990910678432129177),(1367,139102986444981),(1368,66498890013606731157020820),(1369,1071984266005733478),(1371,105563988983872),(1372,1031434278112927846),(1373,16711753897),(1374,930967483902603385390020100121),(1376,125907571646628),(1383,792726454291169289),(1384,136350314561656),(1385,136902687924377),(1386,309516445692932055387276156969),(1390,1135009364772757533),(1392,103366241099939),(1393,3416421),(1394,60453338393663073563123860),(1398,100616656674966),(1401,36573843362459620370456612),(1403,17047716088),(1404,2109620692288900978903601092263956),(1406,131407545745511),(1409,16712007881),(1410,103366241058949),(1412,12148088980),(1413,3088681),(1416,1062975417483559014),(1419,89464347826480609726111782),(1421,16711753881),(1422,1116981778298609784),(1426,16980484325),(1427,65969186560206413511435385841876443142),(1429,106115422937238),(1434,113643491687321266400198681),(1435,91270472294443),(1437,106114751733918),(1438,1031445275444060308),(1444,12148031637),(1446,69956870547573856363903789071744663572),(1451,9150611980239077974053),(1452,107900909315477521983488036),(1453,7969813192292225458321),(1454,106114550341785),(1458,85841887288559785981747220),(1462,869299193029795985),(1464,13221798050),(1466,138555109138552),(1467,127558718136453),(1471,299612924825269210624536494116),(1472,17115595495868384975299036363312365576),(1474,732891636823294734149783724068),(1481,93091568020694714965925929),(1484,16913006656),(1485,93696104717478324525719593),(1487,104465886945443),(1493,136352327729249),(1497,13208332683068834390054),(1499,17281748935912820717339926705188552712),(1500,2048741263435771121737145893683208),(1501,217899512208696292325005139988),(1510,14966800539),(1512,89464237222579010401542152),(1513,930967483902603385389416095785),(1515,12617949337),(1517,1785000614852978234564148115701768),(1519,93694961032856553415655449),(1524,93091900048576693099929636),(1525,2352908083452993533514966081126408),(1526,20771540461079818391499949978937630756),(1527,104465886994601),(1528,3800484172986658955305),(1529,1139547610694852809),(1535,93091014604860054992822292),(1539,89464237146016167670128648),(1541,104465886912675),(1543,138548666179608),(1548,31133308239327159978106948),(1550,12138489076939867480134),(1554,693273021577830176428195479560),(1557,103367511445551387431854150),(1563,136352327540800),(1564,7261394823392441142168785481310263),(1569,93091568025197764837482537),(1570,1026913077574344741),(1571,819747499278802997),(1574,15705350341),(1576,762607638485752462089067536425),(1578,19275915448145364442792380209073258516),(1579,36573732681995178113146921),(1582,11437445230550093045801),(1585,2231322579062277784232364159156265),(1595,9298190436981158461564),(1596,1135033012326801532),(1598,1135043460841013357),(1599,930967483902603376592316465193),(1601,930967483902535827544567259161),(1603,7121204412059384684677),(1608,12215083159),(1611,732891031327367254858969456648),(1616,11474406286987721490454),(1620,2190755283370137787889277928316969),(1621,99517144924293),(1624,742796666782169733297973993489),(1626,7261835531557584025568037801631780),(1627,89463204128345290686365721),(1628,138555109081185),(1629,11363649245956488470569),(1632,15938473325626191806500),(1636,255041944922841808748360679444),(1637,84930839253571485024460808),(1639,12282282136),(1643,1139541013222031412),(1646,13134568225872584024105),(1648,9187343339895665401881),(1650,10330573028832560971783),(1651,1117023015084687404),(1652,777463219122592087540249108499),(1653,12618577314011329257494),(1654,9297978751853001121845),(1659,9924807708507631837218),(1661,1135006622973657132),(1665,15237560108917600051250),(1668,107598678076773038303813667),(1672,138554170245244),(1674,93696104717478324525588505),(1675,732891939054749633958316810245),(1676,732891937394538163725098360867),(1677,15237542078024470020118),(1678,125906229436460),(1681,1135012671696379957),(1684,107598678072269438676475945),(1687,100617462030484),(1690,1116991674909138969),(1694,13134644787066249257001),(1697,11474406290286323621910),(1698,36573474423075646063558681),(1699,35062649252997782615466025),(1701,309515537412151857676001026056),(1705,257522661221276436268543451161),(1709,16783288479585856710620094892066676758),(1714,12282282143),(1716,10920801290145732263961),(1718,1044961021121700003),(1722,1139536612759609513),(1723,89463204128343641418924057),(1724,17281749012667219031494766579553607688),(1725,777463219196379063835288641562),(1726,1349332573044153710279585373461421762084544518),(1728,15237542081323072151622),(1729,125906699329699),(1730,13023932792477925957702),(1733,1139516821147672728),(1735,881448370804924729788667109449),(1736,732891937394529156525843619848),(1741,99135717634043377827258376),(1744,16711983273),(1745,128452168759698135313883144),(1748,59156893081821415007425472583243833380),(1750,855784545655701656),(1751,255041944922841821393214185492),(1752,138555109081153),(1753,846806301352297986226297430086),(1757,2109625641027444606211373473775638),(1759,257522661221276436268543426585),(1761,2039897),(1764,9150431803264070909976),(1765,20106967047814817423504619951154987044),(1766,972877036053012616),(1768,1067482317055287450),(1770,12483272762),(1775,8449446548206787207213),(1777,107598382910851808959569961),(1781,1032479775680781190503667769380),(1783,1135012669683114037),(1784,864757654881828889),(1785,70125076996477583451422852),(1789,22972247214591635689095172),(1790,89767206749940588617596984),(1792,864791195288018997),(1793,864783497632882741),(1800,8560194579840548241553),(1801,20273079950280167372304651842767740978),(1803,13208400242012121243686),(1806,118759403888793),(1808,13134604257418516668452),(1812,819747494983802905),(1817,125907571744937),(1823,819754099502686233),(1825,765104375006768962043948638231),(1828,1116992775226073113),(1832,1603338098971156525),(1833,7379508369780556374041),(1836,106115422937254),(1837,1638599),(1839,139103993372860),(1840,3800421132487614603289),(1841,15237474524030059462678),(1846,1117018613012013176),(1854,7969813187894178947217),(1860,7626661416522473662848391411335193),(1861,1139547060871594104),(1864,136355146989688),(1865,13909376508015984435222),(1870,1031427680908894356),(1873,2068969203979851894350259825983492),(1876,90673421260580225223573545),(1877,16980222140),(1878,13134644787616005259300),(1879,125357748199465),(1880,13171245515396144726036),(1882,138551351017593),(1883,136352327770232),(1884,864790092622274601),(1885,16644571261),(1888,12618104422856315822087),(1892,1116992766971650089),(1897,3800484178484351377453),(1898,267426182052009765736313929769),(1899,11400551756698472751126),(1900,12618036870511575359561),(1901,138550545686645),(1905,32644797613767974376046633),(1908,139104060186811),(1909,1139516820744904867),(1911,51180409762775086089909533531787526169),(1915,104465886855320),(1918,10604470301),(1920,1139516821349032106),(1922,1139516821349032090),(1923,762606125114846136958980431892),(1924,93696215524046854884311065),(1929,1139547057784029212),(1932,1135035763789889564),(1933,1134996177076527228),(1937,756693258285949060),(1938,1026932878649893001),(1940,107598678076771388835045412),(1941,125357748330601),(1942,129660541032841276372975624),(1944,120960775135253),(1945,3800484175185883602989),(1965,12214788199),(1967,16980476138),(1968,1139539913710534820),(1978,136902083084312),(1981,1139539363417817152),(1983,125906229338245),(1984,105561103065152),(1986,972878135094853780),(1987,16980459708),(1992,8449581673792694198408),(1994,864780199165861952),(1999,125906229436456),(2002,1116998272918429737),(2004,9150616488240846372984),(2011,1630311),(2019,1116976274834137129),(2020,102262634897459),(2022,99517145063468),(2030,12215050385),(2036,31133566376635756515336233),(2041,1135006622772535420),(2043,1134975279509479447),(2044,2352913036724418733614780240830486),(2046,109962437927015),(2054,103366375415960),(2061,16711983305),(2062,1116958681976741911),(2065,93089501971846010809516037),(2068,100059920670745),(2073,16040960204),(2084,102266795630643),(2089,13208945173718607781929),(2093,4848048047966142291586137914269721),(2095,129661648049189520411271190),(2097,138546518949953),(2099,124825391300854247319855129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462495 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281c359894f13f5 0xc4623b895f0d62 0x27a47b081f10165 0xf42a6851511c6) (w 0x1acc4fd80ad140a 0xbc41182a504fa 0x257c3588a070afe 0x6ec471427d88ee)) (q (w 0x1b3c3148925103e 0xbc5f989c704fa 0xc44375857f1046 0x1acc4fd80ad140a) (w 0x11dc4af86b1140e 0x2c0a0ddc27b0522 0x38c017427b8be2 0x6ec1b684c881c7))) (q (q (w 0x257c01e80ad140a 0x3d46f7403d88ee 0x29c462140ad9a46 0x1e443c98a431436) (w 0x3d61228059162e 0x4c20ddc64f0981 0x71c017413189e2 0xa463c486ec84fb)) (q (w 0x1932152c7bd06c9 0x1b9c14a813f0272 0x1f3c43e8395072e 0x11d4258413f8db6) (w 0xfb638989228623 0x243c1f587111245 0x278c491444b8e3e 0x11de225892107d6)))) (q (q (q (w 0x248423b8091121d 0xf406e844b8896 0x11dc383892288ef 0x2c144004477807a) (w 0x12c62258d831f3e 0x289475587f50cd1 0x12c427289e31246 0x11dc406844b0da6)) (q (w 0x18ec806826e8963 0x1b2423b84b1121e 0xb6a137c44b17ae 0xa7c28d839d16e2) (w 0x11de38789a285b7 0x248a110c221100d 0x256a258c95d1b22 0x1aac6e544c78fb2))) (q (q (w 0x20ca264c5f50d6e 0x83429b838700b2 0x35ec14a839289bb 0x192c2e14393872a) (w 0x302c5b844f18b6e 0x14be08388a68a2b 0x27120b2c61502c9 0x184c49189f9033e)) (q (w 0x11520cfc6150c0e 0x130229cc29f1372 0x16862d0859f89fe 0x310a2d8c10b1151) (w 0xabc16045b78796 0xf2157c66f060e 0x9ac7fe45d58e1e 0x184e1dc898c8beb))))) (q (q (q (q (w 0x270a16fc2df0c85 0x198443146198c2e 0x17d403486188c57 0x2652034c6151d5e) (w 0x1c9433f45f58c2e 0x9ee13d80688c2f 0x1a4305821b13ed 0x1462034c27b0c2a)) (q (w 0x1a210dc4c71a6a 0x7bc56840698bfe 0x35b4568427b8d3a 0x182c4fb83db0be2) (w 0x1840e8813687b7 0x7460b7802e80c3 0xcfa030c55100c1 0x8645314519930a))) (q (q (w 0x2bda10cc7830a32 0xf9c37187170586 0x3aba161c7191346 0x33a21edc5f907b6) (w 0x23643958299064a 0x9b415a45198e62 0xa5c1918d0903ce 0xb020f3c2030b72)) (q (w 0x28ca136c3e7060e 0xb0626389751c92 0x11f2112c2250671 0x54017432381ae) (w 0x29244fb401581ae 0x11142238bb68b73 0x141c6be8895009a 0x81c18a80fd0a6e)))) (q (q (q (w 0x248c4bb89e70c1e 0x22e44da89f912ba 0x4d21c6c337071a 0x10cc36544458326) (w 0xf861f0802e888f 0x18642ff869d0cfd 0x22445398cb88a0f 0x15ca319c6190bfe)) (q (w 0x3e425a8b3d0c5e 0x18cc4488475043e 0x9ac119801f004e 0x19fc03485070be2) (w 0x18642ff889119ce 0x18cc10f8208803f 0x18bc335883d09ae 0x339c00f81e90bd2))) (q (q (w 0x11d42f8826b14e6 0x17fc33f889100d2 0x6141b0401f8c32 0x1d44e5406986be) (w 0x245207cc15d02be 0x277a0c2c0db01a6 0x7a635989f714e6 0x7741c684e51405)) (q (w 0x72a0eec4430862 0xe9c424883f0e46 0xef42218d2303be 0x72e1e083bf005e) (w 0xb6a01bc22f006d 0x294110803703ba 0x5b441f81830886 0x77c78d88490106)))))) (q (q (q (q (q (w 0xe9c19385810396 0xef42218d230782 0x153a01bc3bf005e 0xefc01b802f0e46) (w 0x1a9c44485d4806f 0xbc1de84431a46 0x37c43d416d877e 0x70c02a834303be)) (q (w 0xdc3eb814502da 0x77c1e08849074e 0xef41df802f1a46 0x111c2ac40558886) (w 0xef41d3805512ee 0x110c69180370782 0xf041df8f1900ab 0x5bc39181c6828b))) (q (q (w 0xe9c0a28d11010a 0xdc1de81df01be 0x110c69183bf005e 0x130201bc3c100aa) (w 0xbc01b83bd0192 0x198c53a4055877e 0xbc1de83a700aa 0x25a201bc037077e)) (q (w 0x193c1a940558cc6 0x279a02ac0550982 0x24450140858a6e 0x39844f240c98e3e) (w 0x32638c80c881bf 0x1d5a0a2c493005d 0x37ec35288f5027a 0x34244f282cf1302)))) (q (q (q (w 0x13346f184f10b86 0x345c2ad82711d52 0x1ee439d87a9146a 0x35c191881f0f76) (w 0x191417981ff006e 0x277c02a81e91366 0x182c45a87230192 0xf428f809113ee)) (q (w 0x4f638f837f0e1e 0x4f401780a90925 0x2444d989f70c16 0x147c02a82f3006e) (w 0x1c8c4ef864506fe 0x1c7c387803d0192 0x32439189df164a 0x1b3450e8f0680ab))) (q (q (w 0x2a64ab833701ae 0x2942064c5451559 0x136c0118537070e 0x266a09ec081066e) (w 0x1a520b6c94909ba 0xdec4d1416f954a 0x8620c1c96319c2 0x40a40c141c3901a)) (q (w 0x71e0778caa8307 0x50a0e5c0550801 0x152c02d4143913e 0x28e1e980a280b7) (w 0x11e20eec6c71499 0xe1424441df86d6 0x8267e6826c83d3 0x1f9210cc3830645))))) (q (q (q (q (w 0xe3c64142218e1e 0x9b63568c508467 0x3020f1c6b703c5 0x1a7c1a540c18a7e) (w 0x5a63298168859f 0x64216dc3cd0751 0xe140fa41918d66 0xc8e22e898083eb)) (q (w 0x221a5c3c909cd 0x1542b4400986da 0xdfe1b5872686a7 0x12121c6c3b50811) (w 0xdb405940f781ee 0x2b63b480ac8167 0x5921d4c5371129 0x17ec0cf4165870a))) (q (q (w 0x4ae1a1812a833f 0x36a21dec0551ddd 0x1b0c21043bf8d66 0x4f6193813c8783) (w 0x3d212bc3b704ad 0x339404440f586d6 0x100635984ca8113 0x4b20ecc3b703b1)) (q (w 0x3b04517412d876e 0xfbe36383ee8813 0xe4a09fc3b9027d 0x9ac0634393876e) (w 0x1086219803c818f 0xf2218c6fb0079 0x108c01e44298852 0x10ce318803c8847)))) (q (q (q (w 0xf221dc43b0079 0x10ac01e44398872 0x10b6216803c8857 0xf221bc4370079) (w 0x1a0401e4435886a 0x1176317803c888f 0xf223cc5710079 0x1bfc01e44858e06)) (q (w 0x124e380803c8913 0x164a01ec6fd0079 0x38401744cb8dea 0xfa61f4802e81c3) (w 0xba1f8c3f1005d 0xf5c01743f787ee 0xf961f2802e87af 0xba26dc57f005d))) (q (q (w 0x72401741c5838a 0x3ae075802e8393 0xba041c083005d 0x6e4017407f80fe) (w 0x139e2a3802e8373 0xba1fcc3f9005d 0x59c01743f387e6 0xbe0b5802e82cf)) (q (w 0x21a0a4c14d0291 0x5340464087829a 0x5ae0a683fe811b 0x2a8a1fec14d07f9) (w 0x14c482f414d829a 0x1224228803c87ff 0x124a278c70d08a3 0x117434a45078b06))))))) (q (q (q (q (q (q (w 0xf942d7897a8a3f 0x292470143e587f2 0x1e0411f89ca8a8f 0x1a4434485db02ba) (w 0x290c39e873b0ca2 0x1eec3dc8af91daa 0x69c31c83170f66 0x3dec4bd8191074e)) (q (w 0x1904376856109b6 0x17cc4c9889d0dd6 0x151c10380810b6a 0x1e2437581cb04d6) (w 0x1baa0aec8cd0662 0xef20e5c5430f12 0x39443fc883b0f7a 0x151c10386b30396))) (q (q (w 0x2924466815d04d6 0x16400a8eb082bb 0x19ec0f2423f9ca2 0x176433b846501f6) (w 0xc5c5218af91992 0x28ac4bd87b30092 0xf8c1de80d7034e 0x8fc14883a707f2)) (q (w 0x16d42f98993113a 0x120c2728f810a56 0x1acc2a489951336 0x1e2c521824a8093) (w 0x3dc19787290f66 0xf8c06b897b062e 0x7f414883a707f2 0x2274024820d0422)))) (q (q (q (w 0x9ac2da85f31326 0x3e042958a49119a 0x15244ca899b0906 0x43c1ff40498d66) (w 0x21143bf823701f7 0x3dc394878b0496 0xa441fc83e312f6 0x2274106821103fa)) (q (w 0x2042da85f31326 0x120c29d84f906da 0x265446682a11336 0x5744878a491576) (w 0xfe41b2897a821f 0x388408882910d52 0x1fcc41882371ca2 0x265427c86b30f66))) (q (q (w 0x2334150899b1576 0x43c0ae890f1492 0xf42c18db2821f 0x2ecc2ec823b0cea) (w 0x120c08788111486 0xa84386853b1336 0x17cc0c18abb132a 0x292446680810b6a)) (q (w 0x1b4a087c15d121e 0x43c0ae890f0092 0x124c82d84888093 0xc7451b8348821f) (w 0x1f1c2d68bdf098e 0x60c08785cb0806 0x265429a86c912c6 0x2924466899b1576))))) (q (q (q (q (w 0x18a44cf85b50be2 0x164401e410f8c46 0x1242aa84c683cb 0x18a44cf810f0686) (w 0x1bba024c6c90c46 0x124368410f89b6 0x7f61fc82908093 0x42c15085b30662)) (q (w 0x57445183431c02 0x432108c049121e 0x38c1fc851b08c6 0x212a125c54d09b6) (w 0xa7434983318f3a 0xad41c88241092e 0x34640a68b1704f2 0xc9c329810d0832))) (q (q (w 0x191c3b387a90e76 0xe9c65d87b9146a 0x43635982070c16 0x122432181950879) (w 0x1bac7bd845d007a 0x92c08683e30f12 0xe9c65d87b9146a 0x23344ca83431c02)) (q (w 0x243c0ae88a30422 0xcc414e410d8092 0xad434983930482 0x346458b84cd1962) (w 0x1ea451a87670806 0x1ee424487cb0e76 0x18e431e8a390f66 0x191420c80590612)))) (q (q (q (w 0xa4427c84db1ef6 0x4343fc86ef0dda 0x57410388a3132a 0x243c4c9889d0c16) (w 0xc541a180491c02 0x266c6a988cc821b 0x153401c85f1132a 0x267c36986d10a92)) (q (w 0x1244878e01021a 0x3984206410d8686 0x1b4c80d89951336 0x131c7ba8049121e) (w 0x11420aec6c9021a 0x139427c86930cea 0x3dd465b879510aa 0x194c20c83431012))) (q (q (w 0x1240db890f0c16 0x1b2408684c7101a 0x136a0cac15d133e 0x33428d8543034e) (w 0x3f429a8bb70232 0x118c0ca899b009a 0x1e6457187730b8a 0x20247ba8cb70f26)) (q (w 0x182c0db84190686 0x267c3298049121e 0x434263880d02ba 0x290c82941958d92) (w 0x2e1420187910912 0x6544ca88a31952 0x5744cf81b70ca6 0x131c40688090832)))))) (q (q (q (q (q (w 0x243c3648343021a 0x160c01e410d8092 0x8ec2ef8ed90cea 0x1fcc4088a4306c6) (w 0xe42418f81046e 0x1b4c29588cd009a 0x13c20aec99b09f2 0x5743128ccf0bc6)) (q (w 0x26542fa86d10542 0x4344b18a490606 0x1261638049121e 0x1212086c3f90ddd) (w 0x1b7c3f9415d8842 0x12400c89a4832b 0x158435f855c8033 0x6de29a8c248093))) (q (q (w 0x146a00cc0190da5 0x1222108c0e30aba 0x19d433c824b8842 0xc262528ab6858f) (w 0xcc624185350935 0x378a1a4c2070e71 0x1a1b1c20716b2 0x2cdc15a40eb81d6)) (q (w 0x24e420c8235077b 0x165455b825f0f12 0x26544ef85430c8a 0x1b3438e89a50a66) (w 0x286c3d488690e22 0xc9c135832b0f72 0x18541c286ad0102 0x26521f1c0191346)))) (q (q (q (w 0x29fa1fcc99f0cfe 0x267c38d87b70bba 0x1ef4197831712f6 0xfe429986cd10e2) (w 0xf8c0f8820703fe 0x18541c286ad0102 0xf8e4cd80191346 0x146c7ca8c450779)) (q (w 0x118c20c82350476 0x267c6f187890b1a 0x277c3fc8645049a 0x2694366852b0a86) (w 0x1cec3d48a3510d2 0x1ee450d87110e3a 0x9ac1f189631466 0xe143568081064e))) (q (q (w 0x93600c89a30c2a 0x2664210863d0911 0x277c26c897b12c6 0x1c241b18317062a) (w 0x24e44cf81cb0ca6 0x1ab42a1851b08c6 0x644d18615070a 0x1c6c2a2824d019a)) (q (w 0x268c38e80191346 0x6461b424d8032 0x81c6f88832877b 0x644d183850c1e) (w 0x268a1f1c24d119a 0xfe646680191be2 0xaf410c855d1679 0x233410f867f1056))))) (q (q (q (q (w 0x1b3443887bd077a 0x19141f1899f07f2 0x268c1c286ad049a 0x23321ffc0810032) (w 0xd4e4ca824d06a6 0x1b34438879b1056 0x19141f1899f07f2 0x268c1c286ad049a)) (q (w 0x18541ff80810032 0x2ada1f1c0191346 0x28cc079896314fa 0x644d186ad0232) (w 0x46406b83088233 0xe8c4d2411990c6 0x4644bd86731536 0x1ef43a0879b06a6))) (q (q (w 0x26540268c7f10e2 0x1ab404083f91122 0x93446689a3070a 0x4661f183bd0032) (w 0x1c842e382cb1d45 0xc6c3cd8ae31362 0x21a462b81f50d4a 0x14fc2ab804d10e2)) (q (w 0xe144c9889d00a6 0x268c307824d119a 0x4644cf82070032 0x1ef4571840080a7) (w 0x2274744887110d2 0x644d186ad0102 0x267c307820700a6 0xe1412688cd0232)))) (q (q (q (w 0xba029c0191346 0x1c244d1402f80fe 0x1c742c7407f8032 0x29414480c30a22) (w 0x359421c811f0242 0xaf41af8aed0246 0x644d18f9504a6 0x71422d407f80fe)) (q (w 0x131c1f58dc88233 0x43e1f8810e823f 0x311c48483791289 0x26341d884c68243) (w 0x7d63098a028247 0x124a126c4290911 0xdbc4ae42538852 0xdd446f42cb92ee))) (q (q (w 0x60e0c188cd1192 0xc26216842b0149 0xd4e0e683e908b5 0xdd6491800f12ed) (w 0xb421d1c31d0751 0x2fb21f1ca3308fa 0x10e424443f9841a 0x14e029890e87ff)) (q (w 0xefe5118835077d 0x104c0ec846b0725 0x100601281d083b3 0x8ae07683f30455) (w 0x8421f9c5430219 0x2b847f944018802 0x248c2b689c4881b 0x26477e443d93f2)))))))) (q (q (q (q (q (q (q (w 0xa7c1ce4451874a 0x11960408bd2853f 0xce2235c42908b1 0xc3a24bc3e719f6) (w 0xc3e24484590866 0xd3224dca491405 0x17942958137127a 0x11ac05d8455074e)) (q (w 0x25741c28893039e 0xd3621480031246 0xd34252c30b08b1 0xd362148893039e) (w 0x10a444981cf0949 0x2cd45858c96894b 0x2702278c04d071e 0x14fe2e7866b08ba))) (q (q (w 0xb7e22e82df0bd9 0x3cac4fb86091385 0x88417c83ac8a8f 0xeb623c8b3a8443) (w 0x71e0e38b9f1091 0x116459d84790925 0x74c02f83090a9b 0x155e20184888a9f)) (q (w 0xd7a14fc435053d 0x18405244358e9e 0xcfc28a80c88ab3 0x2444fb451581d2) (w 0x10b42c840918e3e 0x1b4a2b4c03d0912 0x267c5578a830a2e 0x2aec4df456d8122)))) (q (q (q (w 0x15ce18683088ae3 0x15b42bfc71713f1 0x7544be456d8542 0x724372825a8b03) (w 0x1a212dc4e90372 0x72422d40698852 0x87c5a4851a89d3 0x1b3452383548b27)) (q (w 0xdec35d853701fa 0x170e21984888b67 0x15142c745c7814a 0x127e2a5849e8b97) (w 0x74c2a8813109f9 0x1ae05d806a8263 0x13f62b6871113ed 0x1fe42b6871d13ed))) (q (q (w 0x267c27e89f907d6 0xa0c42c40918122 0x10a4129835d0b22 0x278407980fd12e2) (w 0x1b7c413859c8507 0xdb44b882530b06 0x1c3436882831992 0x14ec48e889713c2)) (q (w 0x35c423881f09f2 0xa0e0d3809112ae 0xa0c27ec303137d 0x158437683f113be) (w 0x236c4fb8f5f0dd6 0x277c38e89f71492 0x15b442381ba8adb 0x2444ab80590377))))) (q (q (q (q (w 0x176e21184928bab 0x16e22eec30908ad 0xafc2f645e3902a 0x1a4c11d82450cea) (w 0x163c27a82f70252 0x1ba419b864503a6 0xc5c5bf852b0ada 0xe1430a8c450baa)) (q (w 0x26240f487b90ece 0x2444ab85e307b2 0x1c740dd85b9123a 0x19d412641298b72) (w 0x1c242fac693057f 0x74c2c784f505ee 0x14ac2b686e90c8a 0x31142ea831716fe))) (q (q (w 0x1ee43b383850c2a 0x178c1ec898903d2 0x16e448e809112ae 0x1c7409489710376) (w 0xa844fb41298b72 0x32dc00a84408bc7 0xbdc3698549137e 0x31142ea844313ee)) (q (w 0x4a446d83830376 0x110648e809112ae 0x262418b83ab02c9 0x6ec2ea87f907b2) (w 0x24744ab812911b6 0x27a1d5c0910882 0xc5c3de89890432 0x14f455e8b7f10e2)))) (q (q (q (w 0x110419b86150756 0x311409488db0706 0x20448e85d50376 0x1222094c09112ae) (w 0xa0c2b841bb8846 0x3aac2b084db0982 0x236c09489f70dde 0x13f2141c5e30b72)) (q (w 0x225c1b680fd1992 0x35c09489f713c2 0x16e446d83f1034e 0x2444ab82830bc6) (w 0x16440508afc8507 0x25c43868253049a 0x27dc44b85e30506 0x1162141c1290ada))) (q (q (w 0x11e473e8b3b0612 0xc0e985450b46 0x15b43fc86e90252 0x3cac2d880a88757) (w 0x2444ab83870102 0x68c53084928153 0x2f7c3c68403081e 0xc5c29b813d01fa)) (q (w 0x28f468a881101ae 0xe1c04080230f66 0x255c054849113c2 0x2a64c48091066e) (w 0x2cec09e843304fd 0x934214847913c2 0x236c054897104a6 0x4a404889570756)))))) (q (q (q (q (q (w 0xfc42d383a70506 0xa0c38487f907b2 0x24438e82828123 0x267c38f85e28123) (w 0x135c25a40a98122 0x267c39180a88253 0x11e437240918122 0x108c054c49308ae)) (q (w 0x51c0418006827b 0xf842ae80e303a2 0x52c017408384fa 0x38c200402f8aba) (w 0x27e20a3c55d0a8a 0x1b920d1c0910e22 0xa0e22d8455085a 0x15fa19bc215038a))) (q (q (w 0x85412d40918122 0xeae21c880a84b7 0x27da1f0c3090911 0xf5c1ce41a38346) (w 0xf5c22a44018846 0x68a220c1cd0846 0x422048c0910542 0x10841af41a388f2)) (q (w 0x10a45f789b8896b 0x13f623c825289b7 0x136c2b6c46b1676 0x129c01281668ae3) (w 0x1b3c23c80830296 0x38c10885a30b1e 0x96294827d0aba 0x3ada041c9d91d6d)))) (q (q (q (w 0x1c44041414b859a 0x14a600c89a2894f 0x1574012810d1405 0xfdc3774025894e) (w 0x280c1fbc4e7021b 0x4da2bfc4c7059a 0xcac13c80cd007e 0x80c01b87bd0f36)) (q (w 0x182c04845b985e6 0x16e43298cc08bab 0x151410884630406 0x244012827d0baa) (w 0x9629484a70afe 0x9601282cd1241 0x9438f81fd1349 0x129c75a41fd894e))) (q (q (w 0x1ef41f244a7804a 0x171438f883b1292 0x151410887f908c6 0x129c273810d0ca6) (w 0x7f410180250c1e 0x1c7c48741fd8122 0x303a012c02503fa 0x14a411584c700aa)) (q (w 0x43402a84c683fb 0x7f41f2c4e702b2 0x1c440fec0250a52 0x342420444a7934a) (w 0x1ae430786ab0992 0x129e1f984a68b73 0x1542f1c15911c1 0xfcc115871512ba))))) (q (q (q (q (w 0x7f601281fd094e 0x20c115c2a11405 0x20e012852907ca 0x194c0b643f38e22) (w 0xfcc4d284e7021a 0x183c0fe8025119a 0xc82086c0910106 0x1c7c04141fd80aa)) (q (w 0x1fe44914083821a 0x112c13789210e2a 0x243c46180551212 0x3f1a012c0250106) (w 0x940a580838542 0x15fc2f1410d8a52 0x14a41be8389021a 0x1c7c54d410d804a))) (q (q (w 0xfdc4d2414b821a 0x43475c871f0296 0x111c1ff4025804a 0xa84490410d814a) (w 0x940a5c90f0e3e 0x32c43ed8692804b 0x2c9c29984190696 0x1ef44cd8789058e)) (q (w 0xc5441d81ab12c6 0x1e9c76a8cdd062e 0xefc029883310aa 0x277c3fc8645074e) (w 0x183c3558993113a 0x252410385291d72 0x1dba190ca9b134a 0xfd414843898b6a)))) (q (q (q (w 0x1ca4370820e87e7 0x272c3a383010f9a 0x1dc14b853300a2 0x9e4366840300ea) (w 0x122465882b9056a 0x1f2c3d6879b10d2 0x20ec57186390c7a 0x1ae42e284c11062)) (q (w 0x3244cd846309b2 0x1aac4c9889d0216 0x106410185290c1e 0x150c4ef83f30ca6) (w 0x83e3fc8a37074e 0x11b420487e90b11 0x17142668d09052a 0x32c415a88051a52))) (q (q (w 0x20443d6879b15c6 0x1b34433887110d2 0x68435c853709e2 0x644c9889d1336) (w 0x80c294860f0d56 0x83c0ac80910ca6 0x10643fc83a7146e 0xc8454d89a507e6)) (q (w 0xe920d0c091004a 0x83e1258421086a 0x136421c85590901 0x1a1c0648515000a) (w 0x184410783fd0a86 0xcfc7c281051dfa 0x58c2a280e917ae 0x24401283210a52))))))) (q (q (q (q (q (q (w 0x58e00c81a11f4a 0x2420d0c74b00a1 0xaa4189424b87b6 0x10cc22e81bf014a) (w 0x3bf410743018aa2 0xc8638c8162841f 0x54a1d2c0d30eb5 0x1ef4244832b0806)) (q (w 0x378c260883b0c7a 0x151428d846309b2 0x127415c87df0a86 0x81c30583bf0f4e) (w 0xdc17e89df0c8a 0x9c411d828e82a7 0x39c5ff87b90e76 0x8d41498153019a))) (q (q (w 0xefc3d3849d1d52 0x81c24d89df0c8a 0xc8401284c7006e 0x58c17e80910c16) (w 0x11240cc8136806f 0x122413c8403007e 0x20ec31e87e10f36 0x118c26c85c50982)) (q (w 0x194c2a189df0192 0x70c50182030786 0xbf401b82cd01d2 0x58c01280910c16) (w 0x29201bc3210a8a 0x145421c81bf0d46 0x25d40748543030e 0xdc418f82cd0936)))) (q (q (q (w 0x15140b1803706fa 0x1c7c0b140378642 0x178a01bc03702a7 0x280a0c3c71903fa) (w 0x6fe406833d07ea 0x27720fec5351ab5 0xbcc501897507be 0xc842f181bf0542)) (q (w 0x58c01b8025030e 0x20344468a02837f 0x23d406784b2846b 0xa5414c8dfb1396) (w 0x13342e28805052e 0x1e945718795056a 0x2943ee87df014e 0x100c21d84490ea6))) (q (q (w 0x80c0d283ff0912 0x194c30583c305e6 0xad414b88f4819f 0x2eec3d280d51962) (w 0x14d40fe8793080e 0x80c0d28d690ea6 0x35632983c305e6 0x164c23c84310a5d)) (q (w 0x3544e1821f0b42 0x33c31e866909b2 0x26cc041809113ca 0x26342a182a1116a) (w 0x279206ac9df07be 0x33e45a89b3019e 0x28417382e91b59 0x24406a80cf15fa))))) (q (q (q (q (w 0x26344ef82a10106 0x178c1508a0307be 0xc840c381bf046a 0x960128163006e) (w 0xde18e83a913cd 0x960a581530049 0x20e54d81cb1349 0x28640d81db1025)) (q (w 0x2522067c4a30049 0x51c1d38e1d084e 0x1514294809104fa 0x33c4a440d5932a) (w 0x266c29980d51306 0x9404889950c1a 0x33e4b180830a52 0x59c04580b70b1d))) (q (q (w 0x165409784711922 0x157413e80e30422 0x20b205bc0650a8a 0x4cc55b88af057a) (w 0x1942a285430b2a 0x258c294836f062a 0x35629483c90e36 0x151406a89731291)) (q (w 0x24406780b700ca 0xeaa05bc0250106 0x2dc03f850b0136 0x1d0a03fc0250a8a) (w 0xc741d484030a0e 0x5b44cd8867146e 0x1aac4ca85b1166a 0x1fc0c188cd0106)))) (q (q (q (w 0x1fe44b186bb0032 0x2e6430389df0c8a 0x33aa04dc5290122 0x3f429485370d76) (w 0x2de46689631336 0x2dc242863d0b41 0xea443384031022 0x28dc29b831d0d9a)) (q (w 0x2334355816d1336 0x258c35d80190306 0x277c32287f90a86 0x26c10f85290c0e) (w 0x1fc04180911732 0x23342aa816c8137 0x14a404886070c8a 0x20c0128b9913be))) (q (q (w 0xf1a03fc09b00fe 0x91c48a40838212 0x122423c83008137 0xa8446f40b78926) (w 0x356831807e819f 0x168a097c2a105a1 0x38c04f8167179a 0x27e2a2854304fa)) (q (w 0x19a421984d70509 0x2c7412a851f0bda 0x151c2e284630a36 0x277c32280911cb6) (w 0x151401282cd093a 0xc02099c0d50a86 0x2dc5688ab3086e 0x53409985950c42)))))) (q (q (q (q (q (w 0x28d415c8071013e 0x16ac76987b90f52 0x150c04884c7041a 0x1fe41d389df0c8a) (w 0xb3403f849d05f2 0x94251802501aa 0x8841ef898c80e3 0xf9402a8373098e)) (q (w 0x94135807102b2 0x4bc03f80d5093a 0x1fc38f802504d6 0x20340e188de804b) (w 0x1fe12d897680e3 0x11e4372802f0bb9 0x1574272813d0b46 0xa0a017c1cd042a))) (q (q (w 0x27e01281cd042a 0x21ea05bc4fd0dc9 0x4c422a8ae500d6 0x734070833906a6) (w 0x10044c640d587d2 0x134c2548f2481c3 0x38c108858f03d6 0x4be2ae81cd0a8a)) (q (w 0x1fa4442846d06c5 0xae426780790ea2 0x1e9c023804d0082 0xbdc1fc83bf1a96) (w 0xf2c10686b30c16 0x4bc46f803b0cb2 0x24844d988b51406 0x9404884c70542)))) (q (q (q (w 0x2a2c1a0412f813e 0x22a098c6371cb6 0x140c27f83410052 0xa610f858f0a36) (w 0xa44e1841b0261 0x2484501897511be 0x1a406a81d10542 0x157409783e901da)) (q (w 0x9404881cd013e 0xa7c4dc80a88053 0x26e422b408b8846 0x4c645189c4825f) (w 0x23ec2f581010815 0x2444e186371cb6 0x2794490836b116a 0x121c2a085208267))) (q (q (w 0x20744f281330922 0x168c3e685830fda 0x34242b085650ad6 0x182c75686470692) (w 0x237c0e986af1366 0x204451e8081004a 0x1ee451a8cdd0f66 0x248404883cd1976)) (q (w 0x1c42638b57027b 0x237c2a28c7d1242 0x1c601482a11406 0x25d40a3c0b708d5) (w 0x9446f81d300e2 0x34544c640718542 0x345c175891b083e 0x15ac09984910646))))) (q (q (q (q (w 0x191c1a48d090aca 0x26cc012860b1d5a 0x28f41038081116a 0x1ee451a873b0f66) (w 0xf3476a86af0012 0x24841bb8091062a 0x1c4501802918fa 0x14d40ab41338542)) (q (w 0x65a0a5c0fd036e 0xb0c263414d88f2 0x4ce1508a030266 0x13465b82f104e9) (w 0x28041788d1682a7 0x1f343c581530646 0x28d46f18d090c8e 0x15942b587b90e76))) (q (q (w 0xf3406b8bed0656 0x26cc2638b571a6a 0x2484048860b0d5e 0x55e1f3806882a7) (w 0x2440a9ccdd02a5 0x35c19587b9146a 0x2d5c26383cd1a6a 0x2484012897502ae)) (q (w 0xa4038813318fa 0x4f2038c2a11406 0x24432c89210406 0x171423180c88267) (w 0x19641018ae30092 0x116421681088193 0xc3a09ec1d305d6 0x3f7424741638612)))) (q (q (q (w 0x58a0b3c1d30a8a 0x4f41398167048a 0x4dc01f80c90f26 0x131c24780e90496) (w 0x248410183430266 0x151401281d30122 0x217c10740c991be 0x10a422c845502d6)) (q (w 0xd9c035413383a6 0xb64082833f026e 0x4cc1af848f01d2 0x3244ba842908b2) (w 0x9446f81d30a8a 0x1c41508a030052 0x1afc3b9814a80d7 0x1341bb87930f32))) (q (q (w 0x270c757804d17a2 0x3264f283770122 0x100c2118fc917bd 0x1f04024858e826f) (w 0xc2409b81d50a06 0x3bf2024c21f06ee 0x124c1cf813d88f2 0x140c1c5414b87a6)) (q (w 0x11e44dc80a51d22 0x1224249843308ba 0x182c024816d843e 0x9404880c913ca) (w 0x1abc49083771a8e 0x28d40a940498122 0x2484263821b0f72 0x1ac02480910cb2))))))))) (q (q (q (q (q (q (q (q (w 0xa840148a0300e2 0x54e42f81068193 0xd7c13089b908b2 0x60e012842906c2) (w 0x54439583250195 0xae4401807502b6 0x7cc3d682f70b76 0x20ec41a85650ad6)) (q (w 0x60c69e84a11062 0xd844c680f30db6 0x25d421480c90af6 0xf3c035810b0092) (w 0x280c03882030cb2 0xa8449089b3116a 0xa601280910052 0xa2024c5030fed))) (q (q (w 0x74c141406b8e22 0x2d94062407187ce 0x140c1b380db0fee 0x4044e2845f036a) (w 0x8f44f385330206 0x1cec5cd886b10e6 0x1ee462b8a3d0e7a 0x29c1d987b30f76)) (q (w 0x10ac4c781910dca 0x100c211842d0612 0x26d445c86bb0886 0x81c0e9860f06f2) (w 0x3262f1807112ba 0x6ba065c45d0911 0x14cc4e28d110ade 0x494065415193ce)))) (q (q (q (w 0x1ee439d8a3502a2 0x81c1d38c571976 0x3c0658d10824b 0x12142d186750ade) (w 0x49422b86e508f2 0x257404f80c90a8a 0x248c2f181d300e2 0xa4012809100d6)) (q (w 0x8442318168801f 0x1ee462b8a350a56 0x108c4c781e910fe 0x13fc688407192ba) (w 0x15140a8409f8fee 0x27c4e280c718fe 0x1b246a380cb0aee 0x183c1bc86bb0d56))) (q (q (w 0x354038895d03a6 0x9401489230686 0xa641c940718122 0x1e9c1ca834b013f) (w 0x80c1df8a390f9e 0x59c4ae40c78ca6 0x26d445c8343018e 0x244491860f06f2)) (q (w 0x1c456e84030052 0xc24053800f0bc6 0x94211898f063a 0x59c0b140c980d6) (w 0x15140a8898312ba 0xd0c3558d470196 0x244491860f06f2 0x1c401281d30052))))) (q (q (q (q (w 0x324007806b0bc6 0x73410a8456801f 0x25dc0e9814680e3 0x3c012806b0bc6) (w 0x1104799898e8193 0xc9c1c28133069a 0x15146e640d59246 0xd7c16c80a50176)) (q (w 0x116442f80d512ba 0x178c4bb842903a6 0x24400780c900d6 0x4ba007c029004a) (w 0x3a4c36640bb8ce2 0x35629b80fd0193 0x279a092c44b00d1 0x248c1c7858301aa))) (q (q (w 0x263a06ac9770d76 0x1aac2018423006e 0x35401bc4930c1e 0x183c355802512ee) (w 0xa403589230122 0x11bc05d40d5801e 0x21c43de86730046 0x279c03885370d9a)) (q (w 0x183c35584790dca 0xa4491838f0122 0x25740408429001e 0x1ac01280d502ae) (w 0x2ee01280d504a6 0x194c40284f10b71 0x219c408820305ee 0x21a457188710f36)))) (q (q (q (w 0x183c1c785370d9a 0x279c06ac6ab0d72 0x3c49189b50b06 0x1ac04880bb0052) (w 0x248c01b89768177 0x3c03580bb04a6 0x3e01280910052 0xa64e881d3019d)) (q (w 0xde21484db13a1 0x754035c5451cf9 0xdc18480cf0177 0xa4012800f08f2) (w 0xa623c800f004a 0x1b9a01bc2a113c9 0x21e42b0855d0776 0x140c3e0858f18fa))) (q (q (w 0xa8416889c3026e 0x9ac29580370a6a 0xa404886af001e 0x263436d830903aa) (w 0x350a067c0250846 0xb4409b80fd0d8e 0x9ac06780370542 0x940148583001e)) (q (w 0xf9c1508e48819f 0xa400780cf0b02 0xe4a067c0250612 0x131c14c83530ad6) (w 0x21e42d783950dce 0xc743e08a1b0f0e 0x26cc45a82d1026e 0x1abc13580370542)))))) (q (q (q (q (q (w 0xa400784791676 0x1b6c18480a70806 0x33c1dc80910cb2 0x4be0128423131a) (w 0x15bc13480050119 0x163c06282890c42 0x270c28180631c22 0x160ea852b0a6a)) (q (w 0x51e3ae8255024d 0x18b424188130a4d 0x9ac16886c7028e 0x3f44e185830122) (w 0xd620adc26b05a2 0xa24316823b0f82 0x140ad8063028e 0x1b1c18e83530916))) (q (q (w 0xa841688e4901fa 0x2634067812f006e 0x108c184842b0862 0x2cec048826b0806) (w 0xa423c800f004a 0xf5429c839c800b 0x1b1c07e87fc806f 0x32c31084b680c7)) (q (w 0x270c1c4816c819f 0x204401b898d00c6 0x1c426380090f66 0x2cec2c186af023a) (w 0x9ac16886c708f2 0xa400282a113ca 0xde0488025001e 0x4be0e683d708ad)))) (q (q (q (w 0x14d44e18e5102d9 0x2f7c1aa812f0156 0x1ecc3dc8a3d146a 0x131c1e5831514ae) (w 0x1abc221898d0146 0xb4436380fd116a 0x270a0a3c9e504d6 0xb4436380fd0ffa)) (q (w 0x38840b6415b84d6 0x1ee44088a3502b6 0x131c10685af0f66 0x1abc0e6845707d2) (w 0xa40a3865913ca 0x3c2c184791676 0x1d720adc091004a 0x162a0b3c43304b2))) (q (q (w 0x26e40b385b50906 0x1abc4e1853508b2 0x9ac168831d0d8e 0xdc0a386db13ca) (w 0xa842c184791676 0x940078029000a 0x388406741698122 0x15e451a8beb007e)) (q (w 0x16bc22b87b90332 0x2cec263816b041a 0x33e10f839108f2 0xfc2558a6b0225) (w 0xd5411d82890516 0x59c31687c10eda 0x122c0cc89b90aea 0x5a410f80cf08b2))))) (q (q (q (q (w 0x51c18e83b902b6 0x3f436380370cb2 0x9ac15082d113ca 0x9459d80910d5e) (w 0x140148479001e 0x270c29a8e12806f 0x1302067c26b05a2 0x21c00384e3054e)) (q (w 0xa24145805d0956 0x21c1288126810f 0x59c24580cf0cda 0xf4c4c686db063a) (w 0xb444f28e49023a 0x7542ba85790542 0x114c22c81cd1372 0x1abc1358005006e))) (q (q (w 0x9423c8b3b0122 0x11aa002c029001e 0x11e459d800509b6 0x237a002c00f004a) (w 0x9ac150807d00d6 0x9418481d5001e 0x131c80e82da8053 0x16b452085ae806f)) (q (w 0x8541a984c71c92 0xe542b5809e80d7 0x1f043e18787027e 0x122c14440878db6) (w 0x363a04fc5a5017a 0x270c28f85b50bee 0x33c10f84b8819f 0x21dc31c87cb0726)))) (q (q (q (w 0x4fc37384c1106a 0x8ec04f85610ade 0xf9c32c808706b2 0x16041d3806b006e) (w 0xa44f280fd0d8e 0x29c0ea86db063a 0x10b4184898d1676 0x26cc35784030846)) (q (w 0xa8403e82d1116a 0x9ac0488025000a 0x142494029801e 0x7043ff40058052) (w 0x32a014c45508a6 0x95432e40378dbe 0x16388800480d7 0x21e29583130b61))) (q (q (w 0x1b3204fc1ab128d 0x2ec2f14085810a 0x100c35589e70752 0x25dc211898f063a) (w 0x14184822b0c0e 0x33e0488025001e 0x8c50d88690109 0xb2c4ae81d311c2)) (q (w 0x1c420f84590c0e 0x1aec3558307023a 0x3c002822b12ee 0x8e0678091004a) (w 0x322042c1d30a99 0x14dc35585830c0e 0xdc68840c98456 0x169410f856f138a))))))) (q (q (q (q (q (q (w 0x1d9c34984f50016 0x194c366886710da 0x1aac22c82eb0c0e 0x32424286750a6e) (w 0x8ac35d837b01fa 0xde567811a8017 0x21c4264874103e2 0xb9c30386cd0ca6)) (q (w 0x6644dc844f0866 0x3f406484850016 0xdec35d86ab0a6e 0x23844f389c90456) (w 0x25dc0678023010a 0x244012800f000a 0x16012800f0ae2 0x2a2005c6070121))) (q (q (w 0x3e00280250b4e 0x3a4405285010b95 0x122415484790866 0x194c77180cb0926) (w 0x24844ba84c705ee 0x14166800f0122 0x19a2007c02503a6 0x8e3768eab0c7a)) (q (w 0x12064c7f90009 0x3544a940cf8a86 0x131c40f89c28227 0x44c48441279242) (w 0xe8c4a9411388c2 0x4ba09fc5e5128a 0x18a097c493075a 0x204424989c30b06)))) (q (q (q (w 0x16bc79987b302da 0x18e4f284c712ea 0x14ac26084d70b1d 0x51e79985e50196) (w 0x131c2ea9049018d 0xedc49089b3116a 0x12220adc091013e 0x3b240ad40298052)) (q (w 0xfac26382a11242 0x3241ec83f10b4e 0x29c2148403000a 0x4d20adc0250612) (w 0x150c2c78109017a 0x251205ec1590a8a 0x21c1ad83a309ba 0x1b244ef85430c8a))) (q (q (w 0x2f400580910d56 0x10b4184844d02b6 0x169c1d384030852 0xf641f583f1013e) (w 0x24400280250192 0x3241f5800f017b 0x49a007c025000a 0x18a084c21f09ca)) (q (w 0x56471f81090da6 0xfc404f85a7001e 0x9406483d907d6 0x3e05e8091000a) (w 0x2d6c05282dd0911 0x74c22c885f0a8a 0x2f406485a702b2 0x352084c025000a))))) (q (q (q (q (w 0x24244a589530a0e 0x3c05e85a70122 0x9408480c907d6 0x3ccc2e140d5800a) (w 0x150c06a81471372 0xe9c007812113be 0xfac1f8809f0b4e 0x2f404880c907b2)) (q (w 0x163a007c025000a 0x29406185450a86 0x9340e9846b05ba 0x1662061c25308f2) (w 0x35636886d309f6 0x248401d85d518a9 0xb9c13f82eb01aa 0x56406b835f0476))) (q (q (w 0x1acc10683170186 0xfc404f85a7098e 0x24406483d907d6 0x14007824d017a) (w 0x30c00740d5804a 0x44a061c025000a 0x21a43de8ae30ce6 0x21c32286cd10e2)) (q (w 0x33c4ef89b9014a 0x5641af8d3505ce 0x1aac00580130186 0x160c23c80d50d92) (w 0x2f40078253049a 0x169c1f883d9013e 0x9404880c907d6 0xc24014400f800a)))) (q (q (q (w 0x39f427640138b02 0x135c2d184790106 0x15144ef85430b1e 0x940ac800303a6) (w 0x3fe2014c00f000a 0x131c4ba901d0d66 0x21c09f40bd9c92 0xc2405e86ab0016)) (q (w 0x27c2d383a70806 0x392404883d907e2 0x15b400983eb0542 0x140148543001e) (w 0x3c012854d004a 0x8ec3a080368017 0x3f42d9887103e2 0x254c18e86cd0992))) (q (q (w 0x3ccc355894506d2 0x17cc1508e4900c6 0x113422785c31eb6 0x2c0cc89b909b6) (w 0xf6404f810b0ca6 0xfac1f880290b4e 0x94002800f0026 0x125429240058122)) (q (w 0x3e39180048017 0x14a4012c71d0009 0x53c1cd400f801e 0x13dc2684029856e) (w 0xd1c292403780ee 0x11542b9811880c7 0x28a2043c1c507e2 0x143a05ec1c501c6)))))) (q (q (q (q (q (w 0x20ec3de8333019a 0x8341e48e51062a 0x25d405e80650d66 0x32e205ec00315a6) (w 0x2b4c08580bd023e 0x2441358005001e 0xc0e78e7c817b 0x1438e80bc8187)) (q (w 0x108c0918fe8817b 0x25d2064c4c70806 0x292449040cf9636 0x42658d892081ab) (w 0xd74079852313c9 0x385c349823b0b36 0x93412986750b06 0x2fc406784291636))) (q (q (w 0x290c42a810905ee 0x394441888351022 0x131c04086530be6 0x3c00280910e3a) (w 0x127c1f040bd817a 0x3c05e83eb0046 0x1c7458d80051972 0x189436840bd800a)) (q (w 0x21c089c921019f 0x292465c4087801e 0x47e52482d08233 0x2f400280870231) (w 0x46619a89c2810f 0x13bc1e081fb11f5 0x1408c89e50906 0x270c04885f30b6a)))) (q (q (q (w 0x16d45218035017a 0x47c52480910be6 0x412402b85bb01a6 0x204001817f013e) (w 0x20e43bf88310d66 0x21c0488e51106a 0x2f4089800f098e 0x21e00287170936)) (q (w 0x20d44ba88550be9 0x394417b8bf109f2 0x1406789c30ca6 0x9ac26380bd001e) (w 0x9404880870bf2 0x2f6542800e810f 0x128c04340cf810e 0x47e13789208227))) (q (q (w 0xfb2043c0870226 0x33c00280870226 0x44e38e8cb8810f 0x33c043826b0bae) (w 0x2cc4f24087800a 0x5847998144819f 0x626383f10002 0x403e81611179)) (q (w 0x131c55d82d1062a 0xc2459d84e88003 0xfc40118489085a 0x8fc46f413f801e) (w 0x8344e1807d02c2 0xdb47834145898e 0x51e468896701ae 0x2ecc33b82130135))))) (q (q (q (q (w 0x34c46b84830782 0x295c199836d01b6 0xf2410686b3062a 0x290c01a883b0f7a) (w 0x2042da8e511062 0xc6c48a409b8be6 0x19dc1098c2b0632 0x5400d84830666)) (q (w 0x51c04d88c912da 0x20441e4820d0d66 0x290c01a883b0f7a 0x17cc04085b51062) (w 0x394441c877f075e 0x35c02b809e8037 0x6c26f82d7006b 0x4fc0a286d30a56))) (q (q (w 0x110c00280910002 0x62638087001e 0x280c03e816117d1 0x1ef455d84c705a2) (w 0x131c1068e511076 0x114c0c487fe8037 0xf5c0dd849308aa 0x8dc4f3409b8846)) (q (w 0x23844e2811109f2 0x2634799871700ae 0x394441c877f0136 0x187200dc4c70036) (w 0x26346768e59058e 0x238406b80570656 0x20ec52187bd0e2e 0xf242f98e511062)))) (q (q (q (w 0x3c00280010036 0x131c1068081010e 0x48c0eb40018122 0x131c12681bb1c52) (w 0xfc41ec80348037 0x834359801b0046 0x1ef400780871186 0x2440008e511076)) (q (w 0x1400082c5098e 0x3b5471f88c88003 0x122482481230192 0x8c322824d0376) (w 0x21c04883f10dda 0x3c000826b098e 0x1ef410c88a08037 0x6c7288bf11076))) (q (q (w 0x426380870122 0xd638b88e08037 0x8ec72c871712ed 0xe0c799858d131a) (w 0x2fc441d879b006a 0x131c000801b1ca2 0x21c00780050122 0x145c1124001804a)) (q (w 0x3bac04e86d3000e 0x41f58aaf023e 0x12fc369401b801e 0x155c65440578da2) (w 0xbdc02b897506ee 0x98c00d826b0046 0x289432280870122 0x3c00083eb00d2)))))))) (q (q (q (q (q (w 0x3260e483088037 0x6e002871d0035 0x32622980c908b5 0x23742c3411187d2) (w 0x108c051413f863a 0x6e422a40a3931a 0xc3459d81458612 0x44608f83e90222)) (q (w 0x51e2dd88410ced 0x284c021872b07dd 0x1d8c3b282370d1a 0x3dc0fd8a15102e) (w 0x279c27c80fd0906 0x17cc2da88b9138a 0x10e55d87170d8a 0x71a0a7c7171369))) (q (q (w 0x1c5c4bb81598852 0x1b4c295814f0086 0x47c08880351972 0x280a01ac11f0146) (w 0xd4135871700ae 0x3c04380010036 0x1438e8091000a 0x8c21681e48003)) (q (w 0x140e283f108aa 0x1114052401b801e 0xc242e1849316ba 0x46401ac0650186) (w 0x1429586d31242 0xd2021c00f0002 0xa1c2f540358a96 0x11640c981350502)))) (q (q (q (w 0x170c2498b5d014a 0xd40618e5b0612 0x39c43d4065801e 0x17c286887a810f) (w 0x3c2168309039e 0xa5403981b28147 0xad415c80db052e 0x1ef43d681dd0666)) (q (w 0x1a4c428885d1022 0x19d422c817105d6 0x12245ae80a50b06 0x28c2e18b6d0926) (w 0x151c27c806513ca 0x26cc45a80351386 0x834359800511fe 0x2443298001001e))) (q (q (w 0xd0c26383170792 0x35400188ff12ea 0x3c00d80010086 0x115442f87fe8037) (w 0x5fc1ec87a30376 0x3c00d898d0846 0xd6087800e8037 0x6c46f80cf0009)) (q (w 0xd41e48091041a 0x932021c4c705a2 0x242c032c4290b82 0x230c36889190166) (w 0xd41e48043112e 0x400780050036 0x6e04884c7041a 0x280c021c7170009))))) (q (q (q (q (w 0x444b801b0147 0x6e00d8005058a 0x572061c0350145 0x30a067c5910e9e) (w 0x345467b40c39492 0x156c14a800d00f2 0x1334258858d100a 0x28d40f382b9056a)) (q (w 0x1ee43d38a3d0e76 0xe0c2d783bf0f66 0x834359808111c2 0xbdc32983b104d6) (w 0xd406187170c16 0x1400084c70036 0x26c4c6400d8122 0x157a006c00f001a))) (q (q (w 0x124c28c85830ac6 0x31c4e584030822 0xd2c65887cf1472 0xefc3d382b900ea) (w 0xbdc68c87b3062a 0x1634120860b1a52 0x310c3dc8a350e76 0x194c359820d0792)) (q (w 0x3c2118f00806b 0x1e3c27c81a080f3 0x301c33a824f0d26 0x100c39d84890b1a) (w 0xa5406380350f72 0x27c0c88317052e 0xad403a829300f2 0x21543d38cb10572)))) (q (w 0xf241068005077e 0x22d44d984c7001a 0x430582f70ca6 0xc3a061c01b0122) (w 0x94c2e18b5d051a 0x42c0618ec90852 0x6c13584c7000a 0x61c001001e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125352782127149),(1,106115154387097),(2,15301853280),(3,1327236),(4,93091900318792670742028313),(5,846786653429897549868922224649),(6,8412526014821768208412),(7,15302393982),(9,869298093517946976),(10,76467251603519573124653077),(11,11363505130768479723525),(12,16711680064),(13,8412526014821768208424),(15,1117018609723187241),(16,1116992773347024949),(17,1139542112666615853),(18,15301853305),(20,3501625355282530543905063475485596065275813909),(22,693275741697817796392014520342),(23,9187347812711114571804),(24,75259432755183651978944535),(26,1405084437701893551075787050254931210325434374),(27,8518879457902032893578851840794653),(28,16711983206),(29,1116985076765630517),(30,15973728382),(33,15301853309),(36,8117472722070445105248),(39,9740061028098951421956),(40,9740205143287027277828),(41,7084306385121254539317),(42,4362510361),(43,136904499855463),(44,139092314988589),(45,905311496300576901),(48,905307647674294368),(49,846786653429897548218849746983),(50,1049444828331360358),(51,9187509983536232071320),(52,106115490046078),(53,74960079298661847936204902),(54,65289373781070560779034777),(55,900812294652559497),(56,7121298993144553373724),(60,1139536062601052286),(61,93393356740223756228919304),(62,136351723749416),(63,9298028276051041681436),(64,974901),(65,60755237811674254866063456),(66,7121298989300088553568),(67,6715335505642343432325),(68,381132203472411016442488642173822348476436),(69,7121289991994626277420),(70,918811848412078109),(71,8449478081104519176294),(72,1867876),(73,12138421522945456922697),(74,1823983139865886726),(75,1117020814115668071),(77,106115422470172),(78,1116996073828581416),(79,837768493515882525),(80,6957153728786471670896554362044436),(81,1135043460841062520),(82,11678236816),(84,58337681405918566641565740),(85,94294990495681769595479826117851418414160926902263814),(86,9298131896228685258805),(87,54504027159388700489705331246229536785),(88,1062181872851422762905601449992),(89,240186663971797407479105822745),(91,7121267468498931286060),(93,7121262960503069745248),(94,1139536062198259838),(95,905329640255856742),(96,84629271813875194875027476),(97,626472621691744555773367091245),(99,77831265649690561462094696361389786950382043653079046),(100,869298093987708956),(101,129205367980134),(103,463044889358518253313327898669),(110,16980082815),(111,74957828498595596609069081),(112,7121208893665825996828),(113,10268876828),(114,9334921795541925044357),(117,10872856604),(118,12147925020),(120,9298028307393767505964),(122,626430909175828489734594076713),(123,292180448849430019954954149907),(124,25942836127355588952794822908137608699918113996806),(125,8701445904949256876898551477772297),(131,10604445847),(132,905315894346842152),(134,1058446528350388350),(135,16980123676),(137,16913465441),(142,869299193835233324),(143,99517077585960),(144,819754099503210553),(145,837768494790975533),(146,7121267470700773359656),(147,614078712418113885055255552025),(148,71637415074307212777652360),(149,5030324810091152716492237219012633),(150,65804737273362145519965314454644826118),(151,58337681401419914816520220),(152,1135044003617357896),(153,41874596825418817007988711929342697501),(155,6288024879718038994794664658657305),(158,1004387937511276573),(159,539058778876854806711090246922120548368388),(161,8707723493684836311084),(162,7121289976602671693852),(163,35667259750294325291343917),(164,12483518493),(165,58337681401426511886286877),(166,57429880105955486069669984),(168,623992509929993198316626378841),(169,797229503223095341),(170,107598382910851808959569965),(171,869295345544183852),(172,76169447903192338846957692),(174,1071978769655718014),(176,1116992775226851385),(177,58336869623069737761947693),(178,36573252940544623472123945),(183,1071982617543622758),(186,139103590424757),(187,125907571646617),(188,16711630906),(190,11437409198454539198495),(191,1139516821147558041),(192,126940679326662691903455254),(194,2150158270166174214993048353546246),(197,869299194237894807),(198,138555109056565),(199,14966546529),(200,93094150754016218652680221),(202,12138421519646854815766),(206,19608080549462806970989249523213377558),(207,138546787590249),(209,1004402782596218976),(214,67402079078055601664237624),(216,29319144589005041095122969),(217,163421989087109479419942584324),(219,693272718829866438707034357768),(221,130854837248126),(230,106113677393948),(233,106113677860960),(235,762627285965543622970643488804),(236,234974297260150668012528830949812091011995997386702854),(238,12617996333166656675859),(239,11437445226701668032534),(240,9150648035978360823976),(241,113643491678315166657085465),(244,11363739317399145783337),(246,470474041341872926701439352935),(249,15237474508084322050083),(250,9298276008119836844077),(251,125905155678252),(258,12953493532),(260,7121258457454271889452),(264,972885281919991836),(266,106115556016156),(268,11363433064927097757721),(269,6247596230592060568346666274627609),(271,14564270176),(273,125905424130092),(278,125907034873900),(279,125905155432492),(281,113643491687321268010688537),(283,99135717629535929439035400),(284,869298094726373530),(294,130854837215358),(295,10847144912193109418018),(297,122058744193150),(298,92919941062758),(299,52174774864004437486456014873999548422),(301,106115153362972),(302,2393614044449387315098881907802134),(303,100616522457190),(304,100617059360870),(306,783718705347731559),(307,819750800968704103),(310,93091752492637402220044329),(317,74961850240137769989996664),(328,1139516271457992748),(333,125906363687014),(336,2039904),(337,1058437182904361004),(338,130870499883650226267070484),(341,1053937981793255469),(342,1053944579064422445),(343,38883833847283970555225795140625956908),(344,70729171052466017311842349),(349,1031434826929086567),(351,106115154034799),(352,6247596231196966200019997235027988),(356,8117540257923316506720),(357,9297978767246164435001),(359,108202698242185890940477463),(360,136347495350312),(361,6653432566578965880628686281580614),(362,124825649438156246720266278),(365,37781219506949420203843606),(367,71335294218790557849731174),(368,76169706153089825214619689),(369,16040419431),(370,138548666638360),(385,2040009),(386,240182432731419742480669843481),(387,106114751733804),(388,106115691053182),(389,106114751537196),(392,125907571597356),(401,3911115109379162546180),(408,812120101642940573180854738952),(411,869278849178107932),(414,12617949228),(421,11068393250537116868637),(423,421967250557142487829745633899468225118212),(427,136351522463861),(433,19275996696640530594842796034907062313),(434,93091568020693064557502484),(442,76169042007237383523516519),(447,257522055577684927996519170056),(448,8191327256208454320224),(454,309520072655024976497180319764),(457,3501383071578177821898116451357111458084290566),(460,1116976276981882953),(466,124823546455278201533022227),(478,12885696576),(479,1042378157912797450335838183460),(482,869299194237894814),(483,7416352313939464470624),(490,106115557187628),(491,106115557187612),(494,299612924271866886763781062681),(497,51180308172441637212183320525325705236),(499,106115557138476),(500,106115557138460),(504,139101174472732),(509,14456693229382109350876470473903882244),(510,9298023808194400591901),(514,106115489988671),(518,9298005789396704600188),(523,14462819345579271913478),(528,105015911309438),(529,106115691405438),(530,4605245458076990846494016517830145034728554500),(532,106115691372670),(533,106115691307134),(534,106115691176062),(535,842273747377504358),(537,131403384602726),(542,1134975282529763368),(543,3911160153072286081028),(544,869297540876206108),(552,855786744947286045),(558,131407411134566),(562,113643491678315717419507753),(564,31243254980791500466034391425224895981476261675036),(565,869295345208918142),(567,869298640253304876),(569,2048741264040418498981349084528648),(571,136352327786616),(572,122606217838688),(574,93089354384378223936118804),(578,130856783429758),(580,15973466238),(582,128106528039079),(585,14899724414),(587,9298028307393431961644),(589,138548733771896),(590,16979329068),(594,7121267455304791801900),(598,15938450802129624555590),(602,102816619479166),(605,1139538814198882485),(606,1824016129241743426),(608,1917132),(610,3542139693309100163076),(611,12080578612),(613,14966571135),(618,139101173710892),(623,139100503080984),(626,16711884896),(629,65289410742128094764662880),(631,12101528036447238037572),(633,12101951378111416950857),(638,869295344067788896),(639,114912724066400),(640,114912723607648),(641,114912455172192),(642,114912656949345),(643,12751716447),(644,427415755685924351888863206407067406483460),(654,1031430430090764457),(655,1058455874735947878),(660,12885884992),(671,5111741693516979708611948150833197),(673,16980353120),(674,14563876960),(675,136354744303721),(679,7121204404910747009120),(680,119310501748832),(681,8117540282662395191392),(683,15972941887),(686,14831845404),(692,130854836748385),(695,14832738400),(696,869295344738877536),(701,106115422937269),(702,311992929976338370547667189790),(710,10920927385987764789286),(711,990910679237263456),(712,14966571105),(719,128656887849056),(721,999920078052130912),(724,125907840032812),(726,11437373172956055117849),(728,109959283679257),(729,299616552193145461510748028953),(731,93091900318792670742159401),(733,1891570674280390701),(737,104465349722214),(738,13134568226422339960868),(739,855770800283697254),(740,113643491678315167596748856),(749,122058744225918),(752,84628386370166254490329113),(753,83571205996568),(755,130857454583910),(756,130857454321766),(759,128108474212454),(770,127558718095404),(776,12148056108),(779,125907571097644),(781,136904835899494),(783,128108473950310),(789,129207985283116),(794,13245226167368030019657),(813,16980123692),(814,1116992224263053432),(816,130307900350508),(819,130307497500716),(821,1135037413930401837),(824,846779546565206060),(825,11363739317399145652249),(827,13208400240362920927302),(830,12618036868861905264713),(831,125907571605606),(833,1062975417483550822),(834,7261394825205866787596874396655639),(842,130855306838118),(846,1117018613817319544),(858,30829600855720030204313616),(862,1139547060871864440),(874,7121285486198257819692),(875,136904768561248),(876,136904768561305),(879,15237474524030059487254),(882,106114751643692),(888,990910678767673506),(912,89464975092333711976595481),(914,15369281580),(916,14499438098204019703812),(917,14647012050793696116740),(920,1783450743219552262),(921,15089733908562725355524),(923,15906676780),(925,3481897),(926,3514653),(927,1751925545827958790),(928,3547417),(932,3252489),(934,762606125262424594248332714009),(940,869294245227429932),(944,128452426897000134244384806),(945,3481929),(946,3481959),(948,1135012663307706413),(953,3514649),(957,66498889973052343808327776),(958,12885942397),(959,3514697),(962,3514711),(966,2352977417766858429740411802296340),(971,2531625),(973,3547433),(974,3219755),(978,3416365),(980,3481901),(982,3547437),(983,3449161),(984,2662665),(986,2531609),(990,3547445),(991,19607897928538539447156311339269521416),(996,3547447),(997,3383611),(1001,3547451),(1004,16711581748),(1009,1058473471150161964),(1011,13355991172),(1012,3252549),(1015,2353026927207922285613233324851212),(1020,16980082784),(1021,109962035494984),(1025,1783483732595408962),(1026,89464347826476211411034117),(1030,16711589932),(1031,139101174407264),(1032,3383639),(1036,139101174456416),(1039,2693463350283608498201),(1040,138555109671036),(1042,10872717398),(1051,25577360359223290226873537351674039774811464466436),(1054,1135037413930541101),(1059,139103993077804),(1060,138549337817212),(1062,7969714099905477402633),(1065,3023149),(1067,1480764470798203218742284533309460),(1071,97318054649901),(1073,129757741097004),(1088,810731505810702365),(1089,3383679),(1096,129757741654118),(1097,869295343665283174),(1099,16711491686),(1101,136900472274968),(1104,139098421903384),(1105,16711753830),(1106,900812292571865128),(1108,109961364316249),(1110,76169706153098623186862183),(1117,1031433177661751398),(1134,14610105065593773359110),(1146,215421515808933400127878594564),(1163,128656552034344),(1180,16980418656),(1196,139103590490214),(1205,1139539363417735222),(1222,12483231802),(1230,29319144665570633075466265),(1232,2454429082889684609765146897039396),(1239,15369412756),(1243,15369412761),(1244,106114550341728),(1253,2150123604822501335320604474130436),(1263,16980476000),(1265,2039933),(1286,100616253931622),(1291,12148088997),(1293,3416373),(1294,3088693),(1297,3449141),(1301,1967611627137079826317532117278728),(1305,93091568025198314727579668),(1306,3481957),(1308,304565894498710806495960145956),(1310,3383607),(1311,1139516819871432732),(1313,3383655),(1316,2039961),(1317,11363757331797856657428),(1319,762606126775075623240781414441),(1327,84630747841657307924733974),(1330,37782769249625495042367529),(1332,287220829678273771193210421268),(1334,15369412773),(1337,1139547061073256568),(1348,16712007833),(1349,8560181062994285076582),(1356,217903743338447538825491324948),(1362,125907571744870),(1365,125907571646627),(1367,139102986444981),(1368,66498890013606731157020820),(1372,1031434278112927846),(1373,16711753897),(1376,125907571646628),(1386,309516445692932055387276156969),(1393,3416421),(1401,36573843362459620370456612),(1406,131407545745511),(1412,12148088980),(1413,3088681),(1416,1062975417483559014),(1419,89464347826480609726111782),(1422,1116981778298609784),(1429,106115422937238),(1437,106114751733918),(1438,1031445275444060308),(1444,12148031637),(1446,69956870547573856363903789071744663572),(1466,138555109138552),(1467,127558718136453),(1472,17115595495868384975299036363312365576),(1481,93091568020694714965925929),(1493,136352327729249),(1500,2048741263435771121737145893683208),(1517,1785000614852978234564148115701768),(1524,93091900048576693099929636),(1539,89464237146016167670128648),(1548,31133308239327159978106948),(1550,12138489076939867480134),(1557,103367511445551387431854150),(1564,7261394823392441142168785481310263),(1569,93091568025197764837482537),(1571,819747499278802997),(1574,15705350341),(1578,19275915448145364442792380209073258516),(1582,11437445230550093045801),(1585,2231322579062277784232364159156265),(1595,9298190436981158461564),(1596,1135033012326801532),(1599,930967483902603376592316465193),(1603,7121204412059384684677),(1616,11474406286987721490454),(1624,742796666782169733297973993489),(1626,7261835531557584025568037801631780),(1627,89463204128345290686365721),(1629,11363649245956488470569),(1636,255041944922841808748360679444),(1637,84930839253571485024460808),(1643,1139541013222031412),(1646,13134568225872584024105),(1651,1117023015084687404),(1665,15237560108917600051250),(1668,107598678076773038303813667),(1672,138554170245244),(1676,732891937394538163725098360867),(1677,15237542078024470020118),(1678,125906229436460),(1684,107598678072269438676475945),(1687,100617462030484),(1690,1116991674909138969),(1698,36573474423075646063558681),(1722,1139536612759609513),(1723,89463204128343641418924057),(1724,17281749012667219031494766579553607688),(1728,15237542081323072151622),(1729,125906699329699),(1730,13023932792477925957702),(1733,1139516821147672728),(1741,99135717634043377827258376),(1744,16711983273),(1745,128452168759698135313883144),(1751,255041944922841821393214185492),(1752,138555109081153),(1757,2109625641027444606211373473775638),(1759,257522661221276436268543426585),(1761,2039897),(1768,1067482317055287450),(1770,12483272762),(1775,8449446548206787207213),(1777,107598382910851808959569961),(1781,1032479775680781190503667769380),(1785,70125076996477583451422852),(1789,22972247214591635689095172),(1790,89767206749940588617596984),(1817,125907571744937),(1823,819754099502686233),(1825,765104375006768962043948638231),(1833,7379508369780556374041),(1837,1638599),(1839,139103993372860),(1840,3800421132487614603289),(1841,15237474524030059462678),(1846,1117018613012013176),(1861,1139547060871594104),(1864,136355146989688),(1870,1031427680908894356),(1877,16980222140),(1882,138551351017593),(1883,136352327770232),(1885,16644571261),(1892,1116992766971650089),(1899,11400551756698472751126),(1901,138550545686645),(1908,139104060186811),(1915,104465886855320),(1922,1139516821349032090),(1923,762606125114846136958980431892),(1924,93696215524046854884311065),(1929,1139547057784029212),(1937,756693258285949060),(1940,107598678076771388835045412),(1942,129660541032841276372975624),(1944,120960775135253),(1968,1139539913710534820),(1983,125906229338245),(1987,16980459708),(1992,8449581673792694198408),(2004,9150616488240846372984),(2011,1630311),(2022,99517145063468),(2043,1134975279509479447),(2046,109962437927015),(2062,1116958681976741911),(2065,93089501971846010809516037),(2073,16040960204),(2099,124825391300854247319855129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2462495 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c191856301f1 0x554694829300f2 0xad41a588051a12 0x1de43d3873b146a) (w 0x35c10d83bf0f72 0x237c01d81a70362 0x194c17b860b0186 0x24410686b3000a)) (q (w 0x341e4801b04d6 0x28c45a89b3098e 0x1ca2061ca490147 0x93c0bd878b074a) (w 0xd406389cb0d6a 0x340c39d858d0066 0xa6414a87b30f72 0x27c0c88317052e))) (q (q (w 0xad403a829300f2 0x1e9c1a58cb10572 0xbdc30583bf1472 0x20400080050ca6) (w 0x6c048820d0d66 0xce263800d0792 0xcc1c1836b1141 0xce00d84c70186)) (q (w 0x1c5c47081b10261 0x3405180331492 0x400284c70036 0x8c2b4400d804a) (w 0x3c002801b87d6 0x225c5014023801a 0x4002811f0e2e 0xce0128023001a)))) (q (q (q (w 0xd600680bd0935 0x1e600782050019 0x14451801b1405 0x36007800d0002) (w 0x279c6bc806512ed 0x1b446e1804d034e 0x8c50189c511c2 0x1401a8079001a)) (q (w 0x182c1018001001e 0x1c5c01982f70122 0x6002871d000a 0x85449183070191) (w 0x432d800e801b 0x2a641d384048037 0x390c19740238f1a 0x1762019c6b31992))) (q (q (w 0xd624185b5057e 0x21143bf80fb1b35 0x11bc18b8033006a 0x25dc2148453074e) (w 0x271429584f90046 0x2aec36985f313ce 0x69c06b8307112e 0x1acc040800d1246)) (q (w 0x365018a4911c2 0x1cec3b28cb51e51 0x16d43e087c515c6 0x8c01881de8047) (w 0x8e1c182070d66 0x14ec0488ff708e5 0xc647089c5009a 0x32dc1e882ff11b9))))) (q (q (q (q (w 0x286c39d85ad149e 0x1dac3b68771147a 0x8f439587d5106e 0x3644f380fd06fe) (w 0x14ec026803101a2 0xc5401188a3138a 0x26d445c844300fe 0xe0c30582070d66)) (q (w 0x2440028001001a 0x3c5018a4911c2 0x15a011c01b12ba 0x108c229403184d6) (w 0xe9c1d982eb131a 0x14ec02683051772 0x35c01888a3138a 0x341038023034e))) (q (q (w 0x145018a4911c2 0x6c4ae8001001e 0x17a2006c0250122 0xf9c7c3401b88ba) (w 0x8e000800f108e 0x2e4104863f055d 0x108c1848143016a 0xc1c1f3811d08b6)) (q (w 0x10343ac40259f9a 0x8c00783e71246 0x2382018c001001a 0x34011800f01e2) (w 0x3fdc08b40338002 0x21c43a0838f0a7a 0x125a01ac6bb0466 0x33424b405781da)))) (q (q (q (w 0x280c02b81a7006a 0x55c4bb4035901a 0x8c0188033006a 0x3c0028091001a) (w 0x1b92000c0430002 0x854064830b028a 0x142420a8730800b 0xa43958cb1052a)) (q (w 0x20ec3e581f30f5a 0x2441068cdd1062 0xc5c00086dd0792 0x20ea006c0d301b6) (w 0x1acc66e800d054a 0x1fe2006c091041a 0x764048400f87e2 0x1c3400040238002))) (q (q (w 0x3c3698a028053 0x1c3c2948029043e 0xc600087070002 0x74c1e382c90105) (w 0x2792019c21f0bc6 0x263420980330256 0xf2401488190a86 0x14a404884c70d66)) (q (w 0x280c01880010e1e 0xce03e82d11242 0xcc01ac3eb0139 0x280c000870f0a52) (w 0x1acc5118b4c8067 0x66c0be81808087 0x105c02880ff0282 0x1d243958095097a)))))) (q (q (q (q (q (w 0xa743cf87a10f3a 0x28d46038d290046 0x90411e8a3d0e76 0x28e41b187b30f72) (w 0xdac621831518aa 0x1f3c359860b0002 0x1d415a8cb10696 0xbdc02187a70572)) (q (w 0x24432982030792 0xd2c68c8dfa8047 0x36c06987a70e76 0x8c1df83630f72) (w 0x194c1b58c43062a 0x1acc30582f70406 0x1a4a011c3c90122 0x28d46f186f7098a))) (q (q (w 0x1ee403a80730a12 0xd943f787cf10aa 0x80c32980010086 0x244359860b05ee) (w 0x224a021c3170792 0x33406b85e300c2 0x20644c6800d0086 0x131c01189750052)) (q (w 0x1c3c29480910ca6 0x26cc01884910002 0x360198a03116a 0x280c00683eb01b9) (w 0x1c1c000870f0a52 0xe5a006c3030002 0xfc478940239396 0x1be434782b88063)))) (q (q (q (w 0x1f2c44187a904ae 0x1b7436087b30f72 0x33455840338826 0x26342c180330666) (w 0x15140bf858f0b46 0x14a418a805903a6 0x6da021c5430e1e 0x279429a80fd0016)) (q (w 0x1ee43b98a350b8a 0x35c19680a10f76 0xc402188df02c2 0x1acc1068059062a) (w 0x1b0401a84c70052 0x194c49082d100fa 0x438785290122 0x270c2a388b51366))) (q (q (w 0x32ea005ca03001a 0x80c32980010066 0x1b426540338122 0x160c4c6803312ea) (w 0x15143fc85a307b2 0x49c02c85e303a6 0x22d44d9800d098e 0xc42a1800b04d6)) (q (w 0x1c3c2948a030052 0xa42a18aaf0002 0x438785291406 0xa415080010e0e) (w 0x3642f84588017 0x2e00087090015 0xa61d3874d0429 0x2019c7070001))))) (q (q (q (q (w 0x135450140358e12 0xd438785288087 0x15e08083fa80a3 0x2c01a82a10085) (w 0x1c3400080510066 0x2e2df80018002 0x2019c423025d 0x11ec29f4035845a)) (q (w 0x108c0a540518ba2 0xcfc0358df280c3 0x187c5bb82270cfe 0x42c38884c71242) (w 0x3ea400040658002 0x7bc21982ac80d7 0x8ec28f807582de 0x33432e87bf043a))) (q (q (w 0x1b1c19e806b00f3 0x1344f2831d0a6a 0x2a9403089c3131a 0x25d41bb8717203a) (w 0x1a7419f406b8002 0x1b1c03c807f8002 0x270c02689e50a6a 0x263418e901d154a)) (q (w 0x1c1c03583e707a6 0x131c4ba8377040a 0x19600080650e22 0x468e861f0c09) (w 0x1960328eba80d7 0x1e6000822d12b9 0x3b474e8c770681 0xcfa041c00107d2)))) (q (q (q (w 0x89c2e880918a26 0x204ac0010c3e 0x160c6a2405180a2 0x8ec01e840313ce) (w 0x27628f845d0196 0x3f43df823b00e9 0x3bc424809d13ce 0xdec35d833f019a)) (q (w 0x2a944e2804d0b62 0x263c18e80951246 0x31e4000897700c2 0x1e404187090e3a) (w 0x280c75a800112ba 0x1c94000406180ca 0xb7c246851e80cb 0x42e985cf189a))) (q (q (w 0x396c12a88ba80eb 0x5dc30f8b77000e 0x1c4426340798002 0x2564db80008107) (w 0x1844db871111bd 0x204ec0010106 0x26dc4ae409f954a 0x18404e88e10002)) (q (w 0x405f8ab880c3 0x1b603686e4813b 0x2050c08312b9 0x11d400040a38c4e) (w 0x2e62e98000816b 0x205ec5cf0001 0x11fc00040bf8b9a 0x31e23d80008187))))))) (q (q (q (q (q (q (w 0x2064c6650001 0x8c400040d58cce 0x39e114800081bb 0x2078c2170001) (w 0x197c00040f98ba2 0x3fe330800081f7 0x2080cb770001 0x35d4000411199ae)) (q (w 0x4766d080008233 0x2095cddf0001 0x360c000412f94e6 0x5062d480008263) (w 0x20a1c9590001 0x3d840004145989a 0x53e7c880008297 0x20aac69d0001))) (q (q (w 0x38cc000406780ce 0x56e3f1800082af 0x20b3ca6d0001 0x186c00040398072) (w 0x5ae59e800082d3 0x20b6c67f0001 0x1a0c000416f8bde 0x5ee588800082e3)) (q (w 0x20bec61f0001 0x3dfc000408f811e 0x60615d800082ff 0x20c1cac10001) (w 0x397c000418783c2 0x64e005843e8323 0x20cbc8910001 0x39b400041a19556)))) (q (q (q (w 0x6ae25d8000834b 0x20d7c1f70001 0x218c00041b58e6e 0x6fe00582d28373) (w 0x20e0cce70001 0x8bc00041c38446 0x71e1888000838b 0x20e4c9af0001)) (q (w 0x5dc000417582ea 0x72e14d800082ef 0x20e8c51d0001 0x7c00041d58c2e) (w 0x76613d8000803f 0x20edc62b0001 0x2c21e40019272 0x78632e807e8017))) (q (q (w 0x28404a8705141a 0x37400341e580c2 0x97c38881e083cf 0x2840f2842906be) (w 0x54c23541e180c2 0x23c1b0871d1372 0x1c24214835f04c2 0x5fc424408f806a)) (q (w 0x10a41af825f011e 0x2840f08a030e12 0xa8c260408f80c2 0x130406a80b882a7) (w 0x3fc0c341e1828a 0x1ae308806b03c2 0x7860b380ed067d 0xac155845100dd))))) (q (q (q (q (w 0x130415884e1085e 0x374409e815c8057 0x1c061802b08ba 0xd041fe8421030e) (w 0x79c0f0809f1a5e 0x1df45a4806b0e26 0x208404a8a0d1d6e 0xe403080a1011e)) (q (w 0x56c0a280f88057 0x1ae30a88a480c3 0x1c1c037c7091405 0x27e0ff8d76811f) (w 0x1a050c1af000d 0x5f403040c381e2 0x19aa09ec1c300c3 0x5ec07c863d018e))) (q (q (w 0xe6446840c782fa 0x3fc26040f98b62 0x1f9c545415d8172 0x7160e281af0386) (w 0x78646f80551345 0x7960b6817d00a1 0x24843dd804d1e59 0x14030800901ae)) (q (w 0x279429a901d0042 0x237c0b689c303c2 0x7fc026807a80c3 0x14449085f10b6e) (w 0x237c4e1806103ca 0x84047818d0e22 0x25d2028c16d0056 0x14602880618e22)))) (q (q (q (w 0x6da03dc16f0389 0x35c00489e50f6a 0x7844908005009a 0x63438888df1386) (w 0x70c03d80610042 0x186028802b011e 0x7342c7850302c5 0x1a0dbc21f0aba)) (q (w 0x3c607880e781ce 0x5bc10f81290cd5 0xfc4e180b5032e 0x7c17b8279196e) (w 0x4dc06580f11242 0x1ee451e873b13ca 0x78446f8be90f66 0x7c4010871112ea))) (q (q (w 0x1c5c030802b011e 0x1302010c6e300a2 0x4bc0cb403f81f6 0x694097817a80a3) (w 0x3c609789de80c3 0x4a604787090e1a 0xf244f3853702c9 0x1ec005826b036e)) (q (w 0x25dc18a849102da 0x844708055134a 0x1ee045898e8017 0x1ef401480050ce6) (w 0x1aec0cf86cd10e2 0x1544d2800b0b62 0x23844bb837b0d5a 0xcc4c7408b8042)))))) (q (q (q (q (q (w 0x7c41ee83b10792 0x1e6c04f892303ca 0x22c0cf86cd10e2 0x1c7400589c50b62) (w 0x1ab402a8315134a 0x25dc01586bb06f6 0x2e094802111c2 0xfa019c11113bd)) (q (w 0x1c74000403f8192 0x3a2a005c00b0117 0x44650183eb0322 0x4444d1872301e1) (w 0x840058a03098e 0xc403081268253 0xc9c0f0865b00a2 0x2c50188df0252))) (q (q (w 0x6bc424400b8042 0x35407f8d108043 0x97c0d7815280c3 0x72c02940d58282) (w 0x4a60dc800681ff 0x61a09bc1f10171 0x1c2c00041418396 0x19cc4864153811e)) (q (w 0x7fc42b41658432 0x34d432d801500b2 0x1440ba89c3098e 0x54c168870f08ee) (w 0xd0c04784df0396 0x35400341538016 0x5ee0da80d58372 0x7342c741878016)))) (q (q (q (w 0x5ac26b80271102 0x5b410f84c1107a 0x31fc585809e834b 0xe1c0408197138a) (w 0x27a0dac09d1246 0x69403589c51bfa 0x248c4f38537036a 0x27438e80cb0e22)) (q (w 0xc9c0a9800b0852 0xac1c3818d0102 0x1da407f406b830e 0x2c02a818700d6) (w 0x352035c2e50056 0x38204ec00b0382 0x286c15a8b930526 0xbdc06ac7930f4a))) (q (q (w 0x270c093809f0caa 0xe0c1358327032e 0xd0c16881ff0796 0x49c06a809e81c3) (w 0x19140d282f71386 0x7fc38b80cb01c2 0xe0c214809d0796 0xb4446f81e104d6)) (q (w 0xc9c0c6806b1406 0x54c00583430056 0x131c097814080d7 0x2c03580010e3a) (w 0xe9c02c8290813b 0x1302070c1cb00a6 0x10a406589df0192 0xc2064c05501c2))))) (q (q (q (q (w 0x32438e8051024e 0xc9c02a80e10cb6 0x1ac26f81cb013a 0x1a005c00b02a6) (w 0xe4005405182e2 0x5bc0e2816c8017 0x108c1ea80a88073 0x6e4010807480ab)) (q (w 0x1c4409e803900c2 0x28403a4021811e 0x4f401c81c10372 0x396a010c08f0042) (w 0xe62f3800b02ee 0x40401c80c3018d 0x15bc2a9403982fa 0x170c23c84c1014a))) (q (q (w 0x74c21180cb0926 0x14a035c00b0a8a 0x1ac05680758e3e 0x36c401c800b0a8a) (w 0xe403580ad00a6 0x44c2a28021011e 0x2a01cc02b0016 0x11e42e3406b80f2)) (q (w 0x151402485a30612 0x3752024c00b03a6 0x1242b086e70db6 0x7c40eb8a2310fa) (w 0x1260cb816d0c8a 0x6e28f816f0035 0x54439d8b170476 0xec45c98af30f72)))) (q (q (q (w 0x248c0cf898f03fe 0x1514623871112ee 0x1e6035800b03a6 0x140405284330d29) (w 0x168c2c78e9108f2 0x1b9c11d85610036 0x288c39d887d162e 0x16dc36d80490f72)) (q (w 0x7d432a801f1d92 0x280c4ba8921131a 0x840e9806b00f2 0xac0c6800b0a8a) (w 0x6e04781130072 0x6e00d88211d76 0x6c04784a50015 0x414067818a8043))) (q (q (w 0x10a400584b51656 0xc5c1d889a08073 0x263c4f3838503fe 0x1c5c5018923033e) (w 0x72c01580210072 0x1b2010c08f0036 0xe600581cb03aa 0x84401c80950265)) (q (w 0x74c0658459028a 0x2c21480210a8a 0x8600d81cb011e 0x1d201cc17b0035) (w 0x14c6d881cb0ed2 0x8401c802b0ed2 0x196c00dc01b0396 0x127438e8baa8043)))))))) (q (q (q (q (q (q (q (w 0x142010c01b0042 0x6c01f817d0202 0xe60a1801a8057 0x58a01fc0fb05bd) (w 0x94c2c881890132 0x6a010c1cb0042 0x1af437540498116 0x4bc0158e5b007e)) (q (w 0x12400d80390e1a 0x2eaa015c01b0002 0x124015870d0042 0x2a2200dc01b0002) (w 0x2e005801b02d2 0x15200dc0dd01c9 0x4140a640219372 0xcea015c6e50292))) (q (q (w 0x60a01cc3e902aa 0xe8201fc1a101ce 0x279a024c18f05c6 0xc5430182450b66) (w 0xf5c0f6823880a3 0x14e4c7841d0016 0x146a035c06502b9 0x87c2ae81c701d6)) (q (w 0x2dc038406d816a 0x44c03640718852 0x146028800a80eb 0x21c43de81e900a5) (w 0x180c4f3853708ca 0xfc491805112ee 0x257403a800b11c2 0x2482028cedb0e22)))) (q (q (q (w 0x434260403f807e 0x163c23c84ff0a06 0x25d410f855d0b46 0xbdc38385ff15aa) (w 0x280c263806d007e 0x2c08981cd00a2 0x1574076816a807f 0xfe089803f043e)) (q (w 0x1544071855d02d5 0x1a01fc113007e 0x1460a781a100ba 0x3edc029c54900ce) (w 0x2924005803f00bb 0x141c2ce403f807e 0x44c02e800a80cf 0xb0202ec1131492))) (q (q (w 0x142036c8df00fa 0x1c444904051843e 0x14602e805080eb 0x1d60058fb700ea) (w 0xc2427f90330911 0x9c27584af0172 0xfc0b58881003a 0x7602e821f016a)) (q (w 0x6ec23c82e30789 0xe346ea84230bb6 0x2c05a806b0caa 0xec38888df01ae) (w 0x742b0856f0106 0xd5c03a826b0e0e 0x2c7db805d007e 0x12242158266804f))))) (q (q (q (q (w 0x18fc31e81ef049a 0x3c8c2c7403b8016 0x2e401d859f095e 0x5ac378816701de) (w 0xee0ab821f016a 0xee01d85110391 0x1747db80270e0e 0xf5433840278016)) (q (w 0x1b5401540218042 0xae214813308d6 0x16c003406b83a6 0x77c58b80f3038e) (w 0x9142ff87c10f26 0x1e00581811242 0x16dc19681c1026d 0x3b2418a80071436))) (q (q (w 0x604490806b12ea 0xf3402e81d3016a 0xd5c3838711098e 0x1e005803f004e) (w 0xae0e980030055 0x1e0138095000d 0x76c424402780de 0x21c43de8219038e)) (q (w 0x1443668d111246 0x279c00e85370ade 0x1adc02e803f1f6e 0x23844ae83871db6) (w 0x1c50185fb004e 0x3edc01d401d8016 0x2c02e8027003a 0x71c0308128803b)))) (q (q (q (w 0x2c5c3cb826c8077 0x180c122803b0792 0x2c18a81811246 0x257401582cb12ee) (w 0x1c501805d007e 0x7404a8027003a 0x1c05186d6800f 0x60c490400780ba)) (q (w 0xf2405981f103fe 0x9e12188f4803b 0x263408b8b1703e6 0x10402387730e76) (w 0x1ecc3dd87b91e0a 0x7fc10c818f17b6 0x10a4129801f0706 0x14c400e897505a2))) (q (q (w 0x69c1e480d713ca 0x1c744d988df098e 0x1c386810f0cb6 0x5d4003401d8016) (w 0x4003401d803a 0x3200ec01d0077 0x10a41298591037a 0x19201fc65b001b)) (q (w 0x4bc33c80b901ea 0x2d40c08921003e 0x25d4005801d000e 0x3172028c71d098e) (w 0x1e4433a8a3d0aae 0x9147648b1701ea 0x740c08109003e 0x2c003865b12ea)))))) (q (q (q (q (q (w 0x7e38e84c700a2 0x7c001870d007d 0x7404a801d000e 0x1b6402940078076) (w 0x2c0038fb70146 0x760d780bc800f 0x263a00fc20b06c9 0x3ba201dc92303d2)) (q (w 0x36bc005403f825e 0xb440b089e500a3 0x540d3881f00fa 0x237c089865b021e) (w 0x1c744e184c70886 0x19ec6314015800e 0x2792029c00b081e 0x40c0ce405b8e3a))) (q (q (w 0x1fa404981be80bb 0x158c2b385971006 0x2c241852d1366 0x9243b087c480c3) (w 0xd3c17782950cf6 0x1d2446e805d0e62 0x19a032c00b009e 0x13bc00880650352)) (q (w 0x26cc45a877f1b36 0xb44018810b09f2 0x1c4e184830a5a 0x2c01f898d0cb6) (w 0x237402e834e80cf 0x195c349406b8016 0x161424281850cea 0x1ac0d4859d0b06)))) (q (q (q (w 0x7e43958729025a 0xf8c19680db01a6 0x51c18b89b3116a 0x368a035c00b0102) (w 0x6a440b801700ca 0x160c2ce867d1832 0x1a642ec8675090a 0x1f4442d87bb00d6)) (q (w 0x18403387c7108a 0x42c27c89b3116a 0x14b41688031062e 0x17f40408483028e) (w 0x263432d80071386 0x6fa030c00b007e 0x165c40187e9183a 0x120c29685630ace))) (q (q (w 0x214434940678016 0xa5433d824905aa 0x237402e873f05de 0x64c3a287490cae) (w 0x13bc6158011009e 0x13e43bf87851b36 0x17f424181470a5a 0x36c00f406b8016)) (q (w 0x20440318424803f 0x1ec402740638016 0x18c3f98d9b037e 0x120c29684f90bfa) (w 0x30e41c940638016 0x18c00f86970d32 0x17f42418147062e 0x1ac3dd87d1108a))))) (q (q (q (q (w 0x1a4a031c00b0102 0x1be00582ef0cf6 0x120c2fe86850dbd 0x77439540758016) (w 0x121415c858303f2 0x204403a86750d1e 0x1d140278d9b0fe6 0x2c040873f0e62)) (q (w 0x176208805c809f 0x1eec1a780db2045 0xc24053806b0f8e 0x120c02e83170806) (w 0x1d600580810a5a 0xae40f8814b1d21 0xbec03984c30cae 0x118c00b80650326))) (q (q (w 0x1ebc6158d9b09de 0x20a440887bd0f5a 0x1d40308827105e 0x42c27c89b3116a) (w 0x14b41688031062e 0x17f40408483028e 0x263432d80071386 0xda00bc00b007e)) (q (w 0x2c32b84ef0f5e 0x314043808c806f 0xc2459d805f039e 0xdc233804f085a) (w 0x1dc32b850500de 0x211442d87ab0986 0x42c003806b00c6 0x51c033852d00ba)))) (q (q (q (w 0x2042fe84f90906 0x214c34940378016 0xca40c986570572 0x2c40af84ef0022) (w 0x13e42fe873d0efe 0x2c0d4807305f6 0x195c00f80228023 0x1a6435085bd068a)) (q (w 0x1eec2ec85df0d26 0x4442287d110b6 0x160c2c284850cea 0x120c0a3831709f2) (w 0x2c17d85fd0102 0x446c2859c8023 0xdc05381a90612 0x26cc45a801700ce))) (q (q (w 0x1f4490803109f2 0x120c0a3852d05a2 0x1c4e185fd0102 0x2c01f898d0cb6) (w 0x196c091801500b6 0x44c38684c7007e 0x7cc02b40118e3a 0x36ec022804b0f22)) (q (w 0x9145c08053162e 0x7fc18b85fd06d6 0x25d200bc00b0906 0x27942968017001a) (w 0xfc4c6801104d6 0x13e400a81130cb6 0x22d44d984c71386 0x36003870d0e3a))))))) (q (q (q (q (q (q (w 0x464ae809f1389 0x110200ac19900a9 0x118c05f4023801a 0x22a483389e68063) (w 0x27140f1886712ee 0x3c76d8161000e 0x2c00687110bc6 0x19cc014807a806f)) (q (w 0x25dc0f188710f7a 0x196c76d895d138a 0x1c442f180070e12 0x2c01b8161001a) (w 0xce019895c8053 0x25da01fc00d0e22 0x19cc78389611032 0x35c36688710f7a))) (q (q (w 0x17ec014803f0d5a 0x22a435b8161006e 0x3438885e3000e 0x3401940298016) (w 0x30400a898e806f 0x271449180d70ce6 0x56003865b00e2 0x592008c0111245)) (q (w 0x54008800f1032 0x1ef43a0879b0ae2 0xe1c2fd86cd10e2 0x178c01480370d5a) (w 0x3400388a90e22 0x4600587090d6e 0xd4420181ad0909 0x398c51e8a43059e)))) (q (q (q (w 0x1724241853310ce 0x5600586010d6e 0x1164014c0bb0611 0x1b7c4f3403f860e) (w 0x212022c00b138a 0x3438480110052 0x19d412280148053 0x27141ba892313ce)) (q (w 0x1ab400380010016 0x1c440008976802b 0x4840198015001a 0x3438487110052) (w 0x38c2ae877a802b 0x1b8c01580298a8a 0xea019c1d3000e 0x96c04d85c9143a))) (q (q (w 0xc4e2802b13ce 0x2c3568033000e 0xdc0008923070a 0x4400a80030066) (w 0x280a008c00d0e12 0x45ba401581e2 0x346a019c011001a 0x1dcc04440378102)) (q (w 0x1f24057813e8077 0x21dc37384691036 0xdc395876b0fe6 0xed404080d901a2) (w 0x91c29a84830db6 0xea01bc00b1b7e 0x29a466487bb02e6 0x19540a3803700da))))) (q (q (q (q (w 0x14d46df8249000a 0x40744f28e610906 0x2044d988b50886 0x1c4e185fd11be) (w 0xed40c6897502c2 0x131c0198023131a 0x44006800f1406 0x3b5c00440058016)) (q (w 0x407432d8043031a 0x1c4e189e50a6a 0x15f429340238016 0x20442dd85650ad6) (w 0x1ecc51180ab071a 0xd5c00482db0caa 0x2c1e480d70102 0x8c664819b002a))) (q (q (w 0x279424185351b7e 0x22d40068443203a 0x270c2fe80331366 0x35c4ba8161000e) (w 0x4426388df000a 0x195406a40058016 0x27c17b81ff0796 0x3c0388a03031a)) (q (w 0x1f41c180071386 0x279401883308013 0x1dfc005804d0bfa 0x844c68a4b0f76) (w 0x207c32d81c11406 0xe0c04b800901ae 0x237c002807d04d6 0x1c00889c3098e)))) (q (q (q (w 0x16005800d0066 0x260e980070051 0x2482010ca650015 0x9d2011c1d3007e) (w 0x28f439d81df109a 0x7c419687b30f72 0x2c7405f814502b6 0x3b241228097003a)) (q (w 0x15140e0802304d6 0x17f44ba831503a6 0xf340c680071386 0x2c004865b1406) (w 0x4d40d18380803b 0x84490854f0176 0x74c2a280011406 0x1c4e185fd12ea))) (q (q (w 0x131c006800b003a 0x4600280330022 0x44000802b0011 0x160068033000a) (w 0x176a004c70d0542 0x2421181bb0092 0x1c5c456400d8016 0xcdc32d811d000e)) (q (w 0x2c004800504b6 0x14004802e8023 0x28fc49140118022 0x271200ec005023a) (w 0x2672011c007021e 0x43c47089e70906 0x7400880050fb2 0x292400587170046)))))) (q (q (q (q (q (w 0x3cc424c401d800a 0x205c3de87631466 0x13d42c185271036 0x13942ae858f0b46) (w 0x38fc24180fd0a6a 0x230c48989191216 0x8e00587d90102 0x37ac3bf867708d1)) (q (w 0x1e4c3cc88111486 0x14d41c1809f0f22 0x25944b688c90906 0x8c0ff802112ce) (w 0x19543588ffd0102 0x8600587d90796 0x10a4235885f1ded 0x7340088009023a))) (q (q (w 0x8e002801d1492 0x292401180211159 0x4400e800f039a 0x2c002811d000e) (w 0x69c06b8050801f 0x2464485889b1c7e 0x4743ec80071226 0x26ea008c00f000a)) (q (w 0xf2440f89670166 0xf64006401d83fe 0x13e4296801702f2 0x221c46888d71192) (w 0x22b432d801d119e 0x1408e87d9000e 0x2c0088717001e 0x1762006c0051492)))) (q (q (q (w 0x2c24186990c6a 0x6fc2b3859c8023 0x1fac6c087f3104e 0x7c1b281f90e66) (w 0x69c06b80f70022 0x5e43de8a491186 0x63c33a8f05095a 0x120c129824d0b06)) (q (w 0x244448c865b09f2 0x1c4918913111e 0x3c08e87d90102 0x1b442f884290e2e) (w 0x2400686d30a56 0x2c5a004c00b000a 0x104023802d004e 0x28ac0f987730e76))) (q (q (w 0x5e43d987bb0f72 0x362c02c847d03fe 0x26ec72980d70cb6 0x1f6446889a9138a) (w 0x17c438b800f023a 0x1b4c004852b0da2 0x2c0038005001a 0x13466585e08023)) (q (w 0x2c47089e709f2 0x196c0d884de802f 0x3c3ec8011002e 0x34369852b0e2e) (w 0x145248009000a 0x442002c0050542 0x1c1c002870d0542 0x1c45640098e12))))) (q (q (q (q (w 0x6444b5400d8016 0x25dc007c3eb155e 0x244c1f580128023 0x5e0028007138a) (w 0xa2422c874114bd 0x11e42938b3b1036 0x1450b84850b06 0x1adc6508f08803b)) (q (w 0x7e00580fd063a 0x114433825d0b91 0x7c201801d0cea 0x120c07e8dbf0476) (w 0xdec35b800713ce 0x140e8898f0bf6 0x1c45489230016 0x1c4438e80170bc6))) (q (q (w 0x4c48b40178012 0x5c1f581911d56 0x4e004871d000a 0x1c009871105c1) (w 0x1438e880f0016 0x4600287110022 0x44009c0950009 0x47408c8a028023)) (q (w 0x271200bc011000a 0x76002800702ea 0x5c0ba88ad0015 0x7e00280070e2e) (w 0xb9c58480ef03b1 0xb8c59d84591372 0x44249848908f2 0x8600580050012)))) (q (q (q (w 0xf457e80910171 0x8e0058009000a 0x8ec1498c8703b1 0x1f243e98359072a) (w 0x8c2c185271036 0x263418e8a170d8a 0x270c241800503a2 0x10ac00580070022)) (q (w 0x7c01084030612 0x1c4e185350012 0x4446f89e501fa 0x944c6812b0db6) (w 0x44004800503a2 0x8406f811e8043 0x1400388df1386 0x7c150800b0022))) (q (q (w 0x5c407800c8043 0x36002801f0042 0x25da007c00f0009 0x344ba800f13c6) (w 0x3a403f400d8022 0x29240068011000a 0x4c4412400d801a 0x144f383eb0036)) (q (w 0xfac09887fa801f 0x140bf8007138a 0x45406681c88023 0x1344f286df0ed6) (w 0x237c4e1853b034e 0x1c389803905a2 0x10a41b080f30686 0x2c006870d000a))))))))) (q (q (q (q (w 0x141f48068802f 0x4e40d9401b801a 0x1a5c34d839b0276 0x80415982ed05ea) (w 0x21bc390827718fe 0x1dcc3e581f30e76 0xe3c08d876b0ee2 0x2c30086b7009a)) (q (w 0x7c0ac8124803f 0x22e44da898f034e 0xe9c1f588e1138a 0x1c07c857b00d2) (w 0x3cc1af823b006a 0x34002842906c2 0x1e38680170036 0x1c50183eb00d1))) (q (q (w 0x1c340068005002e 0x279c0ca8236800f 0x7447084f9009a 0x6ac092852b0e2e) (w 0x1c368811d0da6 0x14214836101e6 0x16005800d0e1a 0x99457e84f30171)) (q (w 0x1b7c3f9848905ce 0x1c5c008800f0a5a 0xd8407980050006 0x34386842906be) (w 0x13f408340038016 0xc006842906c2 0xef4001c0130012 0x1c4400089a4800b)))) (q (w 0xc00280191346 0x2001c71f0003 0x1c6400040058e46 0x400180148003) (w 0x282a1000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h64 h73 h92 h105 h107 h109 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2462495 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z4161,Z876,Z876⟩,Z1552,Z2655⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,Z1002,(R Z1761 u97 97),Z2847⟩,⟨⟨Z509,Z3977,Z509,Z509⟩,Z1209,Z2052,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z728,Z4054,Z728,Z728⟩,Z1407,Z2375,Z3469⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1582,Z2681⟩,⟨⟨(R u71 Z330 71),Z3913,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,Z1845,(R u57 Z2923 57)⟩,⟨⟨Z574,Z3996,Z574,Z574⟩,(R u57 Z1251 57),(R Z2191 u41 41),(R u64 Z3283 64)⟩,⟨⟨Z765,Z4074,Z765,Z765⟩,(R Z1497 u125 125),Z2463,Z3524⟩⟩,⟨⟨⟨Z155,Z3787,Z155,Z155⟩,Z922,Z1604,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z3939,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u57 Z3012 57)⟩,⟨⟨Z612,Z4015,Z612,Z612⟩,(R (R Z1339 u89 89) u122 122),(R Z2249 u42 42),Z3339⟩,⟨⟨Z794,Z4109,Z794,Z794⟩,Z1513,Z2562,Z3574⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,Z961,(R u37 (R u1 Z1678 1) 37),Z2786⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,(R u71 Z1169 71),(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨⟨Z692,Z4034,Z692,Z692⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2329,Z3401⟩,⟨⟨Z811,(R Z4141 u107 107),Z811,Z811⟩,Z1534,Z2626,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3670,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z880,Z1556,(R u56 Z2659 56)⟩,⟨⟨(R Z295 u69 69),Z3896,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1017 u92 92),Z1791,(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z3981,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1220,(R u106 (R u105 Z2144 105) 106),(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u71 Z740 71),Z4059,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1411,Z2395,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,Z1586,Z2688⟩,⟨⟨(R u7 Z335 7),Z3920,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1070 u69 69),Z1857,(R u57 Z2947 57)⟩,⟨⟨Z581,Z4000,Z581,Z581⟩,Z1302,(R Z2196 u41 41),Z3319⟩,⟨⟨Z773,Z4079,Z773,Z773⟩,Z1501,Z2474,Z3531⟩⟩,⟨⟨⟨Z159,Z3805,Z159,Z159⟩,Z935,Z1627,(R u56 Z2757 56)⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1128,(R u37 Z1910 37),Z3052⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u109 109),Z4019,(R (R (R Z650 u69 69) u73 73) u109 109),(R (R (R Z650 u69 69) u73 73) u109 109)⟩,Z1353,(R u106 Z2263 106),Z3353⟩,⟨⟨Z798,(R Z4116 u107 107),Z798,Z798⟩,Z1517,Z2567,Z3579⟩⟩,⟨⟨⟨Z189,Z3859,Z189,Z189⟩,Z969,Z1728,Z2798⟩,⟨⟨(R u106 Z482 106),Z3962,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),Z3204⟩,⟨⟨Z701,Z4039,Z701,Z701⟩,Z1395,Z2345,Z3412⟩,⟨⟨(R u65 Z840 65),(R Z4146 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1538,(R (R Z2642 u113 113) u123 123),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,Z884,Z1565,Z2663⟩,⟨⟨(R u7 Z315 7),Z3900,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1022 u92 92),Z1818,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z560,Z3985,Z560,Z560⟩,(R Z1232 u120 120),(R u106 (R u105 Z2150 105) 106),(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u71 Z748 71),Z4064,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1447,(R (R Z2430 u107 107) u109 109),Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,Z1591,(R Z2695 u120 120)⟩,⟨⟨Z360,Z3928,Z360,Z360⟩,Z1076,Z1868,(R u57 Z2953 57)⟩,⟨⟨(R Z595 u92 92),Z4005,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1312,Z2230,Z3325⟩,⟨⟨Z777,Z4093,Z777,Z777⟩,Z1505,(R Z2486 u128 128),Z3540⟩⟩,⟨⟨⟨Z163,Z3826,Z163,Z163⟩,Z944,(R Z1653 u92 92),(R u56 Z2765 56)⟩,⟨⟨Z443,Z3948,Z443,Z443⟩,(R u7 Z1146 7),Z1931,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z661,Z4024,Z661,Z661⟩,Z1363,Z2267,Z3375⟩,⟨⟨Z802,Z4121,Z802,Z802⟩,Z1524,(R (R Z2591 u113 113) u122 122),Z3595⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,Z992,(R u106 Z1749 106),(R Z2803 u120 120)⟩,⟨⟨(R Z487 u73 73),Z3966,(R Z487 u73 73),(R Z487 u73 73)⟩,(R u56 Z1189 56),(R u101 (R u71 Z1999 71) 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z705,Z4044,Z705,Z705⟩,Z1399,(R u106 Z2367 106),Z3436⟩,⟨⟨Z864,Z4151,Z864,Z864⟩,Z1542,Z2647,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,Z895,Z1572,Z2667⟩,⟨⟨(R u71 Z320 71),Z3906,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,Z1839,(R u57 Z2916 57)⟩,⟨⟨Z570,(R Z3991 u107 107),Z570,Z570⟩,(R u57 Z1244 57),(R u106 Z2161 106),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z758,Z4069,Z758,Z758⟩,Z1471,(R u64 Z2443 64),Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z916,Z1597,Z2700⟩,⟨⟨(R u71 Z365 71),Z3935,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1102,(R u37 Z1879 37),(R u57 Z3002 57)⟩,⟨⟨Z602,Z4010,Z602,Z602⟩,(R (R Z1335 u89 89) u92 92),Z2240,Z3333⟩,⟨⟨Z787,Z4103,Z787,Z787⟩,Z1509,(R u57 Z2497 57),Z3568⟩⟩,⟨⟨⟨Z181,Z3830,Z181,Z181⟩,Z950,(R (R Z1657 u92 92) u128 128),Z2771⟩,⟨⟨Z454,Z3953,Z454,Z454⟩,(R u71 Z1161 71),(R u101 Z1936 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z667,Z4029,Z667,Z667⟩,Z1367,(R u37 Z2278 37),Z3386⟩,⟨⟨Z806,Z4129,Z806,Z806⟩,Z1530,Z2615,Z3613⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3874,(R Z269 u5 5),(R Z269 u5 5)⟩,Z996,Z1754,(R u56 Z2811 56)⟩,⟨⟨Z499,(R Z3972 u107 107),Z499,Z499⟩,(R u56 Z1197 56),(R u56 Z2028 56),Z3237⟩,⟨⟨(R u7 Z719 7),Z4049,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1403,Z2371,Z3454⟩,⟨⟨Z869,Z4156,Z869,Z869⟩,Z1546,Z2651,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z877,Z4165,Z877,Z877⟩,Z1553,Z2656⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,Z1003,Z1773,Z2850⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,Z1210,Z2055,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z733 71),Z4055,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1408,Z2382,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1583,Z2682⟩,⟨⟨(R u71 Z331 71),Z3916,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1056,Z1848,(R u57 Z2925 57)⟩,⟨⟨Z576,Z3997,Z576,Z576⟩,(R u57 Z1253 57),(R Z2193 u41 41),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z769,Z4076,Z769,Z769⟩,(R (R Z1498 u89 89) u125 125),Z2465,Z3525⟩⟩,⟨⟨⟨Z156,Z3789,Z156,Z156⟩,Z924,Z1606,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z370 71),Z3940,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,Z1905,(R u57 Z3013 57)⟩,⟨⟨Z615,Z4016,Z615,Z615⟩,Z1341,(R u106 Z2260 106),Z3341⟩,⟨⟨Z795,Z4111,Z795,Z795⟩,Z1514,Z2563,Z3575⟩⟩,⟨⟨⟨Z186,Z3840,Z186,Z186⟩,Z964,Z1712,Z2788⟩,⟨⟨(R u106 Z479 106),Z3959,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u71 Z1171 71),Z1957,Z3158⟩,⟨⟨Z694,Z4035,Z694,Z694⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2333,Z3403⟩,⟨⟨(R u1 Z814 1),(R Z4142 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1535,Z2627,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3674,Z35,Z35⟩,Z881,Z1558,(R u56 Z2660 56)⟩,⟨⟨(R Z296 u69 69),Z3897,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1018 u92 92),(R (R Z1813 u97 97) u107 107),(R u56 Z2863 56)⟩,⟨⟨Z546,Z3982,Z546,Z546⟩,Z1222,(R u106 (R u105 Z2145 105) 106),(R u64 Z3270 64)⟩,⟨⟨(R u71 Z742 71),Z4060,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1412,Z2406,Z3500⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z907,Z1588,Z2689⟩,⟨⟨(R u7 Z339 7),(R Z3924 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),Z1860,(R u57 Z2948 57)⟩,⟨⟨Z583,Z4001,Z583,Z583⟩,Z1309,Z2223,Z3321⟩,⟨⟨Z774,Z4081,Z774,Z774⟩,Z1502,(R Z2482 u128 128),Z3533⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,Z938,Z1634,Z2760⟩,⟨⟨(R Z410 u41 41),Z3944,(R Z410 u41 41),(R Z410 u41 41)⟩,(R u7 Z1135 7),(R u37 Z1911 37),(R u64 Z3064 64)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4020,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1355,(R u106 Z2264 106),Z3357⟩,⟨⟨Z799,Z4118,Z799,Z799⟩,Z1518,Z2580,Z3589⟩⟩,⟨⟨⟨Z190,Z3861,Z190,Z190⟩,Z970,Z1731,Z2799⟩,⟨⟨(R u106 Z484 106),Z3963,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1182,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z702,Z4040,Z702,Z702⟩,Z1396,Z2349,Z3432⟩,⟨⟨(R u65 Z843 65),Z4147,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1539,(R Z2643 u113 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,Z891,Z1566,(R u56 Z2664 56)⟩,⟨⟨(R u7 Z316 7),Z3902,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,Z1819,(R u56 Z2882 56)⟩,⟨⟨Z567,Z3987,Z567,Z567⟩,(R Z1233 u120 120),(R u106 (R u105 Z2152 105) 106),(R u64 Z3276 64)⟩,⟨⟨(R u71 Z749 71),Z4065,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1468,(R (R Z2434 u107 107) u109 109),Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z911,Z1592,(R Z2696 u120 120)⟩,⟨⟨(R u71 Z361 71),Z3930,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1077,Z1869,(R u57 Z2955 57)⟩,⟨⟨(R Z596 u92 92),Z4006,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1313,Z2231,Z3327⟩,⟨⟨Z782,Z4097,Z782,Z782⟩,Z1506,(R Z2487 u128 128),Z3563⟩⟩,⟨⟨⟨Z164,Z3827,Z164,Z164⟩,Z945,(R (R Z1654 u92 92) u128 128),(R u56 Z2766 56)⟩,⟨⟨Z446,Z3949,Z446,Z446⟩,(R u7 Z1148 7),(R u101 Z1932 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z663,(R Z4026 u107 107),Z663,Z663⟩,Z1364,Z2268,Z3382⟩,⟨⟨Z803,Z4126,Z803,Z803⟩,Z1527,(R (R Z2592 u113 113) u122 122),Z3596⟩⟩,⟨⟨⟨Z261,Z3866,Z261,Z261⟩,Z993,Z1750,(R Z2805 u120 120)⟩,⟨⟨Z493,Z3968,Z493,Z493⟩,Z1193,(R u101 (R u71 Z2000 71) 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4045,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1400,(R u106 Z2368 106),Z3437⟩,⟨⟨Z865,Z4152,Z865,Z865⟩,Z1543,(R u56 Z2648 56),Z3652⟩⟩⟩,⟨⟨⟨⟨Z61,Z3724,Z61,Z61⟩,Z897,Z1577,Z2675⟩,⟨⟨(R u71 Z321 71),Z3908,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),Z1842,(R u57 Z2918 57)⟩,⟨⟨Z571,Z3992,Z571,Z571⟩,(R u57 Z1245 57),(R (R u106 Z2169 106) u122 122),(R u64 Z3280 64)⟩,⟨⟨Z759,(R Z4071 u107 107),Z759,Z759⟩,Z1472,(R u64 Z2452 64),Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,Z1598,Z2722⟩,⟨⟨(R u71 Z366 71),Z3936,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1119,(R u37 Z1880 37),(R u57 Z3003 57)⟩,⟨⟨Z605,Z4011,Z605,Z605⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2241,Z3335⟩,⟨⟨Z788,(R Z4106 u107 107),Z788,Z788⟩,Z1510,(R u57 Z2499 57),Z3569⟩⟩,⟨⟨⟨Z182,Z3831,Z182,Z182⟩,Z952,(R (R Z1658 u92 92) u128 128),Z2772⟩,⟨⟨Z457,Z3954,Z457,Z457⟩,(R u71 Z1163 71),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨Z670,Z4031,Z670,Z670⟩,Z1384,(R u37 Z2290 37),Z3388⟩,⟨⟨Z807,Z4130,Z807,Z807⟩,Z1531,Z2616,Z3614⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3875,(R Z270 u5 5),(R Z270 u5 5)⟩,Z997,(R u106 Z1755 106),(R u56 Z2813 56)⟩,⟨⟨Z500,Z3973,Z500,Z500⟩,(R u56 Z1198 56),Z2029,Z3257⟩,⟨⟨(R u7 Z722 7),Z4050,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1404,(R u106 Z2372 106),Z3456⟩,⟨⟨Z871,Z4157,Z871,Z871⟩,Z1547,(R u56 Z2652 56),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4166,Z878,Z878⟩,Z1554,Z2657⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,Z1009,Z1787,(R Z2855 u120 120)⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,Z1213,(R Z2058 u120 120),(R u64 Z3265 64)⟩,⟨⟨(R u71 Z736 71),(R Z4057 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1409,Z2383,Z3477⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,Z1584,Z2683⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3917,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,Z1850,(R u57 Z2927 57)⟩,⟨⟨Z577,Z3998,Z577,Z577⟩,(R u57 Z1254 57),(R Z2194 u41 41),Z3317⟩,⟨⟨Z770,Z4077,Z770,Z770⟩,(R (R Z1499 u89 89) u125 125),Z2468,Z3528⟩⟩,⟨⟨⟨Z157,Z3791,Z157,Z157⟩,Z926,Z1608,Z2753⟩,⟨⟨Z386,Z3941,Z386,Z386⟩,Z1126,(R u37 Z1906 37),(R u57 Z3014 57)⟩,⟨⟨Z628,Z4017,Z628,Z628⟩,Z1346,(R u106 Z2261 106),Z3351⟩,⟨⟨Z796,Z4112,Z796,Z796⟩,Z1515,Z2564,Z3577⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,Z966,Z1724,Z2796⟩,⟨⟨Z480,Z3960,Z480,Z480⟩,(R u71 Z1172 71),(R u37 (R u7 Z1962 7) 37),(R u64 Z3162 64)⟩,⟨⟨Z699,Z4036,Z699,Z699⟩,(R (R Z1392 u92 92) u123 123),Z2339,Z3408⟩,⟨⟨(R u1 Z817 1),(R Z4144 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1536,Z2630,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,Z882,Z1559,Z2661⟩,⟨⟨(R Z298 u69 69),Z3898,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1020 u92 92),(R Z1814 u97 97),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨Z548,Z3983,Z548,Z548⟩,Z1225,(R u106 (R u105 Z2147 105) 106),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u71 Z745 71),Z4062,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1413,Z2408,Z3501⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z908,Z1589,Z2693⟩,⟨⟨(R u7 Z340 7),Z3925,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1073 u69 69),Z1865,(R u57 Z2950 57)⟩,⟨⟨(R Z593 u92 92),Z4002,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1310,Z2228,Z3322⟩,⟨⟨Z775,(R Z4087 u107 107),Z775,Z775⟩,Z1503,(R Z2484 u128 128),Z3534⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,Z940,Z1635,Z2762⟩,⟨⟨Z440,Z3945,Z440,Z440⟩,(R u7 Z1137 7),(R u37 Z1912 37),Z3076⟩,⟨⟨Z652,Z4022,Z652,Z652⟩,Z1358,(R u106 Z2265 106),Z3372⟩,⟨⟨Z800,Z4119,Z800,Z800⟩,Z1519,(R (R Z2588 u113 113) u122 122),Z3591⟩⟩,⟨⟨⟨Z191,Z3862,Z191,Z191⟩,Z977,(R Z1734 u42 42),(R Z2801 u120 120)⟩,⟨⟨(R u106 Z485 106),Z3964,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1183,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z703,(R Z4042 u107 107),Z703,Z703⟩,Z1397,(R Z2351 u42 42),Z3433⟩,⟨⟨(R u65 Z849 65),Z4148,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1540,(R (R Z2644 u113 113) u123 123),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,Z892,Z1569,(R u56 Z2665 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3903,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,Z1822,(R u57 Z2914 57)⟩,⟨⟨Z568,Z3988,Z568,Z568⟩,(R u57 Z1239 57),(R u106 Z2154 106),(R u64 Z3277 64)⟩,⟨⟨(R u71 Z751 71),Z4067,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1469,Z2435,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z912,Z1594,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z362 71),Z3933,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,Z1870,(R u57 Z3000 57)⟩,⟨⟨(R Z597 u92 92),Z4007,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1314,Z2232,Z3328⟩,⟨⟨Z783,Z4099,Z783,Z783⟩,Z1507,(R u57 Z2490 57),Z3564⟩⟩,⟨⟨⟨Z178,Z3828,Z178,Z178⟩,Z947,(R (R Z1655 u92 92) u128 128),(R u56 Z2768 56)⟩,⟨⟨Z451,Z3950,Z451,Z451⟩,Z1151,(R u101 Z1933 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z664,Z4027,Z664,Z664⟩,Z1365,Z2269,Z3384⟩,⟨⟨Z804,Z4127,Z804,Z804⟩,Z1528,(R Z2593 u122 122),Z3601⟩⟩,⟨⟨⟨Z264,Z3868,Z264,Z264⟩,Z994,(R u106 Z1752 106),Z2806⟩,⟨⟨Z496,Z3969,Z496,Z496⟩,Z1194,Z2011,Z3211⟩,⟨⟨(R u7 Z714 7),Z4047,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1401,Z2369,Z3439⟩,⟨⟨Z866,Z4153,Z866,Z866⟩,Z1544,Z2649,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,Z1580,Z2676⟩,⟨⟨(R u71 Z327 71),Z3909,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),Z1843,(R u57 Z2920 57)⟩,⟨⟨Z572,Z3993,Z572,Z572⟩,(R u57 Z1248 57),Z2179,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z762,Z4072,Z762,Z762⟩,(R (R Z1495 u89 89) u125 125),Z2457,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,Z1600,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z367 71),Z3937,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1120,(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57)⟩,⟨⟨Z606,Z4012,Z606,Z606⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2242,Z3337⟩,⟨⟨Z790,Z4107,Z790,Z790⟩,Z1511,(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨Z183,Z3832,Z183,Z183⟩,Z954,(R u37 (R u1 Z1666 1) 37),Z2773⟩,⟨⟨(R Z462 u42 42),Z3955,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1165 71),(R u101 Z1938 101),(R u57 Z3118 57)⟩,⟨⟨Z675,Z4032,Z675,Z675⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2291 37),Z3390⟩,⟨⟨Z809,Z4131,Z809,Z809⟩,Z1532,Z2618,Z3615⟩⟩,⟨⟨⟨Z285,Z3876,Z285,Z285⟩,Z999,(R u106 Z1756 106),Z2832⟩,⟨⟨Z503,Z3974,Z503,Z503⟩,(R u56 Z1200 56),Z2033,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4051,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1405,(R u106 Z2373 106),Z3458⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,Z1550,(R u56 Z2653 56),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,Z4167,Z879,Z879⟩,Z1555,(R u56 Z2658 56)⟩,⟨⟨(R Z294 u69 69),Z3895,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1015,Z1788,(R Z2856 u120 120)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z3980,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1219,(R Z2060 u120 120),(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u71 Z739 71),Z4058,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1410,Z2389,Z3479⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,Z1585,Z2687⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,Z1062,Z1856,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z579,Z3999,Z579,Z579⟩,Z1288,Z2195,Z3318⟩,⟨⟨Z771,Z4078,Z771,Z771⟩,Z1500,Z2470,Z3530⟩⟩,⟨⟨⟨Z158,Z3792,Z158,Z158⟩,Z932,Z1609,(R u56 Z2754 56)⟩,⟨⟨(R u1 Z389 1),Z3942,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,(R u37 Z1907 37),(R u57 Z3015 57)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4018,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,Z1349,(R u106 Z2262 106),Z3352⟩,⟨⟨Z797,Z4113,Z797,Z797⟩,Z1516,Z2565,Z3578⟩⟩,⟨⟨⟨Z188,Z3858,Z188,Z188⟩,Z968,Z1725,Z2797⟩,⟨⟨(R u106 Z481 106),Z3961,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),Z3183⟩,⟨⟨Z700,Z4038,Z700,Z700⟩,(R (R Z1393 u89 89) u123 123),Z2344,Z3410⟩,⟨⟨Z833,(R Z4145 u107 107),Z833,Z833⟩,Z1537,(R (R Z2641 u113 113) u123 123),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1564,Z2662⟩,⟨⟨(R u7 Z306 7),Z3899,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1021 u92 92),(R (R Z1817 u97 97) u107 107),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z554,Z3984,Z554,Z554⟩,(R Z1231 u120 120),(R u106 (R u105 Z2148 105) 106),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u71 Z746 71),Z4063,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1414,Z2418,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z909,Z1590,(R Z2694 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3926,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1075 u69 69),Z1866,(R u57 Z2951 57)⟩,⟨⟨Z594,Z4003,Z594,Z594⟩,Z1311,Z2229,Z3324⟩,⟨⟨Z776,Z4089,Z776,Z776⟩,Z1504,(R Z2485 u128 128),Z3536⟩⟩,⟨⟨⟨Z162,Z3825,Z162,Z162⟩,Z943,Z1646,(R u56 Z2764 56)⟩,⟨⟨Z441,Z3946,Z441,Z441⟩,(R u7 Z1141 7),(R u37 Z1914 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z657,Z4023,Z657,Z657⟩,Z1362,Z2266,Z3373⟩,⟨⟨Z801,Z4120,Z801,Z801⟩,Z1520,(R (R Z2589 u113 113) u122 122),Z3593⟩⟩,⟨⟨⟨Z192,Z3863,Z192,Z192⟩,Z991,(R Z1737 u42 42),(R Z2802 u120 120)⟩,⟨⟨(R u106 Z486 106),Z3965,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u56 Z1186 56),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z704,Z4043,Z704,Z704⟩,Z1398,(R u106 Z2366 106),Z3434⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4150,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1541,(R (R Z2646 u113 113) u123 123),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1571,(R u56 Z2666 56)⟩,⟨⟨(R u71 Z319 71),Z3904,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1028,Z1831,(R u57 Z2915 57)⟩,⟨⟨Z569,Z3989,Z569,Z569⟩,(R u57 Z1242 57),(R u106 Z2156 106),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z754,Z4068,Z754,Z754⟩,Z1470,(R u64 Z2438 64),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z913,Z1595,(R Z2699 u120 120)⟩,⟨⟨(R u71 Z364 71),Z3934,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1101,(R u37 Z1873 37),(R u57 Z3001 57)⟩,⟨⟨(R Z598 u92 92),(R Z4009 u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1331,Z2233,Z3331⟩,⟨⟨Z785,Z4101,Z785,Z785⟩,Z1508,(R u57 Z2493 57),Z3566⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,Z948,(R Z1656 u128 128),(R u56 Z2769 56)⟩,⟨⟨Z452,(R Z3952 u107 107),Z452,Z452⟩,(R u71 Z1158 71),(R u101 Z1934 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z665,Z4028,Z665,Z665⟩,Z1366,(R Z2274 u107 107),Z3385⟩,⟨⟨Z805,Z4128,Z805,Z805⟩,Z1529,Z2594,Z3610⟩⟩,⟨⟨⟨Z267,Z3873,Z267,Z267⟩,Z995,(R u106 Z1753 106),(R u56 Z2807 56)⟩,⟨⟨Z497,Z3970,Z497,Z497⟩,(R u56 Z1195 56),Z2022,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z716 7),Z4048,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1402,Z2370,Z3451⟩,⟨⟨Z868,Z4155,Z868,Z868⟩,Z1545,Z2650,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,Z1581,Z2677⟩,⟨⟨(R u71 Z328 71),Z3910,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,Z1844,(R u57 Z2922 57)⟩,⟨⟨Z573,Z3994,Z573,Z573⟩,(R u57 Z1250 57),Z2189,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z764,Z4073,Z764,Z764⟩,(R (R Z1496 u89 89) u125 125),Z2462,Z3521⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,Z921,Z1603,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z368 71),Z3938,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u101 Z1892 101),(R u57 Z3011 57)⟩,⟨⟨Z609,Z4014,Z609,Z609⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2243,Z3338⟩,⟨⟨Z791,Z4108,Z791,Z791⟩,Z1512,Z2541,Z3572⟩⟩,⟨⟨⟨Z184,Z3833,Z184,Z184⟩,Z958,(R u37 (R u1 Z1672 1) 37),Z2784⟩,⟨⟨Z477,Z3957,Z477,Z477⟩,(R u71 Z1167 71),(R u101 Z1939 101),(R u57 Z3123 57)⟩,⟨⟨Z678,Z4033,Z678,Z678⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2299 u41 41),Z3397⟩,⟨⟨Z810,(R Z4140 u107 107),Z810,Z810⟩,Z1533,Z2619,Z3616⟩⟩,⟨⟨⟨Z287,Z3877,Z287,Z287⟩,Z1000,(R u106 Z1758 106),Z2843⟩,⟨⟨Z505,Z3975,Z505,Z505⟩,(R u56 Z1201 56),Z2048,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4053,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1406,(R u106 Z2374 106),Z3463⟩,⟨⟨Z875,Z4160,Z875,Z875⟩,Z1551,(R u56 Z2654 56),Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
