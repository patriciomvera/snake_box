import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2472573 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 13490495621) (lf 130857723297968)) (node (node (lf 253969) (lf 12214460470) (lf 253969) (lf 253969)) (lf 130303739125925) (lf 53331750363153) (lf 3252619)) (node (node (lf 84628054252200188107210772) (lf 2031702) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93694038668630720082395158) (lf 69825498701911) (lf 3522869)) (node (lf 53328528777241) (lf 68723839311901) (lf 15638257833) (lf 3359091))) (node (node (node (lf 13221798021) (lf 94569274638376) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 99135754527523827993837576) (lf 7852564533)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 1613973) (lf 3178765)) (node (node (lf 1269787) (lf 17047683198) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 123710025179297) (lf 3195205)) (node (lf 1008894837687255184) (lf 1135011022429913260) (lf 7449976939) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 98967589650476) (lf 40133852274697) (lf 40133852274697)) (lf 101716705222793) (lf 1925325) (lf 8389615675)) (node (node (lf 29139004465171) (lf 1695811) (lf 29139004465171) (lf 29139004465171)) (lf 11879702697) (lf 53332287234073) (lf 3522841)) (node (lf 85837127663781805736230924) (lf 136901614182553) (lf 107598382910851810972958756) (lf 3359063)) (node (lf 24741763391493) (lf 69823216705591) (lf 15906726117) (lf 1695751))) (node (node (node (lf 7379454317793297612932) (lf 12080119860) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 129204227498147) (lf 13758931085) (lf 8523604031)) (node (node (lf 1237015) (lf 1695830) (lf 1237015) (lf 1237015)) (lf 93089501971846011145191444) (lf 53332555816989) (lf 3522857)) (node (lf 4228112407) (lf 104466155389082) (lf 130857454854342) (lf 3457381)) (node (lf 95119098552453) (lf 4362592305) (lf 9298226494919463764140) (lf 94568200896536)))) (node (node (node (node (lf 10872733828) (lf 102265050841116) (lf 10872733828) (lf 10872733828)) (lf 56628540137507) (lf 1026932878649892996) (lf 974965)) (node (node (lf 1302673) (lf 125356540198966) (lf 1302673) (lf 1302673)) (lf 8707709976289488486540) (lf 15101206733) (lf 3326211)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407757334) (lf 105785658228184424664121374) (lf 3506487)) (node (lf 53330676293657) (lf 68723570745373) (lf 16712016101) (lf 3539315))) (node (node (node (lf 188423) (lf 11274813480) (lf 188423) (lf 188423)) (lf 1384489) (lf 128107132035269) (lf 7986798679)) (node (node (lf 11879456905) (lf 139650460008506) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 14832672917) (lf 3244303)) (node (lf 32437673615379) (lf 35737953542169) (lf 1013431976714764448) (lf 3375433)) (node (lf 87650737709102135901454371) (lf 1564735) (lf 15906726059) (lf 11275395112))) (node (node (node (lf 79791760605864921497911300) (lf 11543273516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 5436448837) (lf 8389501021)) (node (node (lf 29139004465157) (lf 2031683) (lf 29139004465157) (lf 29139004465157)) (lf 11879653521) (lf 16711885001) (lf 3490077)) (node (lf 103914386186381) (lf 1116994424628641944) (lf 130307766132933) (lf 3539287)) (node (lf 55528088969221) (lf 105015911309487) (lf 130307900350637) (lf 15033171975))) (node (node (node (lf 24740957888517) (lf 13893009460) (lf 24740957888517) (lf 24740957888517)) (lf 129205167022243) (lf 8707854109071898083468) (lf 17114710206)) (node (node (lf 47830836387863) (lf 15302516836) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025196665124454420) (lf 15101305037) (lf 3391789)) (node (lf 12819112095) (lf 35738222026781) (lf 1071984270166769830) (lf 3408231)) (node (lf 125905424130181) (lf 565315) (lf 16040943847) (lf 10201071640)))) (node (node (node (node (lf 10000343173) (lf 13892812828) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 113263121064070) (lf 974947)) (node (node (lf 1433735) (lf 139650191573046) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14027399313) (lf 3457285)) (node (node (lf 101715631349897) (lf 126459138850916) (lf 101715631349897) (lf 101715631349897)) (lf 104465954168998) (lf 1843297) (lf 3440955)) (node (lf 123705863954585) (lf 103916399599773) (lf 136904835899561) (lf 3219847))) (node (node (node (lf 1237127) (lf 13892911144) (lf 1237127) (lf 1237127)) (lf 89464347826477860678582280) (lf 7969930299079227113608) (lf 16712007896)) (node (node (lf 14027202705) (lf 1695808) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 12618104422856315822102) (lf 3277077)) (node (lf 12483543195) (lf 101717107974297) (lf 6913040483) (lf 3539273)) (node (lf 93469629776035) (lf 69823350956091) (lf 68726792478821) (lf 12214255623))) (node (node (node (lf 110511187370117) (lf 123156845821996) (lf 110511187370117) (lf 110511187370117)) (lf 32438747504683) (lf 5167947789) (lf 16980476092)) (node (node (lf 10537345173) (lf 13422477384) (lf 10537345173) (lf 10537345173)) (lf 3557187619) (lf 123709622395033) (lf 3178785)) (node (lf 8117288054694580748428) (lf 94905178124558541550665770) (lf 129757741613220) (lf 3318163)) (node (lf 55528894275589) (lf 140200551866527) (lf 15906676909) (lf 15436144742))) (node (node (node (lf 86321394720901) (lf 126455917625396) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 778319) (lf 140203706269886)) (node (node (lf 84023517438318590189256710) (lf 2031823) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101716973625493) (lf 123709890863261) (lf 3178801)) (node (lf 14966579355) (lf 68723570860085) (lf 57731273498665) (lf 3309933)) (node (lf 125906229436549) (lf 55530505183301) (lf 16040911023) (lf 13892780056)))) (node (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 40136939708425) (lf 811059)) (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1777861) (lf 3547567)) (node (node (lf 7969822190145161576596) (lf 16644882534) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 106389051217826615441096736) (lf 3440961)) (node (lf 123705863905425) (lf 139100905971885) (lf 15638012073) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 8560262142083443753096) (lf 136904768684216)) (node (node (lf 1812127763) (lf 15435874368) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 1777753) (lf 3408153)) (node (lf 51129237069845) (lf 136901614297241) (lf 1876069) (lf 3293515)) (node (lf 29140078338083) (lf 69823350956079) (lf 68726792429613) (lf 524295))) (node (node (node (lf 110512261243017) (lf 138550008840236) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 14832771277) (lf 139104060407996)) (node (node (lf 99516339626117) (lf 16644636744) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 6241869851) (lf 3408169)) (node (lf 8117414157133615890572) (lf 104466222637226) (lf 108203214782563847118798886) (lf 3539297)) (node (lf 99517413499043) (lf 1144019321196232862) (lf 139104127590605) (lf 17046683655))) (node (node (node (lf 112711552868493) (lf 102266795671606) (lf 112711552868493) (lf 112711552868493)) (lf 90673421238057828838834188) (lf 1827023) (lf 8389402689)) (node (node (lf 100066162565254) (lf 17047347326) (lf 100066162565254) (lf 100066162565254)) (lf 103366241058964) (lf 16980353181) (lf 3391797)) (node (lf 1318945) (lf 35738221977629) (lf 136904835916005) (lf 3285391)) (node (lf 8412526040113556504708) (lf 11953940561512599404548) (lf 16040960233) (lf 126454038577176))))) (node (node (node (node (node (lf 1106053) (lf 94568469331996) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 15369609413) (lf 130857723101360)) (node (node (lf 385041) (lf 13893025846) (lf 385041) (lf 385041)) (lf 103915460010125) (lf 12396644407632502292496) (lf 3260675)) (node (node (lf 84628054252196339615170568) (lf 16912449622) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407855654) (lf 53332690001951) (lf 3359031)) (node (lf 53330676293661) (lf 33538661785629) (lf 136904835915977) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 8523800679)) (node (node (lf 10805715085) (lf 126456320278586) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 14832836805) (lf 3195149)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 123709890961569) (lf 3227973)) (node (lf 1335331) (lf 1135011022429913244) (lf 7449960547) (lf 10201653272))) (node (node (node (lf 40134926016521) (lf 100067101294636) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 1925327) (lf 8523833403)) (node (node (lf 15944596496389) (lf 704579) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 15101272265) (lf 3195163)) (node (lf 103914654638235) (lf 833265998702641304) (lf 107598678058756990325784612) (lf 3424599)) (node (lf 55528357437477) (lf 69823216672815) (lf 16980484331) (lf 1695879))) (node (node (node (lf 7379454317793767399558) (lf 12080144436) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 129205167038635) (lf 15906611405) (lf 69826438225983)) (node (node (lf 30238247673875) (lf 15033172047) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025198314593337380) (lf 68725718605853) (lf 3195179)) (node (lf 86441664369572614550798358) (lf 1548349) (lf 130857454854310) (lf 3506533)) (node (lf 125905692598437) (lf 4362592289) (lf 1957999) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 10469507100) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 1630279) (lf 958563)) (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (lf 8707709976289488437388) (lf 14027432081) (lf 3350935)) (node (node (lf 101715631349911) (lf 16644833376) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091751) (lf 140202833862815) (lf 3522871)) (node (lf 87046200935750735069642768) (lf 103916399665325) (lf 15638241481) (lf 3252619))) (node (node (node (lf 319495) (lf 11274838056) (lf 319495) (lf 319495)) (lf 57727649128487) (lf 128107668971721) (lf 7986798647)) (node (node (lf 14026940553) (lf 548928) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 120960776175764) (lf 3260687)) (node (lf 10404368998033204142098) (lf 31339638497305) (lf 1013431976714698912) (lf 3408201)) (node (lf 11208532131) (lf 35738356244535) (lf 16040943787) (lf 11543830572))) (node (node (node (lf 84122371432581) (lf 109962706092076) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 7315529805) (lf 114852565098911132447113276)) (node (node (lf 10182836931262867980292) (lf 17046683715) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 797232803100295312) (lf 14564270233) (lf 3440927)) (node (lf 103914654638229) (lf 1116994424494424216) (lf 129757943210180) (lf 3277149)) (node (lf 29140078338053) (lf 105015911309471) (lf 139104127639725) (lf 15033491552))) (node (node (node (lf 42334217805837) (lf 12080300084) (lf 42334217805837) (lf 42334217805837)) (lf 837765199746654370) (lf 1695823) (lf 17114579134)) (node (node (lf 47832447000599) (lf 15435874383) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025198314593222676) (lf 16980386013) (lf 3440941)) (node (lf 14966595743) (lf 68723839311931) (lf 130857387475110) (lf 3457383)) (node (lf 99517413499013) (lf 581699) (lf 17114718443) (lf 10201096216)))) (node (node (node (node (lf 11074084997) (lf 10469687324) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 1035941177416278150) (lf 974899)) (node (node (lf 1433759) (lf 12482773050) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 15101206673) (lf 3482023)) (node (node (lf 119309428072601) (lf 16644866148) (lf 119309428072601) (lf 119309428072601)) (lf 104465954168982) (lf 6510338141) (lf 3277119)) (node (lf 88521223381137) (lf 139100906021037) (lf 128108474212521) (lf 3375485))) (node (node (node (lf 1368199) (lf 11274993704) (lf 1368199) (lf 1368199)) (lf 89464347826477860678565896) (lf 8560226109437932765320) (lf 16712007864)) (node (node (lf 7674638256168252833928) (lf 704576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 12618104419557713690646) (lf 3162391)) (node (lf 1286173) (lf 136901614297269) (lf 7181475939) (lf 3195211)) (node (lf 1351717) (lf 35738356211759) (lf 59930565189677) (lf 12214919222))) (node (node (node (lf 92919001391241) (lf 125355869110316) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 6241755149) (lf 16980345020)) (node (node (lf 99516071190661) (lf 123158724870216) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 136904298930329) (lf 3522851)) (node (lf 8117414157133615939732) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3342687)) (node (lf 95119098552483) (lf 140200551833775) (lf 16980484301) (lf 2031623))) (node (node (node (lf 95117487743109) (lf 16644472884) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 909391) (lf 8523849825)) (node (node (lf 84023517546408279781031942) (lf 16912449615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103366442524836) (lf 139103322218653) (lf 3211569)) (node (lf 12819095703) (lf 68723570860077) (lf 57731273269289) (lf 3162479)) (node (lf 6641602578041397330052) (lf 42336097181701) (lf 17114718383) (lf 10201251864)))) (node (node (node (node (lf 13221601413) (lf 16644276252) (lf 13221601413) (lf 13221601413)) (lf 127005338427555) (lf 57729259986953) (lf 13651140118578578866226)) (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 1777813) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 123710025212121) (lf 3522881)) (node (lf 725166411895472272) (lf 139100905971869) (lf 136904835670185) (lf 3473789))) (node (node (node (lf 40133852209157) (lf 16644374568) (lf 40133852209157) (lf 40133852209157)) (lf 101716168335497) (lf 876635) (lf 136904768684216)) (node (node (lf 1220629) (lf 2031680) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 53332287348809) (lf 3424537)) (node (lf 18143888187405) (lf 101716973658265) (lf 59930162520133) (lf 3342667)) (node (lf 55528357404707) (lf 69823350956063) (lf 59930162339885) (lf 1105984))) (node (node (node (lf 6198790635083801870468) (lf 139649520484396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 15906513101) (lf 2089087)) (node (node (lf 10537312389) (lf 138551887888456) (lf 10537312389) (lf 10537312389)) (lf 3959840803) (lf 6376087579) (lf 3424553)) (node (lf 1302559) (lf 104466222637210) (lf 108203214755541699262988326) (lf 3375461)) (node (lf 125905692565667) (lf 1144019320927797406) (lf 139104127590573) (lf 17046757502))) (node (node (node (lf 95118293049477) (lf 12214337590) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307602444) (lf 1958095) (lf 3162371)) (node (node (lf 1253401) (lf 15033172054) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 139103053652125) (lf 3424565)) (node (lf 35736342749209) (lf 68723839311925) (lf 128108608659657) (lf 3309935)) (node (lf 8412526040113757855876) (lf 13758963909) (lf 16040927441) (lf 16644243480))))) (node (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 13758931077) (lf 130857454665904)) (node (node (lf 9961593105864873607174) (lf 12214517814) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739076749) (lf 123709085556937) (lf 3285391)) (node (node (lf 84628054252200188107210760) (lf 17046683734) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855638) (lf 69825364451415) (lf 3408183)) (node (lf 35736342700049) (lf 68723570810925) (lf 136904835915945) (lf 3424627))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 8486322024707362447494) (lf 114912455614661) (lf 8523800663)) (node (node (lf 14026940557) (lf 16644522042) (lf 14026940557) (lf 14026940557)) (lf 16040452267) (lf 14832836757) (lf 3162383)) (node (lf 50029725442067) (lf 31339772715033) (lf 123709890896033) (lf 3162439)) (node (lf 2617548835) (lf 1135011022429847708) (lf 7449960491) (lf 10470088732))) (node (node (node (lf 40134926082057) (lf 102266124582956) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 15705161932) (lf 2072701)) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 11879686313) (lf 16711950553) (lf 3244315)) (node (lf 121506840682651) (lf 1116994424628740264) (lf 107598678076771388835266596) (lf 3473751)) (node (lf 29139809902597) (lf 69823216672799) (lf 15906726061) (lf 704519))) (node (node (node (lf 15944059559941) (lf 109963242962996) (lf 15944059559941) (lf 15944059559941)) (lf 129204361715875) (lf 14832738445) (lf 140203773386943)) (node (node (lf 47830433718291) (lf 15034081376) (lf 47830433718291) (lf 47830433718291)) (lf 93091568025198314593337364) (lf 68725987057741) (lf 3244331)) (node (lf 10805829787) (lf 35738222026805) (lf 1071984270166769830) (lf 3539301)) (node (lf 99517145063557) (lf 4362477601) (lf 61030076833839) (lf 100065759117336)))) (node (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 56630687899719) (lf 958515)) (node (node (lf 1695889) (lf 16644489270) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 15101206729) (lf 3416479)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091735) (lf 123160269275294) (lf 3359035)) (node (lf 88521357631641) (lf 103916399665309) (lf 15638241449) (lf 3449251))) (node (node (node (lf 581639) (lf 109962437656616) (lf 581639) (lf 581639)) (lf 89464347826477860678582308) (lf 128107668906121) (lf 7986667575)) (node (node (lf 11879587985) (lf 13422362688) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 65426915254295) (lf 3293455)) (node (lf 102815008792731) (lf 35737953443865) (lf 1013431976446263456) (lf 3457353)) (node (lf 11476967587) (lf 35738356244527) (lf 130857723322538) (lf 12080021511))) (node (node (node (lf 92918464454789) (lf 13892943916) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034107016) (lf 6241755205) (lf 139104127525053)) (node (node (lf 86321931657349) (lf 13422420040) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 16711884953) (lf 3490079)) (node (lf 121506572181645) (lf 1531963) (lf 129757943210148) (lf 3244383)) (node (lf 55528894341157) (lf 140200551866551) (lf 16980484325) (lf 15301927012))) (node (node (node (lf 9887797112474236461060) (lf 123157382692916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053937981860438178) (lf 663631) (lf 140203706269886)) (node (node (lf 47832446984211) (lf 15436734566) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447589) (lf 15101304989) (lf 3457325)) (node (lf 10671579287) (lf 33539064504365) (lf 1908841) (lf 3506535)) (node (lf 125906229502117) (lf 811075) (lf 16040943791) (lf 109961363914776)))) (node (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 126457663250566) (lf 1007715)) (node (node (lf 1695903) (lf 12482797626) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 8265082710607389065360) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352037526) (lf 6510338129) (lf 3375425)) (node (lf 123705863938201) (lf 139100906021021) (lf 16712016073) (lf 3391869))) (node (node (node (lf 1630343) (lf 123156577386536) (lf 1630343) (lf 1630343)) (lf 97318121824421) (lf 8560262138234951729288) (lf 16711876792)) (node (node (lf 1543675923) (lf 15033172032) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 103367511432038939215052822) (lf 3277079)) (node (lf 18143888236557) (lf 101717107875993) (lf 6778806307) (lf 3244363)) (node (lf 29139809902627) (lf 35738356211743) (lf 68726792478765) (lf 12482723847))) (node (node (node (lf 110511187435657) (lf 126455380754476) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 7315496973) (lf 139104060407996)) (node (node (lf 10268876933) (lf 125357748158536) (lf 10268876933) (lf 10268876933)) (lf 3959873587) (lf 136903761928345) (lf 3227943)) (node (lf 8117414157133615939724) (lf 105016045559979) (lf 1892455) (lf 3375457)) (node (lf 99517145063587) (lf 140200551833759) (lf 16980484269) (lf 2031751))) (node (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 26941055131685) (lf 1712335) (lf 8523849793)) (node (node (lf 100615985504407) (lf 16913129596) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524820) (lf 16980353229) (lf 3244337)) (node (lf 14966579351) (lf 68723570860061) (lf 57731139051561) (lf 3211631)) (node (lf 8412526040113757855906) (lf 55530236715013) (lf 140203773485287) (lf 123155503644696)))) (node (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 48933166948361) (lf 8389566565)) (node (node (lf 5435957261) (lf 12482953274) (lf 5435957261) (lf 5435957261)) (lf 11879702695) (lf 1810629) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 139653412798566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 123710025212113) (lf 3547567)) (node (lf 1008894837821505688) (lf 139100905906333) (lf 9150634525732254580904) (lf 3539325))) (node (node (node (lf 40134925950981) (lf 138549740404776) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160359) (lf 12175328519692063703106) (lf 8389615723)) (node (node (lf 15944596496403) (lf 16912449600) (lf 15944596496403) (lf 15944596496403)) (lf 97318524526761) (lf 53332287348761) (lf 3473689)) (node (lf 51129505521677) (lf 136901614280873) (lf 107598678076773038304280644) (lf 3178833)) (node (lf 55528894275619) (lf 34638576148527) (lf 68726792233005) (lf 13422362631))) (node (node (node (lf 7379382255801213173892) (lf 100067638165556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 14832738501) (lf 8523800639)) (node (node (lf 12147990677) (lf 139651399532616) (lf 12147990677) (lf 12147990677)) (lf 3959840787) (lf 1810525) (lf 3457321)) (node (lf 2214846491) (lf 855787295844155546) (lf 108203214782563847118569510) (lf 3391845)) (node (lf 125906229436579) (lf 35738356260913) (lf 130307497500845) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292645) (lf 1712209) (lf 3195139)) (node (node (lf 18143619768341) (lf 15301640278) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680295) (lf 1826911) (lf 3473717)) (node (lf 53328528793625) (lf 35738221912093) (lf 16712016103) (lf 3342703)) (node (lf 1368103) (lf 125907840344261) (lf 15906709713) (lf 138548666662936))))) (node (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 15369543813) (lf 129757943038128)) (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (lf 8707655931444491223180) (lf 14027432137) (lf 3293443)) (node (node (lf 84628054252200188107194376) (lf 125359358771296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104703966975552176150) (lf 52232909938719) (lf 3473719)) (node (lf 53328528744465) (lf 68723570810909) (lf 128108608430249) (lf 3506547))) (node (node (node (lf 73735) (lf 102265856147496) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 128106595147973) (lf 8523800631)) (node (node (lf 10805715081) (lf 138550948364346) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 14564237461) (lf 3211535)) (node (lf 50031738724379) (lf 35737953542185) (lf 1013431976714764496) (lf 3342663)) (node (lf 2885984291) (lf 1135011022027194524) (lf 16040960235) (lf 11274616839))) (node (node (node (lf 79791760533807327459983364) (lf 11543248940) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 1679437) (lf 68727732019293)) (node (node (lf 29138736029701) (lf 15435874371) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 15101272217) (lf 3391773)) (node (lf 121506572230805) (lf 1116994424628740248) (lf 107598678076773038304034852) (lf 3490135)) (node (lf 55528894308389) (lf 96114251527134608856825886) (lf 139104127639781) (lf 1106006))) (node (node (node (lf 24740957921293) (lf 12080242740) (lf 24740957921293) (lf 24740957921293)) (lf 129205167055019) (lf 15906480269) (lf 17114710238)) (node (node (lf 30238650343447) (lf 15301640271) (lf 30238650343447) (lf 30238650343447)) (lf 93091568007182266614972436) (lf 12839366271999406604316) (lf 3375405)) (node (lf 10805829783) (lf 35738222026797) (lf 127558852591782) (lf 3359079)) (node (lf 125906229469349) (lf 96716463925156082222497824) (lf 13503584176538449985582) (lf 102264782405656)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10469629980) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100616656707747) (lf 98530627489893313900199942) (lf 1007735)) (node (node (lf 1302663) (lf 138550679928886) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 123709085524113) (lf 3449251)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 139652943691934) (lf 3391803)) (node (lf 123705863954589) (lf 139100906021045) (lf 136904835899593) (lf 3187075))) (node (node (node (lf 1122439) (lf 11274936360) (lf 1122439) (lf 1122439)) (lf 89464347826474012186542088) (lf 8560262142083443769540) (lf 136904835801273)) (node (node (lf 14027071633) (lf 647232) (lf 14027071633) (lf 14027071633)) (lf 35737416622125) (lf 12618104422856315822150) (lf 3326223)) (node (lf 10604478619) (lf 101717107974313) (lf 1013430876934635680) (lf 3490121)) (node (lf 11476983971) (lf 35738356244511) (lf 1941613) (lf 12080701492))) (node (node (node (lf 92919001325701) (lf 11543429164) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 7315497029) (lf 16980476124)) (node (node (lf 99516339658901) (lf 13893173320) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 136904298930377) (lf 3522847)) (node (lf 6936696433977169445004) (lf 34638576115739) (lf 127558718357668) (lf 3277151)) (node (lf 55528357404677) (lf 140200551866543) (lf 15906676941) (lf 15435874311))) (node (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430763) (lf 647239) (lf 140203706269886)) (node (node (lf 47832447049751) (lf 2031695) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447573) (lf 139103322218701) (lf 3522861)) (node (lf 12819095707) (lf 33539064504349) (lf 57731273498697) (lf 3539303)) (node (lf 125905692565637) (lf 1613893) (lf 17114718439) (lf 10201194520)))) (node (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 1646665) (lf 1007667)) (node (node (lf 1695919) (lf 109963645616186) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 1810649) (lf 3522821)) (node (node (lf 7969714099905612644488) (lf 139653278580836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 6510321745) (lf 3408193)) (node (lf 123705863938193) (lf 103915996946589) (lf 16712016041) (lf 3416479))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 8560262142083443769480) (lf 136904768684216)) (node (node (lf 1812111379) (lf 15301640256) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 12618104422856248573974) (lf 3375385)) (node (lf 15944730714125) (lf 136901614297257) (lf 7181492323) (lf 3260747)) (node (lf 55528088969251) (lf 69823350956087) (lf 68726792429645) (lf 12483354682))) (node (node (node (lf 110512261177481) (lf 16644407340) (lf 110512261177481) (lf 110512261177481)) (lf 10994736874783114616866) (lf 14027432133) (lf 139104060407996)) (node (node (lf 12147957909) (lf 126457259802696) (lf 12147957909) (lf 12147957909)) (lf 3691405347) (lf 1117015867454455960) (lf 3375401)) (node (lf 8117414155484147122316) (lf 105015911211163) (lf 108203214782563847118798918) (lf 3514795)) (node (lf 125905424130211) (lf 860289795624386718) (lf 15906480301) (lf 16912539772))) (node (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307651620) (lf 1695943) (lf 8523620417)) (node (node (lf 86871620378758) (lf 17046683727) (lf 86871620378758) (lf 86871620378758)) (lf 101167217803412) (lf 14832738461) (lf 3375413)) (node (lf 14966841503) (lf 35738221977645) (lf 15638257893) (lf 3244399)) (node (lf 8412490009117514285188) (lf 11953832472922519257092) (lf 140203773452463) (lf 125354526933016)))) (node (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 99135754527527676485877828) (lf 8389566517)) (node (node (lf 3288473609) (lf 123157785346106) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 1810581) (lf 3227913)) (node (node (lf 7969822190145161560200) (lf 16913465468) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 123710025179345) (lf 3178821)) (node (lf 1008894837821472912) (lf 851282596235411612) (lf 1925227) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 139649252048936) (lf 22541666230281) (lf 22541666230281)) (lf 97318121808009) (lf 1695949) (lf 8389615707)) (node (node (lf 29138736029715) (lf 17046683712) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 48934106505241) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 136901614280857) (lf 107598678076773038304280612) (lf 3244369)) (node (lf 29140078370853) (lf 34638576148511) (lf 13429720636300764741676) (lf 13422878792))) (node (node (node (lf 7379454313395251101828) (lf 102266661453876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 15906480325) (lf 8523735135)) (node (node (lf 12147925125) (lf 704591) (lf 12147925125) (lf 12147925125)) (lf 1482805) (lf 68725987057755) (lf 3506473)) (node (lf 2080595991) (lf 103366643761306) (lf 108203214782563297027211302) (lf 3424613)) (node (lf 99517413531813) (lf 4362592317) (lf 139104127393965) (lf 92369177608216))) (node (node (node (lf 918828892453707908) (lf 109963377180726) (lf 918828892453707908) (lf 918828892453707908)) (lf 103915460059301) (lf 53331750395977) (lf 3227907)) (node (node (lf 84626873552489231146975240) (lf 15435874390) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638307581975) (lf 53332690034775) (lf 3506485)) (node (lf 35736342732825) (lf 68723839311917) (lf 15638257865) (lf 3482023)) (node (lf 30239321546787) (lf 15369576645) (lf 130857723298000) (lf 139648178307096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ca492c31b10e5 0x249e31680eb097a 0x22494c1e50011 0x85c125492b835a) (w 0x754494492d8b02 0x65c0c780989253 0x1a943c786f0925f 0x1be2378c0850576)) (q (w 0x1a2c34449318f2e 0xb2430246898002 0x1a3c37d49338926 0x24de275864e926b) (w 0x10f433f878b0e69 0x22c1eb49398002 0xf341cf493b8112 0x199c2f58444927b))) (q (q (w 0x250627a8444927f 0xb9238dc6990e35 0x174c2224943859a 0x251e3bf8760928b) (w 0x1a0433f49498dfa 0x1a9a340c0010cff 0x4042867d0f22 0x25362cb86329297)) (q (w 0xb2412680ab0c0d 0x1e7c381494f8b1a 0xc0c4a9c71512a3 0xc84159820707ce) (w 0x1e7c3b349558c56 0x18ca4abc75b0ecf 0xccc3194959867a 0x2576249852a92b7)))) (q (q (q (w 0xce44afc4cd0c69 0x1e563cb879492c3 0x9c24b1c4e90889 0x9c61458289035a) (w 0x25624b2c2cf05c9 0x219441689678b2e 0x25ae49a879892d3 0x257a4b6c1c705c5)) (q (w 0x14c125496f867e 0x17442a649718592 0xc1407588d092e7 0x25de34d870312eb) (w 0x25e62e881ed0a99 0x25ee33c84c511a5 0x25a6190831b12d1 0x1a3634687830c35))) (q (q (w 0xb8a3c1c58912e5 0x25fe1c2897d839a 0x1aba4c0c1bf05c5 0xa2a345c0850d16) (w 0x2ac12346af80ea 0x26161c682f89307 0x1a724c3c0dd05f1 0x21402486a50f1e)) (q (w 0x1a6c3c0861a8093 0x1e060cc80988d3b 0x1ae24c4c0d705ed 0x1c0237cc6f90f2e) (w 0x7c400447018d32 0x1764222498b83ba 0x1d0e3c68742931b 0x1c524c7c4f90cad))))) (q (q (q (q (w 0x171c4c6497792ee 0x2646176854c931b 0x264e34d87410961 0xd4a4cac49d0aa1) (w 0x16442a641218242 0x1c2e34c870a932f 0x1582250c4a10aa1 0x133431b49998b4e)) (q (w 0x236c30e88d49337 0x194a4cec39903da 0x236c406899f89f2 0x25024d0c37f06fa) (w 0x268e32886530b96 0x23544d2c5890c61 0xc124d3c8db0c3a 0x25ec4d349a992a6))) (q (q (w 0x153a4bdc39911b6 0x187446a89ab8932 0xeac4d483e6935b 0x26b446d838f112e) (w 0x182431788d101d6 0xcfc3f683630c1a 0x18244bb83e69353 0x269a4bbc2b30c1a)) (q (w 0x25dc1d58897071e 0x1fb441682b31352 0xd8c17b833f067a 0x1fb24d4c97b1096) (w 0x1a6c4af870312ea 0x225c1d583e70e2a 0xacc30e88db071e 0x262c176882d11aa)))) (q (q (q (w 0x18243df89a91252 0x25ec42583630c1a 0x5fc4af87ec8d37 0x187446d839b101a) (w 0x1efc4c582ed11aa 0xe6c26289a692eb 0x5fc0c4880d11a6 0x25d417b833f0fda)) (q (w 0x3da34dc9690d36 0x25a6188831502e6 0x237407b81750cd5 0xf9c1d483b10626) (w 0x8b436d868f0e32 0xe3c44b896903fa 0xcb430e82b311b6 0x1fb441688d51096))) (q (q (w 0x262c4ce89750ada 0x18cc4af81b31252 0x1a6c43f833305ee 0x1a6e45683630f7e) (w 0x10f435387910e65 0x1e7c35b4975810a 0x18d2381c1010e06 0x1a6e34d82ef0936)) (q (w 0xbd24bdc2b31095 0x267634d86350936 0x4ba4d4c4a50ca5 0x194c4d349ad82e2) (w 0x23524d3c49f0d36 0x26a446d861d0a9e 0xbc44d3862f094e 0x1b5a178c99d0d36)))))) (q (q (q (q (q (w 0x262c17c49a792a2 0xeac1ac8896935f 0x26840bf89770752 0x13e442585a9101a) (w 0x194c4d186511282 0x262c46a861d11b6 0x1a6c3df88cf05f2 0xcfc3f688ad0632)) (q (w 0xccc43f833d105a 0x2552178c2f1133a 0x1e3c359469b8756 0x25de19986348d67) (w 0x20ea32fc65f0aad 0x12aa4cec33f0676 0x1edc00449a181ae 0x1d7e3c6875e9347))) (q (q (w 0x1eec00449b18dd6 0x26d6246852e9367 0xffc2a549b78996 0x26ee1a088ba9373) (w 0x26f61a0833b10e5 0x18ea4dfc48d086d 0xcf44e0c4c90b36 0x271626a863a9387)) (q (w 0x1b8a4e3c3ff0a9d 0xde41f346e38f22 0x1eae3d580089393 0x272417089310e2d) (w 0x176c32849c986f2 0x27363d780089397 0x224e7c2c5108d 0x166c4e249d18faa)))) (q (q (q (w 0x1ba63cb86e88b37 0x1112361c7910d85 0x175432849c58b4e 0x27562e2844493a7) (w 0x7e24ebc1d505e5 0x2766126824b0356 0x1bb23aec7970eb9 0x1a4c37e46ed8efe)) (q (w 0x27760b4809893b7 0x25242a149df853e 0x278e264863693c3 0x223cdc77f0f35) (w 0xb0404c49e58356 0x27a61d583e693cf 0x19a24f5c92905ed 0x132431849ed8bde))) (q (q (w 0x27c61cc82f293df 0x27ce22f845d0c9d 0x66a4fac3d50625 0x27de293852f02d6) (w 0xe6432cc5d50cb1 0xffc2e6855293f3 0x1b1e3cb86c693f7 0x15324fec1d913e1)) (q (w 0x76417c49ff8bb6 0x280e2e184449403 0x281616281e30499 0x281e1bb837b10b1) (w 0x262504c39506b5 0xd944224a0b8426 0x174c5014a0d86ee 0x284627c864f141f))))) (q (q (q (q (w 0x27aa242c4850a5d 0xe6c3294a1381ba 0x194a50bc4f3142b 0x16543184a1989e6) (w 0x166a50ec4d51437 0xf34189459b8682 0x28861ca8652943f 0x19b447c4a2389f2)) (q (w 0x289612f835e8cdb 0x22fa513c1d30485 0x173445b4a298782 0xf3c1e880989457) (w 0x27a61b289e8945b 0x1112517c367114d 0x1b22518c5cb0bbe 0x16bc32746958d2a))) (q (q (w 0x28ce1e483588d93 0x28d616a83ab06a5 0x27fa399c7330879 0x19e441a49ff83c6) (w 0x28ce12d8a32946f 0x28e609683cb06b5 0x274a519ca330132 0xf041824a3b86c6)) (q (w 0xb043024a3d8c4e 0x71c4894a3f8be6 0x25241714a4190e6 0x16842d1853c9487) (w 0x67404481a08b47 0xb3c1b282e2833b 0x2916249852c8343 0x152a523c4910131)))) (q (q (q (w 0x17a42b04a498b82 0x17ac2e185fe9497 0x293e2e6864e949b 0x29462f784110ac1) (w 0x294e0f484070a9d 0x26252ac57b138d 0x1c4a52bc16b015a 0xb8a389c6ab0ef2)) (q (w 0x7ea52cc61f070a 0x1d02002c1f5000a 0x131425541f58f3e 0x162431941fb89d6) (w 0x81c2b9822e8e83 0x15c4103822c94b7 0xa4015830694bb 0x21542c2882094bf))) (q (q (w 0x151c29881cd038e 0xc0a530c56d0a7a 0x1e02531c62b040e 0x102c2b547818322) (w 0x192c30a853e8817 0x1a4c3cc87610c2b 0x1a3e37d86fd0d1e 0x4c235fc7570d7d)) (q (w 0xef418146fb82da 0x1f41454a658406 0x10f4342873694cf 0x70411946858e96) (w 0x1cde20185508383 0x18d23a5c5990c0d 0x29ae19c8a6989a6 0x18c2536c045020d))))))) (q (q (q (q (q (q (w 0x6045364a6f8b1e 0x29c63ae86d894db 0x29ce36e877f0d79 0x93c1a84a75820e) (w 0x1cd639a843c94ef 0x81c53189a70461 0x154253cc2d50756 0x1e3436d4a7b88c2)) (q (w 0x1a4e34986dc8db7 0x4c22c1c5830c61 0xfbc2104a7d82e2 0x2a0606b82f494ff) (w 0x41a541c34112bd 0xcac1708a858df2 0x212543c2cf038e 0xca445f46a78d4e))) (q (q (w 0x1a6634c86c09513 0x29b235dc78d0d75 0x1e6c3b046c18982 0x1e6e206855a8ec3) (w 0x29b6075862d0609 0x1b724b4c20f12d1 0xca417546dd93b6 0x2a2e0fe831493b7)) (q (w 0xb9a4b2c37112c9 0x2a3e0e38a8d859a 0x38e07380e31295 0x18e2548c2cd14b1) (w 0x29b2549c595099e 0xeac16a83e712a6 0x1d8429f49538646 0x187430b86190c96)))) (q (q (q (w 0xc4c15389dc952b 0x120421149dd862a 0x13b426184aa952f 0xc4c11d83169533) (w 0x2a6e16683068477 0x2a76167836505c9 0x41c54fc6f905c9 0x2974538853e9543)) (q (w 0xc4a551c5310ae2 0x7f418b4aa58666 0x16542678630954f 0x2aae1c582f89553) (w 0x3fa556c5a70c09 0x10f2557c2e50df2 0x314550473b8e76 0x2ace1bd88be9563))) (q (q (w 0x1b5a31dc5970c75 0x18b44824ab58ece 0x43c02d4ab79122 0x193a087c0a70022) (w 0x7d43944ab98ba6 0x2af620f84af1577 0x1a7a55fc5ef0ac1 0x384259469f8f16)) (q (w 0x1c8e3c587229583 0x19ee3c7867b0001 0xba2561c4ff095d 0x92a562c2cf06e2) (w 0x6c2563c2c900ae 0x16ac1364ac984be 0x2b363db80989597 0x158a567c58b0a95))))) (q (q (q (q (w 0x181210ac2150bee 0x2ca568c47b08ea 0xf5404c4ad380a6 0xb344c04ad587a6) (w 0xcc23b8a5095af 0x17bc2bb8563157e 0x7340df883694a3 0x181c23189c495b3)) (q (w 0x3d450549c58c0a 0x15a2505c3130622 0x8b256dc47b08ee 0x17143014add8dba) (w 0x1812570c5eb15bf 0x180a571c57f0bde 0x140444e4ae58bae 0x298a573c89f1152))) (q (q (w 0x71c4294ae9859a 0x2bb60d9824695d7 0x212355c7790d55 0xc0a1e3c3c70e26) (w 0x11d4296471383fa 0x17d43344aef88f2 0x1a943c786d095e3 0x17bc30046d1810a)) (q (w 0x2bd6249860295e7 0x180a57bc0a90045 0x1fda57cc45908c6 0x19a257dc7df038e) (w 0x98c1ac4afd8bd6 0x2b32580c39115ff 0xcc18b4acd9136 0x5c03f4b038062)))) (q (q (q (w 0x14c569811f08ca 0x433f86c480ff 0x97c1ac44658256 0x2c160fe83068cff) (w 0xafe16382bf0131 0x1c324efc0ad13bd 0xd4c37b870d8f3e 0x2c1e2f185588f3f)) (q (w 0x2584c04d0485 0x3ac44e467d8cfa 0x1aae35580849617 0x1562586c0eb0961) (w 0x123c04c4b0f8a62 0x2c4e0a3812e9623 0x2b2a087c02f021d 0xbc0304acb854a))) (q (q (w 0x143623c850c80c3 0x89a287c4790a1d 0xcc11042278066 0x88e01982228443) (w 0x3e2112c0330449 0xc407b40f98062 0x125623a849481ef 0x172031c02f00c5)) (q (w 0xbc02d405d805e 0x17e017805e80b7 0x3c252bc47914ad 0xa407940f18052) (w 0x120e236848281e7 0x11a207c02d081d 0xfa41fb4047804e 0xfe61f483f887ef)))))) (q (q (q (q (q (w 0x179a284c4710a11 0xac10645e788e6 0x28162c68a04841b 0x259251ec2d51479) (w 0x166456349658c3e 0x2b1630f8ac4958f 0x27a24bfc61d12fd 0x9c02449e98636)) (q (w 0x1a6e1b3869a8093 0x1a3a530c62114c1 0xc8453c468f8c3a 0x38e01480e294f3) (w 0x282a4e2cad11389 0x1a0c0004a0b866a 0x634380008d07 0x3a343c691001d))) (q (q (w 0x1aa4042400f8d2e 0x1a5e35280848d23 0x58a042c6ad0109 0x1b2c0b146a58d9a) (w 0x58e36781628d53 0x10f20d4c6d30351 0x1e1430d443d8e72 0x1b2e3c4861a8d5b)) (q (w 0x1cb230dc7870c35 0x1dfc3b546cd8efe 0x1a1e3bf86868d9f 0x1d1a369c7570e5d) (w 0x1d5c352472d8eae 0x1c3e3cb870e8d4b 0x1bba356c78d0d59 0x1c7437046ef8e3a)))) (q (q (q (w 0x3e38e800e8dc3 0x6a20b1c71d02c5 0x1e3c39241a98e3a 0x1c963c787728e3b) (w 0x1a8a34bc78f0d2d 0x1e4439046a38f22 0x19f63c8867c8e43 0x1b52397c7910e65)) (q (w 0x1de434146d58f16 0x63a880008d07 0x10f2042c7510109 0xfac207443d8ea2) (w 0x11dc20943eb88de 0x104623b8410881f 0x1112209c4770829 0x1efc00444158f86))) (q (q (w 0x1ce63d480088e67 0x223a3c7db0011 0x1e9400447518f9a 0x1dae3e880088eaf) (w 0x223b9c7c70011 0x1f5c00447798f46 0x1e163e580088eff 0x28ca34dc2d50d35)) (q (w 0x98c22247878722 0x275414447899162 0x1e3616683028f17 0xd623c7c2cd0609) (w 0xb4c3404791879a 0xf341b0479785a2 0x1f0e49887048f4b 0x2756166878f05ca))))) (q (q (q (q (w 0x1aba519c5f50b59 0x124c30346af8722 0x2c5e249852e962b 0x252a58cc16d01f1) (w 0xc0a58dc82f1056 0x70c1194b1d8c4e 0x2c862be8630963f 0x2c8e19083230fbd)) (q (w 0x12ca592c5af0a7d 0x298a593c7090e5a 0x15f43194b2992a2 0x55609881549657) (w 0xbca596c6cd0d79 0x3644e84b2f83b2 0x2cce37087309663 0x9ea59ac84d1289))) (q (q (w 0x156a59bc2b500ce 0x81c2b88b398a62 0xfbc2a14b3b8c56 0x2cfe19982f2967b) (w 0x88a5a0c5790a99 0x2d0e18a82a70356 0x12c45a2c1f50d6d 0x2d264418444968f)) (q (w 0x2d2e0c4817f1029 0xc545a6c17301ed 0x3840814b4f8622 0x7f417b83150176) (w 0x2d4611982310366 0x11125a9c1c30a7d 0x1d942a14b5590d2 0x150c3ae872a96af)))) (q (q (q (w 0x14fa5adc42116b3 0x1a425aec5310ae2 0x1bf25afc3b90776 0x1b741194b618d9e) (w 0x2bae0df8aea96c7 0x11125b2c56b11d9 0x38418b4b679162 0x4c40a84b6983fa)) (q (w 0x2db62f1866896d7 0x18944804b6f8752 0x9c603c827096e3 0x29ba1fec3fd159d) (w 0x176c32b4a6f899e 0x2b3e41884448bb7 0x200a1f6c3ed0d39 0x202a5b9c3990736))) (q (q (w 0x9c0824b758736 0x6140834b778052 0x6dc29f4b79807e 0xf141e186a696f7) (w 0x2df61d48668878b 0x25125bfc5cb16a9 0x1224295494591d2 0x2e0e2e98b669703)) (q (w 0x251215ac2b50465 0x23d422249458b9a 0x2e1e1df8304970b 0x8c25c4c299060d) (w 0x6941184b8b96d2 0x72411941a58466 0x2e2c0824b8d8072 0x2e3e0c286909717)))))))) (q (q (q (q (q (q (q (w 0x12ca01cc0390381 0x174c56741c183ea 0x2dee29a8b7a9723 0x1eaa52fca5f0f61) (w 0x2e4e0f881ed03ba 0x19c2273c68509cd 0x10f43b846718b56 0xb54531443d8b7e)) (q (w 0xdac1b888608b7f 0x1dc610e85628d0b 0x1b8c3534b958afe 0x2e5e2f586668dc7) (w 0x2e1e16a80e7170d 0x8b2532c2d514c9 0x2d4a14ac29b052a 0xef43484b998a66))) (q (q (w 0x7644d94b9b877e 0xccc59f82f5003a 0xc94196887a973b 0x2e761cb8b9c973f) (w 0x1c225d0c33305ed 0x2c9c1834ba38e5a 0x1234267852e974b 0x2ea61548220974f)) (q (w 0x152a5d5c5b916a5 0x15cc206842107de 0x7ac0ec89a2975b 0xdfc42f884505e6) (w 0x8c25d7c36306f6 0x2aec2114bb1840e 0xf3457e4bb3895e 0xb1c2458ae4976b)))) (q (q (q (w 0x1db439684ae95cb 0x18ac103855b176f 0x298c5d184ae9773 0x18ac2b98bb90c32) (w 0x1b5c3068b289747 0x2ca60e18a5d1546 0x2ee616b82d90cf9 0x2eee07480e51295)) (q (w 0x141e39a85070d21 0x2e625dec2690361 0x142c5884b998b66 0x14ba588c5290a5e) (w 0x1c1a5dfc4e90912 0x298c2ae8bc18d9e 0x123421c4bc3840e 0x2d0e5a18aa4978b))) (q (q (w 0x18c42be8595081d 0x279e16489e6881f 0x2f1e15081af04d9 0x2f265aa8327159d) (w 0xa9c5e5c2a90cd1 0x202c5ce8846979b 0x224c1ba868506e6 0x2e761b58bae86eb)) (q (w 0x2ebe1bd836b10bd 0x2c325e7c6ad0f31 0x2b9e304889d15ce 0x1942586c4eb0ca5) (w 0x7744d14bd18b9a 0x13ac5274bd383e2 0x1936326855097ab 0x7f410385671145))))) (q (q (q (q (w 0x41435b8951060e 0xcf43178827008a 0xbdc25c860d0c12 0x104444b83230312) (w 0x227407584c90f6e 0x2e8443c84cd0fce 0x2f5e44988a517a6 0x19345ecc679114d)) (q (w 0x2f5c17c88930956 0x19c40d8464d97a6 0x12c41d481fd09fa 0x7d4536830715ce) (w 0x3ac08286b712a2 0x182444d889d088a 0xc645d088790c1a 0x130420188930312))) (q (q (w 0x19341ff8897008a 0xcfc3f3833d104e 0x22945e9889f05ee 0x227c32684071346) (w 0x81c2068ba48c9b 0x2d02338c60d0c12 0x19c445185791332 0x104422280eb097e)) (q (w 0xffc2018897113a 0xc645d088791136 0xcfc3f3833d104e 0x22943db8bd305ee) (w 0xe942e484449333 0x12ac27684e90aa2 0x131417c899903f6 0x229444d8bd30c9a)))) (q (q (q (w 0x266644d898c8c9b 0x2d060ed81ef0011 0x187c453839f0ca1 0x13e43db8b4110be) (w 0x193c42f861f114e 0x187c45389990aa2 0x193a5a0c64d10be 0x187c4538999093a)) (q (w 0x19365a0864d10be 0xd8c1cc89551089 0x2c842e188a30ca2 0x7544d149558c1a) (w 0x125c31a499983ca 0xea455288789683 0x4141f380e101d6 0x1b7c36d86bf0e32))) (q (q (w 0x15d40228ba58466 0x60c3f38897065a 0x227c25c84cd0992 0x18d25e9c1fb0956) (w 0xacc5a08bd30932 0x21144048999104e 0x6cc1b183990736 0x224c44e82f705ea)) (q (w 0x217c452861d114e 0x266632688a10c42 0x29ce1198a730209 0x280a5a0c575008a) (w 0x2f4c3278bd793e6 0x20241b1889d1136 0x211415981c30736 0x187445388930732)))))) (q (q (q (q (q (w 0x22944cc833d104e 0x1934450862110be 0x1142ca889697a7 0x18c425e856d14e6) (w 0x2f4c2758497113e 0x20240e182b302fe 0x224c1cc839b108a 0x209c18c861d114e)) (q (w 0xccc43c80eb067a 0x266419f87e7113a 0x1934450862110be 0x169c3284bd3914a) (w 0xea41db88a90cd2 0x12aa4aac18912aa 0x255422284f507f6 0x229c449889b0992))) (q (q (w 0x209c19988790c3a 0x266419f87e7067a 0x1934450862110be 0x2b9a4aacbd3114a) (w 0x1adc0fa857d157e 0x19c402288a3020a 0x12f44aa88970822 0x224c3db85110312)) (q (w 0x3ac19e88270632 0x1f9c44e833310f2 0x217c4528999067e 0x19c632688a10c42) (w 0x2f4c3388b0d113d 0x1934450861d114e 0x19c638c83e68c9b 0x1db24aac33f14d1)))) (q (q (q (w 0x10345d149998e5a 0x268e0eb89a295cf 0x18c25d1c1810201 0x268c326854f094e) (w 0x226c4a044a794a6 0x268e5a284b29283 0x18dc5e9c49b0c99 0x2284310885f067a)) (q (w 0x25a2253c597094e 0x129c4524637865e 0x2f4e5e98630894f 0x2f6e2588b450201) (w 0x18c25e9cbd31149 0x283c3284bdd899a 0x12fc53a4bdf9136 0x5fc159889d0466))) (q (q (w 0x211444981c3065a 0x1f9c0228bdf0732 0x217c06e80d71012 0x165445088970c42) (w 0x209c32680bb0b12 0x129e5e9856d094e 0x194432985cb1281 0x29d626286348c9b)) (q (w 0x229c30e85891141 0x129e4528bd3094e 0xb8a5e9c69d0ded 0x81c16683030f86) (w 0xcfc413885f038e 0x2f8618c84a70682 0x14ba5f1c16b0a1d 0x117c22d81fb0296))))) (q (q (q (q (w 0x226c501414b89d6 0x24dc1cf814b126e 0x24dc44d8a310c5e 0xbbc5eb81fa8297) (w 0x24dc329889b0296 0x2ca20a5ca7509d6 0x13143184a038566 0x159a0a5c14b17af)) (q (w 0x2edc2ab4be583fa 0x2fa62f1866697cf 0x25b25f5c4c90b05 0x13f4333496d859a) (w 0xd8c3268a0c97db 0x5dc2864bef9126 0x2fce3338bf18cd2 0x4025fac40d0aad))) (q (q (w 0xe7440480c5153e 0x62425380eb0c9a 0x2fbc449814b113e 0x257c3f3464d859a) (w 0x1d9c5838668953f 0xea41db86f71152 0x22842988be112da 0x18ac10386310b12)) (q (w 0x209c42f88790ae6 0xc641a0833f0672 0xd8c2668893094e 0x2c82583c95f17be) (w 0x2c1e58388a3099a 0x2c1e5838a1d112d 0x16242e6899117a1 0x18c424b864e9323)))) (q (q (q (w 0x2f865e683d697a3 0x2f4644d8a0f17a1 0xacc0e18b0b14e5 0x1145ef8399108a) (w 0x15b42ca88970982 0x2c1c3f3818917a2 0xc64449814b113e 0xd0c4c888a110f2)) (q (w 0x2d724c8c827160e 0x22842d78a73838e 0x227a585ca4f0c9e 0x2d76449814b0cee) (w 0x152a585c4a71615 0x2fbe2e68bd18932 0x19a418584110ac9 0x2fca5fbc57d0bde))) (q (q (w 0x1d9c2ab4bf98296 0x2c2c450875b0a62 0x178c2f58941149e 0x2274314840d17f2) (w 0x2fdc45189418ae6 0x217c41387b7082e 0x2d7445489910666 0x2c2e2ca89ee9323)) (q (w 0x26464c88bf7912e 0x19345ef8a11073d 0x2c1c3f3889b097a 0x217c18c814b113e) (w 0x264419b8879067a 0x2504454464d913a 0x15f441388a316ba 0x225c3268633129a))))))) (q (q (q (q (q (q (w 0x250632686350992 0x2e924c8c3a907cd 0x11415988a10386 0x209c2b68589112e) (w 0x18d44b386330992 0x227c44e84bd0312 0xcb44a688269423 0xe64508884496bb)) (q (w 0x2f7c4a0836310be 0x1f9c3268b5d0296 0x12c20a5c893160e 0x27c2326c0eb097a) (w 0x1c0c3c7494183be 0x26664cc84b48e07 0xbe24f8c5ef0ad5 0x87418b4a118366))) (q (q (w 0x2ebc1998b9c960f 0x2e762c4854e96bb 0x268a5d2c9a30209 0x16842f34bdf8c52) (w 0x2fee0e0872897f3 0x1725fec93113b5 0x15a202ec553002a 0x164431945698b0a)) (q (w 0x224a600c33717ff 0x300e0a588a716ba 0x19f43cb80bf05c9 0x1112602c6a70d22) (w 0x226c2628bbf15fa 0xb8c0638796980f 0x52c5ec4c0993b6 0xcdc4a64bd99126)))) (q (q (q (w 0x13145ec889e9817 0x276a607c631181b 0x3140bf8c11950a 0xca46084c138652) (w 0x80415c8bba9823 0x156c0828233052a 0x1d9c35f86930aae 0x18a437b86ff0dfa)) (q (w 0x12ac27b893e982b 0x108425783ef09fa 0x24fe44d86d30e5a 0x14fc2d082950bcd) (w 0x1db436f87630aae 0xb8c3cb8777127e 0x304405d80c7182a 0xca43da88951132))) (q (q (w 0x18a420685310cb6 0x71c25f8c131012 0x2b5249fc4a7008a 0x227c60384ed162e) (w 0x304c404893f0312 0x129c44d87b7097e 0x225c02288931806 0x15b44b087e71616)) (q (w 0x22840e3857d1146 0x18bc44e8c0f0b12 0x1ede19b8827181e 0x18d2603c4bf0209) (w 0x24fc4504c0d981a 0x15b431788971146 0x303c585857d0b12 0x25843f388931806))))) (q (q (q (q (w 0x1edc0bc8337104e 0x22a23dbc89d181a 0x229c44987b70cea 0x103425947b78296) (w 0x217c1998c0c927f 0x13fc4ba47b78f6e 0x5d407c44ff8a06 0x303659088a29807)) (q (w 0x303e25385430a62 0x3046298857d1145 0x304429f86470d39 0x129c318889d0c5a) (w 0x1edc43c814b114e 0x296c20c855a8c8f 0x3034608c62b040e 0x303c323868f0a76))) (q (q (w 0x1d9c3498947099a 0x71c4b686f70dfa 0x52c45384a70aea 0x129e3db8879059a) (w 0x129c450858917b9 0x52c4538baf10be 0xc643f38893067e 0xd045ff44a7953e)) (q (w 0x209c54187e68a77 0x34425544a7894e 0x129e2538bf68c8f 0x38c3538bb9060d) (w 0x8c40e481b70572 0xc9438586e1045e 0x261a54fc3b50766 0x269c1844987872e)))) (q (q (q (w 0x27145d34baf8462 0x5402d80a70152 0x133c246842f086e 0x1c2c54f8308802b) (w 0x3ac206855b0ede 0x18ac1038531113a 0x15f402288a11146 0x18c444b856d0b12)) (q (w 0x225444c84c51616 0x1edc43c83250f6a 0x229c33c889f094e 0x15f455f414b8296) (w 0xc1c30c855a894f 0x1d243a2870b0d9e 0x10343dac4b30c56 0x1ede31580eb097e))) (q (q (w 0x252a0a5c14b1125 0x12d244ac20303fe 0x2d1c0824897881a 0x18c244cc17d0a06) (w 0x52c413889d8b2e 0x52e5ec889f098a 0x1802413c4bd0209 0x103425748a1858a)) (q (w 0x199c0bb86689297 0x15dc55f4b478bde 0x2fde2e1865097b3 0x291e5718b47148d) (w 0x299a5ffc5d11371 0x174c32b4c0d858a 0x25e260ac4fb181f 0x71c2a349798aee)))))) (q (q (q (q (q (w 0x30662bb854a982f 0x1bca60dc1bd0d01 0x3041724c1d8cfa 0x30862ea8936983f) (w 0x308e08f81670235 0xfda612c5ef0ac5 0xc52613c67b0e3e 0x104455f4c29842e)) (q (w 0xb4c05f82e69857 0x130c4da42e7838e 0x29ee2338a7a936b 0x30b615182a70361) (w 0x30be02284c1020d 0x2632507c8f1141d 0x1e7c52c498d91e2 0x223cfc2cf0c82))) (q (q (w 0x20442224c318042 0xb8c30b864a9023 0x30ce30f89310f2a 0x30d61c383791179) (w 0x30de193831d10f5 0x30dc414831b1049 0xc9c19587e89873 0x20a419487de9877)) (q (w 0x27413d4c3b9876 0x464008811c813b 0x5b60b680f6987b 0x30fe0c4832d185d) (w 0x199a620c0570499 0x21da621c47b08f2 0x17cc3344a899512 0x187c30e886e988b)))) (q (q (q (w 0x312656587a4988f 0xd82625c1e90499 0x7841264c4d8b56 0x22627c2c3009a) (w 0xcc18a4c5181be 0x14343334c538062 0x3ac4cc855698ab 0x2fb262bc62b081a)) (q (w 0x1cb430d4bed8bc6 0x19a262cc4b30c37 0x255c2ab4c5b879a 0x12d4289864a98bb) (w 0x1d6c3af81f50f32 0x317e18c894c8a27 0x318618a81730621 0x318e1f883f51271))) (q (q (w 0x1e6e2b785310f35 0x223259cc56f1671 0x1952632c873063e 0xf24188465589f6) (w 0xd42084c678426 0x1d62634c5670823 0x13d45aa47598e02 0x2c260f08b0898d7)) (q (w 0x2742636c0db13a1 0xbaa637c1d703d2 0x2402170c2e10c1a 0x51409742eb8976) (w 0xa041ad80b308d2 0x84009827f04fa 0x15bc29f414580e6 0x131447d427d8a62))))) (q (q (q (q (w 0x183647c84448503 0x103425f89a30201 0x31c62b987b69347 0x18841fa81d10a85) (w 0x31c61038c7098e7 0x29723b0c7610c95 0x12f45d14c758dba 0x172c3284ba381d6)) (q (w 0xd941d589d498ef 0x31ee3e18a6c98f3 0x17a63ec5b30bcd 0x31440f4c7f814e) (w 0x308e61180f89903 0x108c596cb2d0209 0xbda240c481030e 0x1b841164c8383ca))) (q (q (w 0x2cce5998422990b 0x2e6a36ec6dd05c5 0x1c2c3654c878d02 0x32260d782228d97) (w 0x2292645c4d11789 0xd420948a58296 0x323647884448827 0x3062647c84d0889)) (q (w 0x175459a4c198b9a 0xff62e783fc966b 0x2c221bacb5d06e9 0xc946384b098586) (w 0x2de61968b7896bb 0x2eaa547c31d151d 0xd42074bab8c3a 0x562ca8014881f)))) (q (q (q (w 0x30324b6c62112d9 0x1c4b44c0d8bae 0xb9e19582e692d3 0x2c6a4eecc5313b9) (w 0xde46094b1b8f4e 0x309e1f48c269827 0x31e2638c6290381 0x2bbc5884c798636)) (q (w 0x141e23885069623 0x2eea5e1c62b1785 0x18b43264bbb8052 0x225601588948c9b) (w 0x1c0a27fc47109fd 0x12fc62b4703863e 0x318e1f48c6298af 0x3042240c4c10901))) (q (q (w 0x18b43da4c118ae6 0x268e31489a28f6b 0x324601980350ac9 0x25b2547c621151d) (w 0x1884173496d863a 0x29ce3108a7285cf 0x120231bc0070c6d 0xc8457344818082)) (q (w 0x18d42cb834295cf 0xd0431d4c938c62 0x16b264bc4d3192b 0x326613185c50bd2) (w 0x326e2eb85c51709 0x72415c82b101c5 0xc2452d823105ae 0x11438586e114c6))))))))) (q (q (q (q (q (q (q (q (w 0x156a64ec2070c56 0x18ac1038a8f16c2 0xd6a64fc5710a62 0x30442a14ca18722) (w 0x1d7434986cf1823 0x81c18387050e0e 0x188429882cd0c56 0x3272651c31d038e)) (q (w 0x81c3158045153e 0x2c7e2ba8b1e953f 0x19aa564c1d31591 0x1b6c3384c9d8752) (w 0x329e261852e994b 0x1b440c54ca989da 0x173c2e08b848317 0x7140da86808da3))) (q (q (w 0x7162ca89e2836b 0x278e1bd861f1811 0x30262e985c31691 0x192a655c5a906b1) (w 0x190430f8ac512d6 0x2b162e0854c92d7 0xe142dc81cd12d5 0x32b62f58c5492d7)) (q (w 0x21fa657c1f105f1 0x2143bd4cb1808a 0x32ce03d828a810b 0x32d62e085eb0c05) (w 0xdce1b981cd0f3d 0x158a3cfc1ed130d 0x116c3004cb78afa 0x115c255445b8c0a)))) (q (q (q (w 0x32606487969973 0x2c7265dc4f51691 0x10c54b4b1d8782 0x19442318652952f) (w 0x32fe26a8410997b 0x1112660c94905c1 0x7644c34cc38bba 0xa242eb878a998b)) (q (w 0xaac14285ac998f 0x5bc3c383db185a 0x1d42228a2d06be 0x97c003839100fa) (w 0x97c1c88cc680fb 0xb34536407d80fa 0x330a664c87b050b 0xe441af4cc38b92))) (q (q (w 0x30fc3ff4ccb84be 0xafa61fc8dd107e 0x1c03e8ccb02de 0x76c2ee873680fb) (w 0xe4403e867e8e6f 0x47c1868b1880fb 0xa7c04c80a9022e 0x18d2186c16f13be)) (q (w 0x13dc2344b198632 0x2b261088ac89997 0x2ba2666c37b10f5 0xc9c1db8a5d134e) (w 0x18643088302999f 0x334e054805a99a3 0x30dc430832110b9 0x3356312886a986f))))) (q (q (q (q (w 0x3da66bc6f90201 0x87458383110216 0xc2430983008217 0x24440e388708603) (w 0x269e4d38a5c8613 0x1042583caa30fc9 0xc6c1714cd9899e 0x75c4cb4cdb859a)) (q (w 0x11e433388f8932f 0x13242174cdd88f6 0x71c5218a7299bf 0x11ec2cb86049487) (w 0x25240d04ce188ea 0x1582671c1c714e6 0x3372672c47b08ee 0x23d4673c8b10cea))) (q (q (w 0x2b5e18e8ad691eb 0x33a615981bf04ed 0x33a256dc58115b5 0x22c44348a731362) (w 0x23924d8c363071e 0x3374329867709d6 0x11ec5b289b11162 0x165c47849b188ee)) (q (w 0x302c66d888296cb 0x9dc37588f1126a 0xe3c4348621039a 0x1bae12785af06c6) (w 0x23941ad8a19025d 0x302c32d867707b6 0x22c404b809519ba 0x22c415686eb11e2)))) (q (q (q (w 0x26c44188b6515a2 0x2cd44a2826f178e 0x110c12788f50baa 0xf6a375c5af012e) (w 0x25466e8c0b0cb6 0x302c47849b1812e 0x15b466f88ce95a3 0x14fc13e88f107de)) (q (w 0x336c37e89470a8a 0x18840e68ad11106 0xd8c1c788b110d2 0x14c42d7847708ea) (w 0x336c1db8c7a88ef 0x317c3f888e1059a 0x302c2cd83771106 0x23c446788b119ba))) (q (q (w 0x166e0e686210ade 0x2b4666d8ad11105 0x26c61ac89b111e1 0x26c2589cb1305e9) (w 0x1c04568447788ee 0x7342cd853f0eca 0x166e1b385310c42 0x23c24d8c17f12a5)) (q (w 0x16bc2cd886912ce 0x226c4588adb11da 0x1bac221894508ee 0x213447a8adb11da) (w 0x253411c860488ef 0x11dc2cb847508f6 0x23c223bc83111e2 0x20c423b82c519c2)))))) (q (q (q (q (q (w 0x166e6738c9a88ef 0x8ba44dc31d15d1 0x166a47ac1c7063a 0xb2c302459b8baa) (w 0x25c046847508f6 0x19b2568c229011b 0xc8459483a9076e 0x213423c847b1162)) (q (w 0xacc45844799106 0x15f4476884d08f2 0x190c167869c88f3 0xd841ca812e8cdb) (w 0x2bba56dc09506b2 0x5e447287f109a6 0x8cc1f38677008a 0x22c415983771792))) (q (q (w 0x19b44528adb0752 0x1d6c3b2871b0dc2 0x10fc434862114e6 0x14c40e182290886) (w 0xd7a336c8ed0c46 0x2b6e1c786531626 0x88c0d5849b05ed 0x18d456d83d90622)) (q (w 0x23e423c866d0666 0x15f42ca88cf1886 0x21342f08ad10ada 0x110c21f85390b36) (w 0x1bac2d78097012a 0x23204ac4770452 0x25447485d10b12 0x23647884770452)))) (q (q (q (w 0x2c7204ac5310d19 0x784659409785aa 0x110e06e8984887f 0x297223bc1ed1555) (w 0x1a7c34844798566 0xe3c17a4047808e 0x178610282308b37 0xb82336c33105e9)) (q (w 0xcc417b469f837e 0x8fe11f82f68dd7 0x11d423d85890bfd 0x12d2426c8f1011a) (w 0x29d4478498581c2 0x23c42be8ce495a3 0x310c33b88f895b7 0x2ac2472cad111ca))) (q (q (w 0x23944584ad18302 0x12bc28285e691cb 0x1a042d08c630eee 0x150c63982050402) (w 0x156c2ab82e714e6 0x7d43b389310eba 0x71c11986d70db2 0x220c19988690c42)) (q (w 0x18a45ae840d097e 0x233c298804511c2 0x1654156883111da 0x180c2b685970afa) (w 0x11ac23a847b0bfe 0x23c404688c10f82 0x239418c884d11d2 0x310c66788f888d7))))) (q (q (q (q (w 0x71c4768603055a 0x20c4434888315b6 0x1fc41a0833f0672 0x23a447288b108d6) (w 0x11ec04688f1109a 0xe4c4e5408d88ea 0x11d60d58b4e88d7 0x18d223dc1f50c99)) (q (w 0xe6c4cf4505867e 0x32606482e08c9b 0x32a3e0c133025d 0x22065c6830d62) (w 0x1022341c2f703aa 0x165c48c46b18042 0x247c4cf881a8fe3 0x20c61b1837b06f2))) (q (q (w 0x213627c84f51021 0x21a640e84f71709 0x247a441c0db0efd 0x8ca458c81b09f2) (w 0x1b7630986090dba 0xd8c1bb85db10ad 0x18941408b209183 0x188c5b888ff0cee)) (q (w 0x5fc55848cf8c4a 0x23960cb815891c3 0x22ca474c3630ca5 0x3232467c8cf0c4a) (w 0x98c40148ed89ea 0x1832426c4f9109a 0x1112478c5cb0bbe 0x216a47cc08d15fe)))) (q (q (q (w 0x32f447c8acb0cd2 0xddc1b288a506b2 0x22941b1867f06c6 0x23c432b49cb86ca) (w 0x272c1e6881f09f2 0xd94452837906c6 0x16a464748f1919e 0x216c65e86510f22)) (q (w 0xddc1b288a511e2 0x2292478c363119e 0x16a4423879106da 0x32f43288b670b96) (w 0x200a4e5c363117e 0x194450c88110b96 0x23c44e54a19997a 0x23422248f1919e))) (q (q (w 0x272e4678ab6888b 0x3ec16f88f10685 0x2ac6316884e91e3 0x202a559cab31245) (w 0x2b6e61a881d06f6 0x36c577c4050955 0x2c4c262850c9627 0x23e4004812d0cd6)) (q (w 0x2acc1e68b0306b6 0x23c456d807d119e 0x1aba58ec08d06c6 0x118c22c814515ee) (w 0x23e458e814708ba 0x1e1c096800900e6 0x1e4403e8b0306b6 0x233c5598363079a))))))) (q (q (q (q (q (q (w 0x51e04688f115b6 0x22941ba83651179 0x22f41c2884686eb 0xdd40a38459940e) (w 0x18b4481414791e2 0x51c1a14375911e 0x210a0a3c0fb05be 0xcdc55b46af9562)) (q (w 0x21ec31688b28f23 0xdd61ba837b11e3 0x22e247ccccd111d 0xdd2558c91b06f6) (w 0xdd60a383371476 0xdd4357837711e1 0x23720a3c147066e 0x12e4550804517d6))) (q (q (w 0x182430980c5119e 0xe7440f817f1642 0x51c18c88cf13a6 0x2474314890486eb) (w 0x22fc41f83750d5f 0x2344974375919e 0x2660468098925f 0x1e023c3c08d0f0d)) (q (w 0x2344ee4781811a 0xafe04682be93bb 0x28b2505c08d1415 0x23456a4a2d811a) (w 0x277e04689de9477 0x279a3c5c08d0f15 0x23452349e7811a 0x1f6046807c948f)))) (q (q (q (w 0xc324b1c08d12c5 0x234663430d811a 0x2b560468cc2956f 0x2c82046c08d1461) (w 0x243c3578a31898a 0x22fc1ba89230cf2 0xdd64678791119e 0x2c2c27c8c81187d)) (q (w 0x1bfc35f80fb149e 0x1824467883f1302 0xc6446788bf0c26 0x2c7c15988be8d5f) (w 0x245c58588dd008a 0x260437e86930d5e 0x216c3048319107e 0x184c0a388cf06ea))) (q (q (w 0x22fa357c8cf0f22 0x233c35789230cf2 0x2d4c52789168d5f 0x13ac2d786310ada) (w 0x18443048937098a 0x18244c086fd128e 0x216c0a383190c26 0x233c357890f06ea)) (q (w 0x11453788dc95ef 0x18445d58233122e 0x2c742b68bd6963b 0x1a4c4a388bf0566) (w 0x260457b86fd1246 0x243c3c8883f037e 0x18241ba885b0d5e 0x51c18c88cf0c26))))) (q (q (q (q (w 0x1abe201844486eb 0x152432747918956 0x2bac41045498956 0xe744cf4af795b2) (w 0x246c3148902963b 0x2d96314888496a7 0x193c5e4c4f50889 0x18c42f585f9186b)) (q (w 0x213c3148854987f 0x18c42be8b529887 0x32ce55f891a9903 0x18bc48184110c52) (w 0x23fa640cb0b1902 0x2d92661c88b0c5a 0x2afc6614b658c56 0x18bc264841116ca))) (q (q (w 0x18a44884cc79926 0x18a447d4ccd91fa 0x20ca66ec909199f 0x143266fc8390c52) (w 0x3386334866707aa 0xd0c6408511187e 0x33961ba80fb05be 0x14bc20a892f1279)) (q (w 0x17f42e185d50ba6 0x337427589370ca6 0x2c8461f866907a6 0xd0c640863119ca) (w 0x30fe1ba80fb05be 0x235a672c62f17dd 0x20e2673c5750ae2 0x33a6673882d0ade)))) (q (q (q (w 0x2064617c0c5185d 0x30bc4094ceb91ae 0x13e4675862911a2 0x251c29f85af0c9e) (w 0xb8c37f86fd0d7e 0x18443098609038e 0x33a466f8cdd0312 0x10446728abf199a)) (q (w 0x30fc31784c50992 0xdd40a383191902 0x17bc5a38c54985f 0x30bc19b8cc6987f) (w 0x30be1ba80fb05be 0x315646b84bf11fd 0x320646b862911a1 0xd4c12b815f0dc5))) (q (q (w 0x8041e688a506a2 0x12b462a831711be 0x2ec5578aa101c2 0x183c30986090956) (w 0x7f40158c81008a 0x204c3148818895b 0x3cc35986a0998f 0x57c05c84bf00de)) (q (w 0x4fc6098141155e 0x12b42768cc7018a 0x19242db85b107de 0x8bc29f854318e6) (w 0x1c3434a8693128e 0xae415982b107c2 0x1bdc37f86fd07ca 0x71c02282e30dba)))))) (q (q (q (q (q (w 0x337c6668c8119ba 0xbec30886130c12 0xd0c5908b0b0cf2 0x51c18c80fb05be) (w 0x18c42b68c2f06ea 0xcdc649406f934a 0x1be07d82df00de 0x3372079c411157d)) (q (w 0x30bc1ba80f30cf2 0x1bc26484c50c5e 0x22cc31488b880df 0x19265b28cc2895b) (w 0x1a860378b210959 0x1ace25684c914a1 0x1bf43498be5045d 0xc64304861305c6))) (q (q (w 0x1acc45b8575038e 0x20a40a38375008a 0x18bc2648411115a 0x51e03786a1095a) (w 0x1bc0a3833711e1 0x184c30488e080df 0x6fc15986dc828f 0x1a863648a4286eb)) (q (w 0x20ca359c16d06b5 0x2caa364c8250c5a 0x172c56748f180de 0x2f960378740955f) (w 0x2ac2617c06f0389 0xdec4cf89030c52 0x19e45a9499f86c6 0x267c1ba8c43163a)))) (q (q (q (w 0x1140e38c13198e 0x182466f8c81199a 0x18d425c86330ada 0x23c45f2832900de) (w 0x170c59a499f985e 0x267a5a9c651166b 0x33724cfc06f129a 0x267c03788f114ea)) (q (w 0x2b42037c8f1095a 0x88a478c6130c12 0x24bc588499f979a 0x2c462f9809895a3) (w 0x233e467806f1241 0x15ee2bd898d1371 0x291c49a82ad0ce1 0xea41e98c9105c6))) (q (q (w 0x27b42f7857f1062 0x2464446857b1482 0x24040c486290c5a 0x184c30488bb1216) (w 0x20ec467806f05be 0x22c4460498d80de 0x215a460c64506f2 0x206c4188b1d06ea)) (q (w 0x244c52085751826 0x236402284c114a2 0xb7c30488bb1216 0x170c5c14a4780de) (w 0x263452388ce9707 0x215c1ce85da948f 0x23c41ba881b1162 0x230402284c10ae6))))) (q (q (q (q (w 0x22ec48588d91232 0x291c4c6864500de 0x22c441886a086eb 0x290402284c11826) (w 0x242c46c89191226 0xb7c30986091176 0x291c1ba864500de 0xdd6037883b131a)) (q (w 0x24642edc6291201 0x100406d84aa8d43 0x20c633c891e8803 0x1bc460c8bb1216) (w 0x283c49b437586ea 0x17bc2bf85fe91e3 0x1bc4788374931b 0x17742e48c8c948f))) (q (q (w 0x2a6408789b48b93 0xdc0a3881b09da 0x1bc26183ff178a 0x1bc52886a0828f) (w 0x2f942c5814697cb 0x247c1bd8375119e 0x51e03788bb148e 0x26d4255810f0871)) (q (w 0x192c2a284dd07de 0x15c448c898d0b5e 0x184430786090ada 0x43e24684c31076) (w 0x14fc2d7898d0d41 0x1844304848d021e 0x11f420584228c1f 0xab40fe85af0c06)))) (q (q (q (w 0x17bc36e822f0a7e 0x236435080450aea 0x244c46786110c1e 0x1a4c37f86d306ea) (w 0x24d43cc86fd128e 0x20ec0a38a4105c6 0xdec304861305be 0x1bc45d8a47123e)) (q (w 0x102e25f8900828f 0x4c66946dd91b2 0x10bc2098a5515c6 0xffc246858b0872) (w 0x2f9625c80fb0dba 0x251c3cc860f0db9 0x290417186fd126a 0x184c3048be51226))) (q (q (w 0x20ec1ba88cf05be 0x22ec523891f06f6 0x26320a3c14700de 0x13dc5894375891a) (w 0x100c2ee85528c1f 0x13d42ec864e8807 0x1b762f584448bbb 0x121627484c30909)) (q (w 0x2402523ccb90a5d 0x1832589c88d0c5a 0x283c3004be589ea 0x16042f78b4713ce) (w 0x1bc48f87d5028e 0x30be03786a1119e 0x30ba640c6af0a9d 0x1bc45d890b0cf2)))))))) (q (q (q (q (q (q (q (w 0x32462e58444985f 0x3232649c3cd062d 0xd944534cb98b9e 0xde41b288089987) (w 0x330e66188bc998f 0x330c342837b1125 0x17d42b5468585be 0x24cc51f80989987)) (q (w 0x1f542f7848d168e 0x51c617806f0b0e 0x10442c085668b0f 0x233c0a382170b0e) (w 0x16042f78564828f 0x1bc0a38b128b0f 0x22ea0a3c06f0d42 0x1be03781470652))) (q (q (w 0x19520a3c5b90d1d 0x195657f84450bbe 0x1bc3ff86250fe5 0x2dc4490462592c2) (w 0x30a2312c625119f 0x189c43d4aff866a 0x18944e54b71917e 0x47a4e5cc3f0c4b)) (q (w 0x15404c4c298326 0x30a602a8c28985f 0xc4c10f80f50131 0x33366298a3b0622) (w 0x1ff2669c04b023d 0x18a43fc4cdd8cf2 0x1bc66fc9610fe6 0x2aa407949cb9396)))) (q (q (q (w 0x337c31289cb0afa 0x28ec50549cb80de 0x8742b34a0b98a6 0x339603e89d099bf) (w 0x20c4350857b14a1 0x1044212898c8af7 0x10965ec85cd1832 0x2ffc645805103e5)) (q (w 0x1dc420883ff138e 0xb7c2f7857717b2 0x242c350806f0ff6 0x144461f40518af6) (w 0x23c448541f38d42 0xdd20f9c1f30af7 0x1844304810f164a 0xafc57a8a3a821f))) (q (q (w 0xdd62f78b470cd2 0xdd23b8c4e91919 0x2eac29f88570b5e 0x184408788d90aea) (w 0x1bf44a3883b0faa 0x184c17189350f32 0xdec33c890b0c12 0x244c52081f3123e)) (q (w 0x189416f86a100a2 0x272c45d883b064e 0x43e27c864680a3 0x2c241618a2713a1) (w 0xdd619a8a0a83e7 0x24b2304caff0d41 0x3d41ba805313ce 0xcd43ea86a10c12))))) (q (q (q (q (w 0x272c028806f0ff6 0x2fac32440518c4a 0x182620884a680df 0x2142037c64900de) (w 0x43bd46119922 0x191e1c986508c27 0x1be028806f0c49 0x1252312c1930131)) (q (w 0x170464640b18162 0x1714646492d8b9e 0x22824e3c8570bae 0x1bc58948a18b02) (w 0x7bc2a8405180a2 0x874188406f880e 0x744e841ef93a2 0x282e22d8c8c9397))) (q (q (w 0x2b8a513c0d5023d 0x11f420f4af58922 0x14466a887695ff 0x2c4e2be895a9613) (w 0x2c9600980210865 0x275c17a89cb05e5 0x7540f289d09397 0x44c0c989dc93af)) (q (w 0x22ec33b89208227 0x27420c9c4cd1216 0x27425ffc1dd03e2 0x4c02f40d381a6) (w 0x322e0448169022a 0x283442f83671081 0x208c1bd883c941b 0x21d41bf88409923)))) (q (q (q (w 0x170c5c84a07940e 0x170c2e98b549723 0x6d406482e299ab 0x43608681128193) (w 0xbda089c6e304ad 0xa8411141b59916 0x200a371c31706b2 0x6bc1ac4c8b86f2)) (q (w 0xbc61741af862e 0x33ae2e18444985f 0x33b6014802d0969 0x33be40c840d1019) (w 0x18320d7c1af0dc5 0x6340a746e389f6 0xa861508c8899e3 0x1892644cbd30341))) (q (q (w 0x174c675418d831a 0x33ce10982428c4b 0x90c15e82c30131 0x2d425941d383a6) (w 0x1ab6356871099eb 0x22ea4dcc58b1371 0xddc34f4cf78cee 0xffc2c5842e99f3)) (q (w 0x14c42b88baa99f7 0x3241698c1e99fb 0x307e67b890a8193 0x1112678c12d19e1) (w 0xff64dc83fd0b82 0x101c67fc1dd0011 0x340e24884369a03 0x2102682c6210341)))))) (q (q (q (q (q (w 0x10344cc4d078726 0x18d24ccc79b0976 0x307e60f83390326 0x12ba684c6731179) (w 0x2662685c40d0976 0x2a9418880e103fa 0x32261678c889a1b 0x2742687c6751219)) (q (w 0x16646814d1181aa 0x23604686469a07 0x46c17b80311251 0x35c3414d1381ae) (w 0x1a0e689804f005e 0x19046444d13866a 0x345e60f89209a2b 0x18d227fca9709fd))) (q (q (w 0x64c68b8d198672 0xedc1d888788327 0x7c40ee87389a2f 0x34760fe85649a37) (w 0xc0c18280ed1129 0x15840d58ba89a3f 0x2c744284ba98ace 0x348e2b988d89a43)) (q (w 0x5a41ed4d259232 0x22ec190888c87b7 0x6e00d84089a4f 0x339655581eb19c9) (w 0x133448584cd19ed 0x34ae103879a9a53 0x215a696c1eb13a1 0xdac1bf88a519ca)))) (q (q (q (w 0x2c3e1038b0e99cb 0x34be1cd839d1081 0x214a698cb2110e1 0x274c4204d3393a6) (w 0x5bc0974d359a5e 0xe761ce865882df 0xe5432ccb830ca1 0x34e630f891e9a6f)) (q (w 0x211642c836b1089 0x34b2058c0b10c01 0xd7a696c987198a 0x20420b7c35902de) (w 0x213413186570bbe 0x274a426c39302de 0x188460b49d38732 0xd7c186878a982f))) (q (q (w 0x1ec222826306b2 0xe4406880090c1e 0x1112186c7d700fa 0xd64307835f84c6) (w 0x1e2e03e83910012 0x151a69dc25f02dd 0x25b22a0c5410c16 0x22e41b18d2b16c2)) (q (w 0x2c8432888b7115a 0x2e0c4d2859510c2 0x21ec69486310a0a 0x22cc67b88290326) (w 0x151e33b8d090cee 0x242a69ec3771301 0x26e44694d3f8a8e 0x8b448385730b9a))))) (q (q (q (q (w 0xc8415981bf14ba 0x269448349b9840e 0x2c7440a837912da 0x24c434989b910a2) (w 0x242457487050e0e 0xedc6948d3f1642 0x221c45a88350642 0x22d468781930a8e)) (q (w 0x141469f49b98a8e 0x151c4dc886d1a52 0x84610885668a8f 0xbd24dcc2ad15d9) (w 0x1f44d94ae981a6 0x1a0e19d868295db 0x33da687c3930ca5 0x104a67bc5471506))) (q (q (w 0x33dc4854d298aaa 0x248467bc5471506 0x269e4d38a629a7f 0x8426a0c0431129) (w 0x278466d42118b0a 0x207c58e885a8b0b 0x22fc4f0c37906ee 0x1d9c69589049a87)) (q (w 0x237448b896d0dee 0x2c8458589a5123a 0x13346a18891107e 0x64c67b8d3f1506) (w 0x21dc4b78d3e8327 0x248a0c9ccf70326 0x22fc0c98d3f8cf2 0x243a0c9ccf7121e)))) (q (q (q (w 0x177c32b4cf79a7e 0x30545fb8c8e9a87 0x348440a4bf78caa 0x34861bc8377182b) (w 0x91a6a2c6cf0d79 0x6fc21e4d47806e 0xd8c32c4d49838e 0x30ec62f88ba8cb3)) (q (w 0x353627d8b669a97 0x25ca510ca211015 0xccc17a4d4f8b2e 0x354e19e82f49aa3) (w 0x25026aac2b3163d 0xcbc4e54941865e 0x1f406c87389397 0x24aa6abc8011042))) (q (q (w 0xccc59f8c53003a 0x317c412492b9aa2 0x31844f38242967f 0xe3c49583589aa3) (w 0x1634489492b8296 0x2cc603e8b309ab3 0x356e1968c5f1045 0x2cc642b8b311035)) (q (w 0x1fea6adcd5b0fc5 0x356c4394d5d865a 0x15360ee854c9ab7 0x1a9a6afc5c50889) (w 0x76439c4d61830a 0x1eaa6b1c82103d6 0x358c0ef81d503ca 0x346e0f38d1a83cb))))))) (q (q (q (q (q (q (w 0x21ca6b1c9d71075 0x15cc41d4d65864e 0x26fe2cc89be9acf 0x27f61cc89fd15d1) (w 0x2ba60f581d913a1 0x2a2e3b38a8b1671 0x20e26b4cd271075 0x208a6b5c88b0642)) (q (w 0x194261bcc39186e 0x4c08f4d6d941e 0x87c10e878103ee 0x1e06277864e843f) (w 0x16644f38c410131 0xec0078b569883 0xbca007c069039e 0x1141184b5783ca))) (q (q (w 0x20846ab8aaa9adf 0x1aec36d8b509aaf 0x2e3e0bd8b8e96a3 0x156a6b8c08901f1) (w 0x7ac5554d7399a2 0x355e0f28d569aeb 0x35de267840f0029 0x35e626983390c71)) (q (w 0x2eb2025c04b0165 0x2dfa6bdc6ff0da6 0x2dfe4208647197a 0xd8c1bc83771431) (w 0x194465e8cea9433 0x19441c7814a9afb 0x2ca44d385af05aa 0x2d224d3c2b30386)))) (q (q (q (w 0xd643288cbd0b52 0x350a6bfc3a91a2e 0x14c41064d4389de 0x191c6a18aae841b) (w 0x171c5674aaf8726 0x35860bd8d609a87 0x10340fa8ac11515 0xd0419e87e29517)) (q (w 0x2dfe6838b7e9b03 0x341e0ac807b13a1 0xc125b4cb690209 0x4bc6264bb99772) (w 0x6e230801a989b 0x1b42207ccd9081d 0x175464d44618b9a 0x1e36028878c8da3))) (q (q (w 0x1e6a3c7c0510f1d 0x15c681479b8c52 0x2cfe5cf8b3e9937 0x31e2651c5731945) (w 0xda44d84c7980a2 0x291e2748a469363 0x34aa0e9c00703a5 0x15c45874cd98c5a)) (q (w 0x340e1938d3c961f 0x275232ac3950ca9 0x14438149d580a2 0x338e1938ce28e07) (w 0x2662521c6211485 0xe545fb49998c52 0x2266074889897ef 0x34524f1c32913c5))))) (q (q (q (q (w 0x1446444d158c3e 0x342e3148d0a9913 0x35422c2c6210b09 0x5cc0da4d2b98a6) (w 0x3e1fa800e82e7 0x5120dac1e31a9d 0x15d454f41458112 0x347e3168d1e953f)) (q (w 0x338a587c62b161d 0x12f444c4ce38c42 0x34560288d149133 0x2a7a007c0c3001d) (w 0x30bc2184325864a 0xea41d8892a953f 0x34f60ef8aaa9257 0x353e19683291045))) (q (q (w 0xb6016802b0ab5 0x25da2a3c8cf0a8d 0x19dc3fa4d51898a 0x36163fd8d511b07) (w 0x283c3274d8792c2 0x362e47881929b13 0x151a311c65b0c46 0x10422a3c65b098e)) (q (w 0xaac2b58563084e 0x87c0f78c6107b2 0x13ac2558bff0042 0x24642a388cf0326) (w 0x27f417b859b0c46 0x361c3ea891f01ae 0x196c11486751b0a 0x1fec4b387de83df)))) (q (q (q (w 0xf664b0821f83de 0x20ec68984c7183d 0x196c0f7821f07b2 0x1fb42808ae683df) (w 0xedc25c84c90fe6 0x1f9431a84c50fea 0x87c59587f8843f 0xf662628d82843f)) (q (w 0x1fec10f87df0c76 0x109e4af821f83de 0x151e33a88f1123d 0x188e44686270326) (w 0x196c0f7821f084e 0x269c2be87f883df 0x15243fb421f876e 0xe643f08631043e))) (q (q (w 0x1314275865305de 0x1f7c19987e50632 0xcfc33a87fd067a 0x298a10fc33f1b06) (w 0x892213c5310d96 0x9a45de85ad0552 0x9a633a891e844b 0x87c3fd83310c45)) (q (w 0x3da0f7c65b03de 0x4ec1f3421f82ce 0xacc59b827b16be 0xb843ee87e10192) (w 0x1c043778a230726 0x338c3b287e70e36 0x1e8432785af14e6 0x194c19387ef0fd6)))))) (q (q (q (q (q (w 0x1fdc310822915f6 0x32459087f88193 0x13ac52784eb1432 0xf6433a87fd1b06) (w 0xf6444e40c98fc6 0x3260f780c90fbe 0x4ee2698b090325 0x2ca21ecc65b1611)) (q (w 0x2dfc49b82b30b5e 0x123408884368a93 0x21945498595136e 0x25c38386cf19b2) (w 0x103c435854910be 0xedc275813b040e 0x258461b882310ba 0x34c432d83d90326))) (q (q (w 0x196c33a88750276 0x334a04bc86f1506 0x302449b411181aa 0x103e1db83d9911e) (w 0x15264b687c31135 0xc3440e43d987b2 0xde450c868508b2 0x64c09d840f07b2)) (q (w 0x24da186c0510cb6 0x188464443d99722 0xc341ec883c881f 0x14432d819312c2) (w 0x19d40f780c9012e 0x9ec0348d1e861b 0x1e3c59b82b301de 0x17544a886ed10aa)))) (q (q (q (w 0x23fc37b86fd0b5e 0xb344b689371032 0x231c4458a23076e 0x64c590891b11d6) (w 0x188e0e380510cb6 0x44a313c03d1a81 0x235a089c2b30572 0x8cc0bc8627174e)) (q (w 0x103c299811313d2 0x1bf434982cf07da 0x2c8447589350e32 0x1bdc4a8805114ca) (w 0x7fc31081c70342 0x26dc0bc89e887db 0x57c1f68ce70456 0x13ac3c6878f0172))) (q (q (w 0xd44590891b1116 0x1c3438c8a5f06a6 0x68437b893512a2 0x229468b8643059e) (w 0x14432d81930c46 0x2ac20afc1c70c42 0x4ec0af8a191642 0x30dc028865b0326)) (q (w 0x57c590883882bf 0x196c09d830d12c2 0x7bc06480970cea 0x32432d813b192a) (w 0x170c4a2415f83de 0x64c33a8915126e 0x25c0af80510cb6 0x269204bc1ef0192))))) (q (q (q (q (w 0xb8a0afc65b0276 0x1d9c498855b0c32 0x6fc11686d70db2 0x187c1bd80510566) (w 0x57c04b422b864e 0x12aa04bc1ef0192 0x25c13440c981aa 0x196c6c587fa82bf)) (q (w 0x7bc04b887300a2 0x101c064409782be 0x343a0afc9d10193 0x3e408b41ef89d6) (w 0xc365628c8081f3 0xfb626084bf11f5 0x234a311c67710d9 0x7944c347dd8cee))) (q (q (w 0x1f9e33b883483cb 0x1fae33a8d5110e9 0x1fac467c6771219 0x28c448d47eb8cea) (w 0x233c46d890316ba 0x19d404b87eb111e 0xcf4262863a8fd7 0x19d443a87eb107a)) (q (w 0x33b231dc675119e 0x20e23f5cb77168a 0x181a4a2ca311816 0x131444e49a78bae) (w 0x27a635b8100936f 0x12aa4fec179177d 0xb8c05d8619167a 0x1b64498875d05c2)))) (q (q (q (w 0x216450382b3163e 0x15d40e3862105be 0x2bee06d815894bf 0x24bc04c80750efe) (w 0x1f41c883cb0792 0xf2627687d70f16 0x246c594c531081d 0xca445286431462)) (q (w 0x29d259ec1c7012e 0x297c59e83c90686 0x12fc609881d09da 0x188419482df01f6) (w 0x25c02281c70452 0x236c4678903098a 0xf2631d8675122a 0x20f231dc0c513a9))) (q (q (w 0x233c33a83c9136e 0xc8c59f43c98cea 0x2cf65ae884e94bf 0x7025afc4c51349) (w 0x24cc04c41c181d6 0x221c5ae890896ef 0x23425c8c8d311f6 0xfb446983ed097a)) (q (w 0x2ef606f8784974f 0xf22604c5cf0a95 0x1e3a1e4c4c5134a 0xf244674c1f964e) (w 0x6d422c43c98cea 0x198c4c283168ceb 0x1d9c3cd855703fa 0xea4206853103ea)))))))))) (q (q (q (q (q (w 0x1a5c39e84828cc7 0xae40c28b8a8e7b 0x108421183f10e7a 0x198c35b86d70e52) (w 0x12fc0228575065a 0xee41dd83a9081a 0x206c5988ce48773 0xf2413443bb8702)) (q (w 0x37c4b489d084d3 0x242a1e4c1df05ee 0x65c4ee46638cee 0x16f42da873a919f) (w 0x1f41c88d068b6b 0x25a606f89d08b7b 0x356a4c2c9871035 0x3ec1948a5f1256))) (q (q (w 0x32ac5e38316930f 0x282432b835902da 0x23ea32bc4f9072a 0x200a0f7c84f03de) (w 0x2abc410484d909a 0x195432b4a09906a 0xedc4958d7e8cab 0x217432a88048caf)) (q (w 0x2dfc32ac37706fa 0xde44264aaf81f6 0x3ec32a8aaf17ee 0xedc1d483630cae) (w 0x24ac1c78d7e8cab 0x28c44384657876e 0x1eb4435886d0772 0x2174411886f10ce)))) (q (q (q (w 0x2ff436c492b876e 0x204c3108b1f018a 0xb82557c04511fa 0x28c440c4a85950a) (w 0x205c40788150772 0x12fc3f58a85018a 0x20d21dcc045155e 0xee440347eb87b2)) (q (w 0x2abc25f8a85018a 0x2b6451187eb008a 0xf8c3308987076e 0x197432b892b07c2) (w 0x34ca1dcc6550cee 0x2a140e38aeb0726 0x7bc42684bf018a 0xee45048bf7008a))) (q (q (w 0x19dc4c383a91256 0x195432b865d07c6 0x149c044850e83df 0x24dc31885fd13ee) (w 0x234c51184c509d6 0x3ec32d867703de 0x26dc605888683df 0x7be1db81ef0cee)) (q (w 0xede4d28497149d 0x9a41d888a503de 0xe3c6be41ef812e 0xee631289368763) (w 0x71c1f0c0c51509 0x241c40a8d21008a 0x353c33b883510da 0xee45118b4b174e))))) (q (q (w 0xec61dc87dd0762 0x19561598ca5163d 0x206232bcceb126d 0x1976409880716ba) (w 0x198647e8655109d 0x203e44486551085 0x2d744a982b310a9 0x5fc1b48661101e)) (q (w 0x27e43f580450cba 0x13ac52f8a171462 0x29b232ec5111aa2 0x2142330c95105aa) (w 0x20541b4865513a6 0x19345a58677120e 0x19743f3832d008a 0xcbb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(2,1026919682631073957),(7,2353017036080757964170407656497157),(10,9187491969137722589336),(13,125357748953229),(22,13208400238713586335751),(28,732891937394506636878170759173),(35,1582206226354241226135316910358532),(36,193140408490553001469529890820),(37,62870636594534725597626501),(40,974901),(45,756688309946753156),(46,584377824689746734099123536009),(47,900812294115631236),(48,900812294652502148),(49,900812294652559497),(55,129757741424773),(62,102815948365981),(63,300845505733192607123278528083850012336273),(66,13540261456164526620678),(70,16980074669),(74,126035018231867611210883122),(75,8523358232),(76,95668115996806),(78,742796667557000542237080453137),(88,71939794175231499683070152),(100,1031445275443667077),(101,163423802475829895813851561988),(105,1116992224263086229),(113,1582191373794443236556237485244420),(120,10256777031044749778962),(121,140203303690440),(123,10604445847),(124,65288709594695617777664136),(133,8523251546599267246238),(134,977381735259152537),(135,1139529466135158937),(136,7969822190145161535621),(137,17613853133046236291952358486117171206),(144,94906395879884483602112562),(157,1144051209113862297),(162,4219248810406530747288944932692101),(163,765084727047605648524881272868),(165,16711630906),(170,66497856892333821625868428),(175,9150616505835381342361),(177,130869688240410236721250326),(182,10403119255),(183,103366643761308),(185,495233748711255771530059260052),(197,1947304454500553425822304321011718),(198,783714856385847430),(201,139653010366582),(206,123156108116120),(208,93091568047717962198982692),(210,89464347826477860678557704),(212,130869835760325128897200163),(215,69520245237368733740368022),(218,136904567005353),(224,124825944703176458405077017),(226,16711753912),(233,55616971036922052972101768),(242,815246650846314536),(247,1121506266901389375),(249,74960189997141789355679880),(250,3383639),(253,1139547610023493780),(262,88859774429864186681286690),(264,1121523314097201315),(266,1148545463831879849),(271,10805772439),(272,819750800968704162),(273,1035923583082487970),(274,584378731420946396319946408099),(275,1035927981531652258),(277,2535558723117052854100721871953958),(285,855784545856962697),(287,6789217067975790723209),(308,138551887913025),(312,4787228084364564846807963481251985),(318,107598678076772488548261924),(320,136903761068118),(322,93694961032856553415680025),(330,89464606297072073175277604),(336,126455314186407),(346,732891937394493123879929782280),(351,97318390186118),(368,11363464596172608667668),(371,11363649242107258019859),(373,136345952133193),(376,1121506270525694024),(384,11437260579666835849238),(388,8486529193584326156325),(390,15571132580),(402,589386175366227660190707159678207494660102),(431,112162736808107),(441,309515537485952346419324362778),(442,1148518521636069520),(462,139102986281117),(472,626466576029660347943554129945),(475,16980582629),(476,2072801),(477,74960300713610832597458988),(482,118479416146543790589607942),(483,2555776748051376657561661292544006),(484,74960190042184383169110168),(492,139103321784360),(493,1144019320927797409),(496,1785000614852978234564148384178184),(501,179226167279687),(502,123151275597849),(507,1459208065542299652),(508,1459221259950268420),(510,1876169),(512,990910678767476869),(513,1044961021390069924),(517,136345415131161),(519,302087898578432661324250390564),(520,1638599),(521,1884359),(522,15705145479),(530,140204712976613),(531,20273120547286420639477940779015880745),(542,269902968788186869195566759980),(543,71333560125763489614766213),(545,102816485245085),(546,1917132),(556,138550008324149),(557,130857454641328),(560,15906676860),(562,1825580282690812405835944039596036),(565,139103590375597),(570,828762947824410776),(571,1031427131153162388),(572,6003848288856762508055803226038308),(573,15237447505730830000153),(576,257520847316024669460018413585),(577,1513262256791060496),(578,123708817088672),(586,1008921229187940496),(592,129757741351061),(595,140204444541126),(598,15436013632),(627,262472305979671133941301526556),(639,245448422574920625371612360378276047588127240658165766),(642,136903694655641),(643,8032096675049588280127517135863814),(644,12913288357932669026334),(646,15034212510),(647,17047478430),(649,3980853179394297247283789048267065522479661078),(669,136904566972569),(672,13134568226422339960868),(675,136354542379073),(676,31133566376635756515336233),(678,1062977070777671843),(692,9187550532425552830630),(701,16980574304),(705,136904701575369),(706,2109620692288901001425447855497252),(707,1148544911861424294),(717,1139513522411446420),(721,107598678090285486655184964),(730,123315045777652445849600045),(734,74961518225767689847283860),(735,93695551328668561455898665),(740,136355348521133),(749,16643973223),(750,16980418765),(752,732891939128536610253557800968),(755,1648386740300103726),(772,140204444541128),(774,139653681873022),(775,118761014403205),(776,9335119977567713230892),(777,13540207406371123019780),(778,63145550647122476612680803369643114532),(781,12655015938598263078962),(785,1008905281100849204),(786,2072813),(787,1582208708279871308746537518120969),(795,824258248953847960),(797,2352913036724418733614780240830486),(803,139104060137645),(804,15436529783),(806,16980025501),(810,16782984223636575138516489940519616520),(811,16980385996),(812,16979066941),(814,344407132170196105237851623642846082850841),(815,886403455877005073692196855878),(816,124824800887934903998930969),(817,136354475270209),(822,846777347407552660),(824,126939609415521811590152224),(826,9298280535362252546101),(829,14351864145614343290884),(830,14499438098204019703812),(831,855787295844180131),(832,14647012050793696116740),(833,118759403888793),(834,138550947848245),(835,128450877253388956818538501),(836,15089733908562725355524),(837,15089787958356128956422),(838,15385134061507276718130),(839,765084727195193116863389728804),(840,14610172612439680614406),(841,3481897),(842,3514653),(843,14351918195407746891782),(844,3547417),(845,31132238197548901095252000),(846,15237560108917600305202),(847,93089501971846010809688084),(848,16644882551),(849,3219725),(850,129660762420795607546544150),(851,14462598659850004201478),(852,126940679326662691903455254),(853,14794640053176776130566),(854,11621998270470528188466),(855,15705350341),(856,1026932878649893029),(857,855787295844008087),(861,3449113),(863,3514649),(864,693275741144415467583658205204),(865,3219739),(867,3416349),(868,100066833391656),(869,11474424317880851775538),(870,3481929),(871,3481959),(872,15906218108),(873,3514697),(874,3252519),(877,3449129),(878,17114718412),(880,3547433),(881,9372085528807869751422),(884,3416365),(885,824258248618221716),(886,3481901),(887,3547437),(888,193133457167108237248782532614),(892,2531609),(893,12483518615),(896,3547445),(897,217896187293811511616619069460),(901,3547447),(902,3383611),(903,3416379),(905,93697912764113224678694962),(909,3547457),(910,3187015),(912,3219781),(913,3252549),(914,3187055),(918,3514711),(919,14499618272979467206722),(921,109962035494984),(922,14610298737421724516418),(923,125907840114851),(924,92369849450536),(925,15053020595190753755202),(926,237708971168674583382570696710),(928,16711983288),(929,3449175),(931,139648849444990),(933,1062963874759049385),(936,125355198283876),(939,89070911914012),(940,2892085),(942,3416421),(943,3449189),(944,107901241636127014692552764),(947,3383655),(949,126454709911654),(952,136355147161821),(953,10872717398),(956,89070643478552),(959,138549337817212),(960,139104060448973),(961,136904567005348),(962,123156175028320),(963,6899906537417474179206),(964,918837139932012608),(965,7969849226587675009158),(966,11437260579666835972134),(967,11437260579666835972118),(968,1053968221651796116),(970,3416445),(971,14647012061241271173124),(973,13208332683068834390054),(975,125906229502109),(978,1148520721598988442),(981,94568872706092),(986,2109625641027444592700574591664150),(987,257522661221276436268543426585),(992,10604470301),(993,2548021),(1006,1008916276217184321),(1011,1008898684031082536),(1013,139099495989288),(1016,128108541059174),(1032,128656551936028),(1043,693275741660924296699454865416),(1048,138555108892737),(1058,9297996777242667491372),(1076,1135035763789889564),(1089,1134996177076527228),(1098,1582191373794258791636246970105860),(1099,846786653983331405525145952278),(1100,35666890738825816294236168),(1101,11437445230550093045801),(1102,16711876777),(1104,1071986469189820585),(1106,1523770),(1112,136354273919004),(1120,16913465568),(1127,8301863596116854153366),(1136,19275590951876742564770219432142381064),(1138,68010194767478374821666956),(1140,16980344893),(1142,139104865829085),(1144,16980574433),(1146,732891939054745133107468615688),(1148,1135007165749575733),(1170,1116991667996926007),(1171,12618009843414642122777),(1172,99517145063558),(1174,16644940005),(1175,1013405584475791494),(1176,3416373),(1177,1071984269763879057),(1178,3449141),(1179,16980476129),(1180,2150158270771006118228631549427716),(1181,105015844192401),(1182,77076068507949713904205980),(1183,103367511472571335861411862),(1184,1139511323186798761),(1185,93091568025198314727579668),(1186,1121520014555136040),(1187,3481957),(1188,2924853),(1189,103367511472574634463518793),(1190,16711614633),(1191,8707894628271988703377),(1192,3383607),(1193,215421214094099937019488895001),(1194,136904298635417),(1195,2941285),(1196,136904768397481),(1197,136904768413877),(1198,1013431976714305681),(1199,16711614617),(1200,16711606425),(1201,15705317597),(1202,11363757331797856657428),(1203,16711590057),(1204,136351589875861),(1205,37782658519623655907237908),(1206,11363649245956488470569),(1207,16711590041),(1208,8560118005452541993105),(1209,127558718169252),(1210,2150158270771006118235229424582662),(1211,136903694672053),(1212,127008962420909),(1213,7379472288206509449257),(1214,762606126775075623240781414445),(1215,93091900251239226087456813),(1216,762606125262424593148619890729),(1217,70125409069397757016703121),(1218,1116992225001373724),(1220,101167217803417),(1221,125906229436550),(1222,1148547662855405769),(1223,139104060145821),(1224,96721112518173455911616544),(1225,15237542081323072151574),(1226,129757741818020),(1227,1121526064956645539),(1228,255046177048825342514161827862),(1229,136904768422041),(1230,101716973527080),(1231,1148544360092328098),(1232,990910678432129177),(1233,255041944922841808748360679444),(1234,16711983320),(1235,1044949476518002861),(1236,139102785077397),(1237,127558718529700),(1238,14966554779),(1239,1031427680908771462),(1240,26296534919090384597655577),(1241,10872717376),(1242,123709823721632),(1243,16711950505),(1244,8560050449806849876005),(1245,101716168220736),(1246,101716168220724),(1247,8302007721203017785480),(1248,136902688047273),(1249,136902688022697),(1250,127558181585072),(1251,16644939820),(1252,10801235113813172382872801666050269204),(1253,1116996073963298985),(1254,98966919217204),(1255,97318120980524),(1256,16644325508),(1257,16980025517),(1258,287220829678273771193210421268),(1259,136351589933221),(1260,4706083584322330994628697533776004),(1261,762606125446910048283285200916),(1262,828762947555868816),(1263,105015240040582),(1264,9372085469423772082229),(1265,8052879221495280078494403244793862),(1266,91820294979716),(1267,97318121750662),(1268,124522606299482950872514580),(1269,828761848581095558),(1270,17114652862),(1271,16712007881),(1272,140203236311206),(1273,16980222149),(1274,1148519072331456662),(1275,68010194893607202471477392),(1276,139102986346669),(1277,1139538264443134116),(1278,123709555318817),(1279,1139538264442904745),(1280,846776247359135892),(1281,2190755283370248495375868175425577),(1282,1031425481348817032),(1283,1135006073687121981),(1285,1117023565176963248),(1286,837768498280669245),(1287,16980574445),(1288,103366240927781),(1289,828761848581169286),(1290,139102986346653),(1291,139103321890973),(1292,1139534405145436213),(1293,16711876809),(1294,16711753881),(1295,1148520721666203798),(1296,1139531664553672732),(1297,16980074653),(1298,846779545894019226),(1299,7969822190145161461893),(1300,1143949493952536631),(1301,139104126533696),(1302,1148522920890466438),(1303,9297996750854388424749),(1304,16711999713),(1305,1148547663124029610),(1306,94905178138069340432818202),(1307,1008898683896864808),(1308,846779546565075101),(1309,1148522920622030982),(1310,11437553315291949621270),(1311,1148545462288375977),(1312,1117018063993380901),(1313,267426182052009765736313929769),(1314,1013431976445870225),(1315,1013428677172789396),(1316,129208187396292),(1317,129208187412678),(1318,1148557008972873936),(1319,16980418780),(1320,140203236565192),(1321,127558718136453),(1322,127008962584740),(1323,1004400035360940166),(1324,93091900048575593386975268),(1325,732891635790277066021579030536),(1326,732891636823294734149783724068),(1327,1121496367135924249),(1328,881488572200419183259267137589),(1329,93695551328666912121307177),(1330,93696104717478324525719593),(1331,71334187369106840803901597),(1332,136904298659993),(1333,136904298651801),(1334,93694961032856553415655449),(1335,136904567431369),(1336,2924841),(1337,13134568225872584024105),(1338,16711950520),(1339,94906986175694842307764274),(1340,257522660409556646080314417160),(1341,125907840041101),(1342,14966800539),(1343,99139185693987378546917384),(1344,103366442524825),(1345,16711491737),(1346,1785000614852978234564148115701768),(1347,16783288447400322568032357254172934152),(1348,1144013269854789657),(1349,8377090783555307047928350718484553),(1350,93091568007183366327926804),(1351,11363649243207575085076),(1352,93091900048576693099929636),(1353,136904298799288),(1354,309517654655852345188011106340),(1355,812120101421584147896101838865),(1356,1013420430231576724),(1357,93696104703966975753502742),(1358,93091568047717962198982676),(1359,534852968530387177594783252633),(1360,19275590939496133135402816916963885064),(1361,2353026940205645760928668862193700),(1362,1121500773102297238),(1363,104465886789671),(1364,16711950537),(1365,842272647731773588),(1366,1067482319874031792),(1368,1135033556780163125),(1369,1144052852273422389),(1370,2941225),(1371,846773498580123788),(1372,16980345037),(1373,2810185),(1374,2393581853172072248880866102132804),(1375,140203303690438),(1376,12618253054838158581830),(1377,103367511445551387431854150),(1378,129208187396260),(1379,905324691513983121),(1380,1040434329870999715),(1381,131403183644834),(1382,837765198806908986),(1383,128656552034344),(1384,631417430230437543553942134918),(1385,62870636635070971071570060),(1386,15906676909),(1387,93091568025197764837482537),(1388,1026913077574344741),(1389,138548934582325),(1390,93393356740225405496377380),(1391,1071985917890527405),(1392,1148547111555825837),(1393,1148544912532775088),(1394,130855642439825),(1395,2089320948503085798947426310479913),(1396,136351589965989),(1398,842268248611258432),(1399,990910679035838597),(1400,140203505017022),(1401,1148547662922703024),(1402,1148544912062808209),(1403,1026915284315185189),(1404,130856716443824),(1405,8117414157133615825029),(1406,17114685630),(1407,99139628415845147576156228),(1408,1058450378587480221),(1409,12752183431),(1410,93697912764109926076661782),(1411,247750820803390055008567647469292686180376),(1412,17047126135),(1413,2040009),(1414,16980385980),(1415,13208364209366676987945),(1416,1148549307223376006),(1417,136904701305013),(1418,1062977070509195409),(1419,1013430876934242449),(1420,16711876665),(1421,415961757322706005379592093700),(1422,16979959965),(1423,732891031327367254858969456648),(1424,16711999704),(1425,756688304644497463),(1426,8560226109437932511365),(1427,11474406286987721490454),(1428,302088503152022933081095053348),(1429,16711999672),(1430,99437395542479395497361416),(1431,846777897163530403),(1433,89766579425514300381904904),(1434,16980484140),(1435,742796666782169733297973993489),(1436,108203214751036998446268454),(1437,13208332683067693391913),(1438,51987610601501251000934425),(1439,1121496366599028761),(1440,16783288479585856710620094892066676758),(1441,616563659587973295451311218838),(1442,2810137),(1443,17114652831),(1444,128656552149046),(1445,1008892082800304153),(1446,12819038359),(1447,101167352037528),(1448,573066081850892548735194810884646171254792),(1449,16980082732),(1450,128656552132660),(1451,846777897162473512),(1452,99438428776358243396517924),(1453,19275915559573569796012425065751937032),(1454,3800421132487614603289),(1455,16711983329),(1456,2941237),(1457,93393356740225405496360968),(1458,12214788199),(1459,15705145408),(1460,5679545161548999289758971408359432),(1461,66497782988262836897218700),(1462,17114316911),(1463,17113669695),(1464,139650191515712),(1465,1139514621720625180),(1466,1139514621720789020),(1467,71939646569726222139637894),(1468,84628054292737532555853841),(1469,107598678076773038303813667),(1470,17114710079),(1472,1013431976714674336),(1473,16980484160),(1474,138554170245244),(1475,93696104717478324525588505),(1476,767558489993156387104572694550),(1478,732891939054749633958316810245),(1479,119686534126683053747281926),(1480,69521499670006186899742745),(1481,125906229436460),(1482,1071983718397567139),(1483,17114685662),(1484,107598678072269438676475945),(1485,119686534117683002794442758),(1486,136904567193764),(1487,100059383668761),(1488,1121496924677243028),(1489,693275741660924309344107044884),(1490,2393542236974530709961834781392904),(1491,123158724812825),(1492,8560329690579020873893),(1493,107599010100150317097525289),(1494,54503135050321405615291169881274523656),(1495,19608222461947780761275046981909266440),(1496,732891939128536614101915607048),(1497,2393581853172072248880866102132744),(1498,140203504656567),(1499,13245293721362440577094),(1500,65304613132084923109252828698909917188),(1501,1764762774112797123438590556241924),(1502,1008905833206161504),(1503,123709555318944),(1504,2941239),(1505,2231322579062277784232364159156265),(1506,8560302678878136598664),(1507,128654404575399),(1508,16980459741),(1509,140200484659367),(1510,17114194087),(1511,14056968488200189001778),(1512,129757943210201),(1513,11400637341586013569074),(1514,16980418785),(1515,16712007905),(1516,140203236565190),(1517,2393557092557860778727296989315092),(1518,16712007833),(1519,10367534088570737836054),(1520,9408699767387495653534),(1521,17047478433),(1522,1144053409278304382),(1523,2393596711475411674350242604179526),(1524,17114579055),(1525,16711999689),(1526,17113669727),(1527,139103792046297),(1528,140203706286303),(1529,17114710240),(1530,886400735498763035597200875593),(1532,1648386740300128302),(1533,12138489073641265348630),(1535,136354811256997),(1536,136904567087273),(1537,14966767767),(1538,230483558957223622893112604929533109661092648379793412),(1539,693272718829866426062650654728),(1540,127558718431428),(1541,16711606441),(1542,7564011842069960360093),(1543,139102986543292),(1544,32705069070837889595682308467531352703277084254244),(1545,287228687880555185774088364040),(1546,1139533857469857820),(1547,107598382910851808959569961),(1548,139103724937412),(1549,982954919004746136508650536964),(1550,11252811141231138619396),(1551,2393542236974530736996628698669078),(1552,16980385965),(1553,65288783480748355504734344),(1554,140203303690406),(1555,22972247214591635689095172),(1556,65289410679056260041703569),(1557,1148545463832084614),(1558,105015105847459),(1559,905319193217540233),(1560,108312969625734),(1561,1032479775680781190503667769380),(1562,16980476138),(1563,100067639099449),(1564,100066832883765),(1565,92369177747509),(1566,7969822190145161576581),(1567,17114652896),(1568,60755311621173496046141574),(1569,126455380893740),(1570,17114316975),(1571,125356406186101),(1572,77077839386373590229467290),(1573,70126146975193350909526149),(1574,8818602117611753029788),(1575,8560118007651766509701),(1576,99516675170438),(1577,12349530247),(1578,1035937872303824921),(1579,2231322579063310946032723608133657),(1580,2474746160557239868493734651248662),(1581,140203705983159),(1582,107900983327660189825122374),(1583,16711491641),(1585,2150185509078721673959301611405318),(1586,1116992775226073113),(1587,842274297670394025),(1588,127558852608166),(1589,1139539363417718836),(1590,136350314766485),(1591,136354811158693),(1592,15237474524030059462678),(1593,107598235323386771469148165),(1594,765078077844714621297160953892),(1595,139103993036973),(1596,35061247111296446449762324),(1597,93392729577952896121978905),(1598,110621361574204633092833325),(1599,900812295256481924),(1601,828761848581095557),(1602,130870057148278909912268836),(1603,12961311753935049406152310165994520580),(1605,6346382558636177530924),(1606,16644915404),(1607,128656552067116),(1608,9297969753445880012840),(1609,1148520721598955670),(1610,136903694557337),(1611,136904298537113),(1612,129208119943341),(1613,972888033719558289),(1614,17114579007),(1615,31133566412661804620914708),(1616,855786745148711066),(1617,31133566426172603503026198),(1619,1013430876397707424),(1620,1013424278857842845),(1622,140203504959646),(1623,1031427680908771461),(1624,7379517314305567694857),(1625,9408974512254606082150),(1626,1148547112965374128),(1627,136905171460262),(1628,136355348562149),(1629,1139539363417735222),(1630,16980222140),(1631,136903761911961),(1632,13171245515396144726036),(1633,1148547113099509926),(1634,99517413482653),(1635,837755296960454709),(1636,767577833691749969355138834457),(1637,8707800064226497896588),(1638,9408879910273145839760),(1639,123153289109600),(1640,11437427216151650689062),(1642,139104127189044),(1643,93392766444406249623830548),(1644,108202661339699891323461673),(1645,93091568047718511887687716),(1646,1134990675491168280),(1647,1044962120432017571),(1648,140203706286263),(1649,32644797613773472336879657),(1652,1035937876733141093),(1653,16980484300),(1655,8486403079599613861916),(1656,56826413320329801267052684),(1657,55617340003333672759754888),(1658,103367511405016790553763859),(1659,1144052858850623553),(1660,93089686439286747905204244),(1661,1031443075883933894),(1662,13134644787066249257001),(1663,1031423831544217732),(1664,1031432628711235718),(1665,93091568047714663261380649),(1666,93091014645395750912434212),(1668,138546988720192),(1669,12618036870511575359561),(1670,2776701422391878526533923755592001038060281929),(1671,139102986395821),(1672,136350314733717),(1674,37782547717562023912316964),(1676,136903694672025),(1677,125906229436456),(1678,1071984270166769703),(1680,9335061360394484817973),(1681,1117002665797935145),(1682,1117019164847710249),(1683,136351656124457),(1684,1630311),(1685,6789226070776797757576),(1686,136351589965981),(1687,1139514620110077996),(1688,1121515066551484468),(1690,1139509672307753004),(1691,139100771557440),(1692,138555109056565),(1693,846779545894019228),(1694,842272647731814548),(1695,1144052852273717313),(1697,9335119980316492890152),(1698,2941209),(1699,8560081976655523119113),(1700,2211045117290069552543043246432293),(1701,83567179145269),(1702,1139539363417530432),(1703,810740296265965593),(1704,136904298651829),(1705,1121499673456353428),(1706,732891031327407791653662302216),(1707,6899897527461856215068),(1708,136355079594084),(1709,810731500172943412),(1710,1116976274834137129),(1711,15906472109),(1712,118477608307068424572575750),(1713,136351589900328),(1714,1116991667996925993),(1715,1116985073611890761),(1716,136351657033785),(1717,8486322021404397543481),(1718,16980574396),(1719,732891938021731965830582026265),(1720,12215050385),(1721,59489240650537402473281080076882337830),(1722,842272647731642501),(1723,1121520015763636376),(1724,1121523865665069209),(1725,51346218560332230417144628113108705288),(1726,2072764),(1728,1121498023382646808),(1732,16980574428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472573,get4 s2472573 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472573 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285c43f89b11019 0x27e44bd480f9aa2 0x23443ee84eb101e 0x2ca232ec65d105a) (w 0x23f443588ff038e 0x203e69a88048fbb 0xe7a426c1c71a09 0x194c32a8d2f1842)) (q (w 0x23a6275886f11d2 0x103c2988c2110a9 0xd9402281c70caa 0x7ec4f98656881f) (w 0x1d9c32f84ae8caf 0x41c30586b703ea 0x103432b80bb1542 0xb3c20789110ae6))) (q (q (w 0x12fc02288e906ca 0x196c5848a310fba 0x2ccc58f440f8c86 0x34c44078575081a) (w 0x2d8c426465790de 0x2eca32fc1c70aea 0x197c4888573081a 0x14a423e84fd0cae)) (q (w 0x5e40bf83e50a5e 0x28c43ee84bf081e 0x190c1d884c509d6 0x196c32e8b091a9e) (w 0xacc60a440f808a 0x71c310865f1826 0x2e9c33b886d120e 0x19746a78045081e)))) (q (q (q (w 0x103c1ec87e6881f 0x28c459488d687b3 0x23540e3867711a6 0x353c1ec882d10ca) (w 0xec445286430cba 0xec60f78269012e 0x162460c8a4b0d5d 0x9a41db83b087b3)) (q (w 0x103e1b386548763 0x190e0bf80c50e05 0x166a32ac0dd1aa5 0xec22cdc38f1352) (w 0x3ac321465792ce 0x1f764db83b08cbb 0x1f9e07d83291ab5 0x2052407c67711f5))) (q (q (w 0x19dc47d88870cba 0x302c51186230cbb 0x24c466d48e9974e 0x29b44288705039a) (w 0x241c4438b1d0c42 0x3484167865d11f6 0x2294605867710da 0x1f745d387e711d2)) (q (w 0xec40f78269012e 0x13e440a465d8cae 0x221c0758a4f0c86 0x302c311880f0cee) (w 0x25c32e87dd174e 0x195c1d881ef04d2 0x7be5dd84b2812f 0x206c1d8c9d70885))))) (q (q (q (q (w 0x9a404b88f08c47 0x103a04bc0970cc6 0xa3c3784269808a 0x2a4c19e8d76881f) (w 0x20644d888fe8caf 0x123464d89f68cbb 0x163e2c789ee8fbb 0x2292407c67910d9)) (q (w 0x165404b48e99a2a 0x25e04b84c90c62 0x24c15380f71549 0x1e2a478c333169e) (w 0x1f43b5478b8752 0x12ba4bdc8551257 0x17646a149878e92 0x26a610789d08bb3))) (q (q (w 0x33ec2098bff14a9 0xd224f9c4c3091a 0x3ac48049f783be 0x151e04b85469413) (w 0x2a4e3298c7711d9 0x151e04b85470cc5 0x38a23cc1c308f1 0xc0c182820b0412)) (q (w 0x198e00187788607 0x2962557c5990c09 0x2bae34087970372 0x28ba584c1cb05c1) (w 0x20ca422c84506fe 0x2ca64808a2f92ce 0x2cc61918a5f1119 0x19a2599c5ab178d)))) (q (q (q (w 0x3646574acb9596 0x1224287852a81b3 0x13c403b815496c7 0x17ac4978099191a) (w 0x19a428587d50be6 0x1b3421141558cd6 0x19a42858b108d9b 0x13c44ae4b118cd6)) (q (w 0x172442b4b7f925e 0x70c64287648b93 0x335a5c5c57119fa 0x111c4ba4bf781d6) (w 0x23243e988ef191a 0x156420d83ea97fb 0xb1c4d34c158abe 0x5c428649a78916))) (q (q (w 0x2432630c7a51843 0x111263bc81d09e2 0x32f43288c818b4e 0x193a644c669190b) (w 0xbd227dc5d309f6 0x221a4fbc2f913ee 0x122652c89f0756 0x1c9c60a406780ce)) (q (w 0x122c0a28a668e4f 0x96c04c86d1057e 0x5161ad812d06b2 0xd2c11e82390c0d) (w 0xd2a11cc313062e 0x8f61898317047a 0x6fc4838c011069 0xacc024425b839a)))))) (q (q (q (q (q (w 0x13c45c04049813e 0x122e33385eb088a 0x1b46629832f0f51 0x1082533c3cd0621) (w 0x2f0459d4b2d965a 0x24bc2454b3b94c6 0x88a245c6670be6 0xec18148f191e2)) (q (w 0x19944994b818082 0x15e02b84329783 0x33aa219c62d0381 0x21e227dc64f09f6) (w 0x322243cc2cd059e 0x2c5260ac395079a 0x32ae2d785b91ab2 0x32323c0c5d30f01))) (q (q (w 0x28ec5884caf976a 0x28ec2fb8668997b 0x12443a545f78132 0x1f545bf8c8c8e97) (w 0x2645168c4496ff 0x17cc5bf8a2c988b 0x1f545cb86670cd6 0x8c41028bba96ff)) (q (w 0x3ec07b41a5834a 0x339658b8cbc99a7 0xdac452837f0775 0x1340f080228777) (w 0x1c0e0758702809b 0x2022673cad50aa1 0x122404c38106d6 0xddc4024ceb855e)))) (q (q (q (w 0x322c4204ced86fa 0x8f44d34c8b99da 0x7460e88c1a847b 0x195251fca3f15a1) (w 0x26dc4364655871a 0x2fde5fb894295a3 0x214260dc9b7110d 0x178c62b4ced936e)) (q (w 0x32743348cfb89fa 0x252413e4d058752 0x16e40e6897f1a0f 0x163446c89191226) (w 0x2c52689c5990b02 0x17ac1648b159972 0x345e3ea86691622 0x2b1c48c827d11b1))) (q (q (w 0x1f543348b110bde 0x25444a3830703fa 0x7344bf86f70dfa 0xea468b89130b72) (w 0x344c028890b1412 0x12e43c84d1f859a 0x2b141268037020a 0xf9c0d98913055a)) (q (w 0x1afc38a8a9112fe 0x1c1438489511262 0x347c4ea878f0176 0x242c2768a0906fe) (w 0xd1c69c82cd1a26 0x215c07d83b110e6 0xf9a3c8c88d123e 0xd4429f8d1f84ea))))) (q (q (q (q (w 0x2544387875d0e2a 0x16e430e83050e0a 0x2464489862b0a62 0xdfc2b685810b1a) (w 0x14fe32082d50756 0x1c2448c872d127d 0x18b453684bf17b2 0xeac50489010822)) (q (w 0x236444688a505aa 0x8545bb4d2193e6 0x85648c85ef168e 0x139c22685450a62) (w 0x192c12a827509b2 0x1d743ca835106a6 0x254c53687050e1e 0x232447787d51202))) (q (q (w 0x190416a83ab06fe 0x242c50488a50a7e 0x247c30e85b9111a 0x242c0998d211226) (w 0x2a4468f8350889b 0x2544498870f0e2a 0x1134439878f0e0a 0x22941d582d50c82)) (q (w 0x247c1bf8a090f22 0x113641d8857111a 0x2bac08280410d21 0x12d43a487010d32) (w 0xecc1da8c9d09fa 0xa12273c0eb00a2 0x2fc06384e7164e 0x3ac028840d1346)))) (q (q (q (w 0x139c61f890889cf 0x18c446984b911f6 0x238c3e485971616 0x26dc486886d118a) (w 0x139e32a8ced1836 0x142c00d88e51889 0x195c24589a50956 0x13141a1838d01ba)) (q (w 0x1ea441a8a7509da 0x139e22680fb09ce 0x1c3c548827506a1 0x254c14287051262) (w 0x19044b3886d11f6 0xeac16a89b7121a 0x25213acced1836 0x20e441b87050c3a))) (q (q (w 0x28c42c4862d14da 0xb543208343145e 0x20d453a8bd70756 0x211413a8825107a) (w 0x3ec22684e7114a 0x345c5e08a2c812b 0x301213ac7d516fe 0x2ff20e5ca910396)) (q (w 0x11360f3858d158a 0x24c44bf82751225 0xb343c78d130e0a 0x247c1d888731a72) (w 0x11321d8c88d1412 0x95412884b509b6 0x24641a88353081a 0x1c245ec870f0e5a))))))) (q (q (q (q (q (q (w 0x29b425f84110e0a 0x6140bd89010c5a 0x23641f18a0906fe 0x223416a8179136a) (w 0x113648f88a50c82 0x18ac29886cb0609 0xb542c0891909cf 0x139a365c61d0c82)) (q (w 0x139e30e864105aa 0x1b2c2738c2b1231 0x28243ea844d1226 0x22342768179136a) (w 0x247c1f183b1114a 0x54c3878120889b 0x31e43c780bb0e0a 0x113443983a11a72))) (q (q (w 0xec445282d50c82 0x13b41bf8a0907c6 0x215c446891f1216 0x48604a81791076) (w 0x187c54881b90395 0x6e60e6827c82a7 0x24fc48441cb8b72 0x1cb44bf890717b2)) (q (w 0xa1438287091262 0x12e447d841101d6 0x165c585863111a6 0x2b4402882cd136e) (w 0x306c676865507c6 0x11364db890c8763 0x9441a843b18762 0x1c14498870f02a6)))) (q (q (q (w 0x259c43688fb050a 0x238c3e488510c82 0xb544db890d118a 0x22944228c1b0756) (w 0xec60c2817b0762 0x2af42068a311071 0xfbc214882d097e 0x11f42b680dd0956)) (q (w 0xd0c364883309fa 0x29d4294852f0c62 0xec441a84ed098a 0x3ec04a81790242) (w 0x20f2090c831012b 0x21621d8c67912ce 0x103421944298cf2 0x21ac432887109cf))) (q (q (w 0x12d4206891a8cab 0x19a446d84fd0bde 0x1b2e1d48b0b193a 0x294c3bf8461132d) (w 0x3ac36544618b22 0x7d444e84b91206 0x18840e68cdb0dee 0x11860288461122a)) (q (w 0x2f6448d840d124d 0x1cb458588db0822 0xb344818a6d0e12 0xa14481479190ea) (w 0x73466d86f712a2 0x11843c889150c42 0x281c33c883d10ea 0x10a404a81210762))))) (q (q (q (q (w 0x2fc5754121812a 0x19e444742e585ca 0x336a04ac0950242 0x13ea090c621039a) (w 0x17bc2b443b189f2 0x1e3413e81fd11fe 0x1bdc37e8951128e 0x234431081cd0242)) (q (w 0x252214c41111fa 0x2cd432740958762 0x284a230c4f90763 0x9d227dc7d5065e) (w 0x257213ac90b0b1a 0x15a60cb89330cca 0x1f5465e858d02aa 0x242c27d82750742))) (q (q (w 0xb963cb82e484eb 0x20ec48f867904e9 0x19e44854275812a 0x247c422c4ed0f23) (w 0x31c43ad427584ea 0x9f420680e111cb 0x2cc25c88d90476 0x1dc5df84851232)) (q (w 0x17bc0cb84930592 0x24043348cbd195e 0x16e469c87d5079a 0x247c27d8873039a) (w 0x15a211dc90b10ae 0xb3c0aa8cbd1a26 0x242c11d88a50742 0x13ec4398d390faa)))) (q (q (q (w 0x244c33c8857123e 0x25441d891f04ea 0x36220aac91f108a 0x302c0aac15509f2) (w 0x2f5c51b423b812a 0x29d451b42758b12 0x122a242c3330743 0x10340fa84af09fa)) (q (w 0x9f4419875b097e 0x1ea45858945105a 0x20dc30e85b900a2 0x28dc242882304ea) (w 0x9d4242882315ee 0x55404a823b107a 0x55460588208477 0x193a11dc23b012a))) (q (q (w 0x182441c448b8bb2 0x13ee585882d04fa 0x188417186fd128e 0x16bc245883715ee) (w 0x208c27c82cf0c9e 0x19344528a0d1816 0x2540aa823b182a 0x55665c854c812b)) (q (w 0xab41238bcd044d 0x1c5408283e7006e 0x12fc20684330d6e 0x223450485551202) (w 0x345c0aa83a911b2 0x24640f3858d158a 0x157a0aac9f314a2 0x1c2c36783070c32)))))) (q (q (q (q (q (w 0x8ee31587490e8a 0x5fc33c81551215 0x206c48f885706fa 0xc141d48d168abf) (w 0xb34028890b1412 0x3144a186f712a2 0x21cc69c86790b1a 0xdf448f888d0abe)) (q (w 0x157e42b80951036 0x31645ed863f0a11 0x1a443a78681017a 0x2f7c08245698d56) (w 0xbf410485690082 0x240425f840d0f6e 0x23bc3e983b3076a 0x282432d817f1192))) (q (q (w 0x33ec33542fd8c56 0x4e432545698cd2 0x1d242f381630c7a 0x103431584b518ae) (w 0x257405184688bb3 0x199c3b88c8d0bf2 0x1f546228493172e 0x1a9c0ad85d909fa)) (q (w 0x1041f7867d0eea 0x404082853d017a 0x70435b875b0f26 0x5fc46488ef0fa6) (w 0x282432d85b906fa 0x3c17e862b1216 0x82c206861d0a62 0x12fc2b687b70412)))) (q (q (q (w 0x229448c88d91202 0x5fc29f85810b32 0xdc4dc453f9412 0x1d6c08283e704fa) (w 0x18ac0e086b70e2a 0x1edc0fe840d097e 0x3c48082fd0ade 0x16e41be817f0ade)) (q (w 0xbf62988a090c3a 0x12a44e28241047d 0x104c3ee89bf085e 0xbf446c848d0986) (w 0x14fc48580fb0aaa 0x242c29f82151036 0x19e440d888d0faa 0x157c4898857012a))) (q (q (w 0x1a40334215923e 0xab4480827b097e 0xed401b81fd0496 0x3fc08083070766) (w 0x1afc3768a090f1e 0x1bdc37f86fd12a2 0xb3409081cd1a26 0x21cc1a38051018a)) (q (w 0x244c2dc861d042a 0x247c0bf837d0abe 0x23bc42b888d1036 0x2052033c09501f6) (w 0x3ac140406997ae 0x250c37f86bf0202 0x187c034817f018a 0x18c44ac84b915a2))))) (q (q (q (q (w 0x165c03442158b22 0x8fe5eb88fa80d3 0x3ac08084b91139 0x1bfc35f817f047e) (w 0x2b4411fc0c51286 0x8542cb8959188e 0x11340348c1b06fe 0x19c33c821599da)) (q (w 0x2d143654241812a 0x240c38180eb1746 0x21d425c8051018a 0x223c40e8967113a) (w 0x25410a81890482 0x32b4476406780ce 0x283c348864f02b6 0x2e8c06180bd0d02))) (q (q (w 0x23bc3e984330d6e 0x82c26085111192 0x103424087b70412 0x246446c890101d6) (w 0x22342b685810b32 0x17ac05842159036 0x13d44768a0f149a 0x48c35240b19b12)) (q (w 0x30c02482418a06 0x1c2435f8ba3020a 0xeac16a82af060a 0x3ac316817f1362) (w 0x24040588417097a 0x23bc10a838f114a 0x206c2bd8511111a 0xbfc59c40499ada)))) (q (q (q (w 0x10420c83030202 0x16144a887670d7e 0x1bdc37f800f1542 0x18840e685310982) (w 0x244c48c88d90242 0x15b42c685810b32 0x5fc1be88c911de 0x2c606282cd00a2)) (q (w 0x244c0d989fb11b1 0x246409082e11346 0xea435c89ed1262 0x3ac25e87031746) (w 0x21cc06280b11202 0xdf4446857b0092 0x2402024c81b02fe 0x85645280b19362))) (q (q (w 0x19c04a804910ad 0x13f467784b48093 0xa141d48c9d13da 0x48437b895103ea) (w 0x204c0758bef102e 0x322c40284b900a2 0x2c2c4b38597113a 0x264a140c803100e)) (q (w 0x40464e86b709fa 0x268c48442fd8e06 0x23ec469842501d6 0x16443188bd70992) (w 0x241c310823e8607 0x314181859717ae 0xbf211fc17f15a2 0x314075862d02fe)))))))) (q (q (q (q (q (q (q (w 0x16445f786308607 0x23fc29a8726884b 0x27b4071868b0bc6 0xea41d982ff0cd2) (w 0x39c46188df0f8a 0x16bc57988fe81c7 0x27242148b81055a 0xec020810101c6)) (q (w 0x2a844a887670d7e 0x18840e686f70dfe 0x14416680c50242 0x23f446f88c311a2) (w 0x12e41be817f10d6 0x225c43840e38c62 0xea464e89ed09fa 0x17bc68e40e78c5a))) (q (q (w 0x7d407386550602 0x2194075841112a2 0x19f4104899881cf 0x27b435384fd10e2) (w 0xea41d983b5193a 0xbfe43188670f5a 0x16cc2d2813704f1 0x315c3a485e702c6)) (q (w 0x1df43488503096a 0x91c34486810366 0x10343db81fd0412 0x3ac31685310ade) (w 0x2d5209bc0bd0186 0x21c42f78a4b08b6 0xf9c15682af026e 0x2f401b804105fe)))) (q (q (q (w 0x1c545d181050186 0x21bc07386b70dce 0x1eb4433886310ca 0x196c07180eb0606) (w 0x104425c842502fe 0xdf42cb86310992 0x2fd2071c37d047e 0x178c44585310ade)) (q (w 0x155a073c66913da 0x15bc206827d18fa 0x4dc61f888a826f 0x2eec34585350efa) (w 0x39c1d483e7055e 0x251c38c810101d2 0xec02087670d7e 0x1bdc37f86fd126a))) (q (q (w 0x18840e682e11826 0x2fbc43f88851112 0x144402880c50972 0x21742cb889d1616) (w 0x21f43d888811836 0x5fc32d837d01c6 0xc0c42740e392ce 0x2104421889d0972)) (q (w 0x254140896701c6 0xbf2024c0670092 0x18f4283406781d6 0xed426e85d90c96) (w 0x1a0458d84ab0efa 0x14f41f783f10d12 0x14c41058209001e 0x20dc3db85b90c3a))))) (q (q (q (q (w 0x20ac31889a50ada 0x3ac1be817f0f4e 0x2ec585882d097e 0x131451b40e3817a) (w 0x404082804101c6 0x10cc35b875b0f26 0x12fc2538839081a 0x20b4419841101d6)) (q (w 0x196c41d88251616 0x124400882102fe 0x2fa462b40e3812a 0x2c6c0ad85030a1a) (w 0x14c4288820b0412 0x15b441b87eb0f6e 0x20b44198631134a 0x1a9438440e79616))) (q (q (w 0x34145c381230a06 0x82429888a51636 0x1edc41b859b0416 0x30c2b685890c5e) (w 0x208c0828041017a 0x10cc35b8101018a 0x20b425f80eb081a 0x131441a817f1616)) (q (w 0x4e428c41379076 0x1d24302816308fa 0x140c62b84b50bc6 0x8241f38b1b055a) (w 0x14c43db8d050416 0x4dc5f7883719d2 0x10407384c5106a 0x40408280c3017a)))) (q (q (q (w 0x10cc35b87150eaa 0x12fc2538839081a 0x5fc585882d0822 0x20cc07586c91076) (w 0x321433340e7904a 0x2c3464483d10a1a 0x39c41e4137871e 0x2004410837d01c6)) (q (w 0x3122024c0950092 0xf3450f866902da 0x272c1978637074a 0x22944b5891281c7) (w 0x13743b88bb5196a 0x326c57a841281cf 0x163465a8b1482c7 0x150211fc4930592))) (q (q (w 0x2a1425784190836 0x1bdc0fa8051097e 0x9e617086fd128e 0x73413c816311b1) (w 0x149c27e823f1226 0xb242498cab01ce 0x31448087d5197a 0x85c2c340e79036)) (q (w 0x73468382e082c7 0x1abc60442799226 0x32ac11f82788503 0x58c48c8cbd0592) (w 0x39c26188d90822 0x3140bf837d0faa 0x34e433c890b1036 0x12407d80e310e6)))))) (q (q (q (q (q (w 0x247c04a88571076 0x18dc62889ea81c7 0x39e3ea80fb065e 0x17ac0b1c8ed1b11) (w 0x39c6b6893d0cd2 0x12404a883b01c6 0x39e27e84b481c7 0x2bdc2dc8cc109f5)) (q (w 0x187c41089a5106e 0x38c6058048847f 0x38c242804884f3 0x8fc262883485fb) (w 0xbf441180c50cf2 0x254400882106fa 0x2d3a11fc0e304f2 0x2e8217ec333133e))) (q (q (w 0xccc5a781ab0936 0xbfc58982fc85ff 0x106e07d830392ee 0x19a433585ab18c1) (w 0x171c328893d073e 0x122c2ee84eb159e 0x2a9c3cd44258836 0x40441c893d01c2)) (q (w 0x16bc25e84a70ca2 0x13ec3f5882d0822 0x200406288331616 0x208c41b862115ee) (w 0x1bf43b386bf128e 0x2bdc17086f70dfe 0x106c41180c5084a 0x5fc1be823f107a)))) (q (q (q (w 0x25413c88011042 0x2612024c0e30092 0x260c24a409583be 0x181c1ff85f3044e) (w 0x154c30084030a9a 0x77c4bc85d10b1a 0x1abc2a840e3858a 0x8fe0628942844f)) (q (w 0x38c0aa817f0129 0x15bc2b440e38776 0xea455f89190a62 0x1bd415d89b082ab) (w 0x1045558681114a 0x41405d80c3017a 0x82421986b70202 0x1fc43db840d0416))) (q (q (w 0x1f4c139856d0b02 0x5fc0ef80eb1192 0x12fc024883b012a 0x7f46a381048187) (w 0x15bc21987b70d6e 0x9e625f80eb081a 0x30c13c8abf1231 0x240444688d90822)) (q (w 0xb1404a817f03be 0x1f72061c0491076 0x2b8457187710826 0x3ec061848d0986) (w 0x20ec16280950266 0x38c48987910092 0x25648f80491076 0x30e1fa803b1659))))) (q (q (q (q (w 0x2f40208c1d0575 0x1c54080810507ce 0x3ac31681c10d6e 0x172071c4bf02fe) (w 0x17442c68a05129e 0x14c42b4405d83c6 0x5542b685810fe2 0x7f43db41558752)) (q (w 0x90c2b685810fe2 0x136c25841df849a 0x19041a9812b03c7 0x206c27685bd114a) (w 0x5ec0c4890b0c86 0x77c01b810502f2 0x6cc0de86810d8a 0x1c3c35f872d05c6))) (q (q (w 0x2ec06380bf1262 0xa144ea87050e12 0x12fc02e891302aa 0x1f4c07d88d90822) (w 0x2404075862d1192 0x187c166837b058a 0x130c2768a3e80bb 0x209a0aac599091a)) (q (w 0x206c0aa890b0312 0x24c435f8943018a 0xdc18387050e12 0x1f54122824d03fa) (w 0x166416680eb0c5a 0x2b1c588879082ab 0x29b418383a903fa 0x6cc66d86f712a2)))) (q (q (q (w 0x18b43ea805d02aa 0x124162890101d6 0x187c166837b1076 0x3ec04a8873068e) (w 0x27fa02ec88d123e 0x188446c89130b26 0x3ac38189d5097e 0x229406283ab1202)) (q (w 0xd8c1cc839310e6 0x2c7440d817f1526 0x20ec024888d00ba 0x3ec19783c880bb) (w 0x323407b823c812b 0x19ac65e85eb0a16 0x32320aac7d50cd2 0x2574570866515ca))) (q (q (w 0x55465e81970926 0x1e4427682c50faa 0x17404a80fb1036 0x8e20aac0491076) (w 0x32bc24985d719a6 0x1f5407d8cbd0a16 0x9c20efc66b012a 0x17cc1d18c8d0bae)) (q (w 0x19a465e81df0bd6 0x77e16280950faa 0x4cc1d486791216 0x20ec02e891f02aa) (w 0x48c20742398092 0x1c641a8835307ce 0x259437b89350e1a 0xf344528641059e))))))) (q (q (q (q (q (q (w 0x9cc65e81df0136 0xdec47787d50fa6 0x5540bf80c50266 0x20ec02e809510e6) (w 0x8e433c890b0092 0x1d6454e4095923e 0x244c26086210a32 0x13f42cc858d11b2)) (q (w 0x17ac5cb847d0c02 0x1374476890b15c2 0x1754162864f126e 0x2c7440d80c502fe) (w 0x21cc5498393114a 0x12402e80951282 0x335c4a1405d9076 0x287c1c886b2812b))) (q (q (w 0x2042324155879a 0xa3c12b82bb0876 0x19f4379835312a6 0xd440d386810dca) (w 0x336c16686410e1e 0xeac14287051262 0x78c23240818c3e 0x26dc4b3880e834f)) (q (w 0x259c43a41df80ba 0x24520efc05d03be 0x1e120f1c61f0c42 0x227402e423980fa) (w 0x30346af843e847b 0x8e40f082c50487 0x1dfa11cc4c50722 0x8f403e82390cf2)))) (q (q (q (w 0x90a11cc04900ba 0xb1411c824383c2 0x23ea11cc0490722 0x14403389030cf2) (w 0x19e403440679696 0x17403380c5103a 0x19e4443406783be 0x12e40338069911e)) (q (w 0x8e402e823d098a 0x8f64db805c8473 0xd4c0bd81bd034d 0x1c3c396808105c6) (w 0x1c2406380bf1262 0x3ac1428c790e0a 0x23ec46287c9120e 0xeac02886410cf2))) (q (q (w 0x6cc13c8cb28103 0xa14382893105c6 0x240c48a88db0312 0x19c0998081121a) (w 0x21e445282730756 0xb142cb82390d0a 0x78c5858ba70822 0x12402e823d036a)) (q (w 0x302c11e806903be 0x34ec628406780ba 0x7b423b844300d3 0x4cc6ab40818716) (w 0x82407141a784e6 0x14c468280c30416 0x2c8441c840d0f6e 0x1e9c415804904e6))))) (q (q (q (q (w 0x20f41c0817f01d6 0x1314318856d00ce 0x20dc41684bf00ba 0x69c40087a90102) (w 0x17432b80670092 0x20f44198a3701f6 0xe82061c067104a 0x17407d80c30686)) (q (w 0x172061c067107a 0x38e033883d04ea 0x9cc1c5833316ad 0x10342988be6834f) (w 0x17bc25f883919d2 0x19a441684fd0bc6 0x1441e68b0b0cd6 0x38c41b81a71046))) (q (q (w 0x17402480c31066 0x9cc0f240c380ce 0x27c603882c81c7 0x48c14786f11436) (w 0x124139817f1362 0x1afc07587a7105e 0x1c3c1a983510e12 0x20d426286410e0a)) (q (w 0x20cc16a8a6d0cf2 0x22941b588250756 0x174033883d0186 0xd0c0718800834f) (w 0x19e441a8a75034e 0x20f402e804901f6 0x2b5425040e380ce 0x20f4242805c834f)))) (q (q (q (w 0x33920efc0e300ce 0x1ea465e81970f52 0x38c02e84ed098a 0x19c41e8a3700ce) (w 0x1bc44c8831683cb 0x1e6c2ab81fd0536 0x26942b688370a62 0x103441a84c50c62)) (q (w 0x10433c80e101d2 0x129c55081011072 0x2c2c4168411097e 0x20bc02e804904e6) (w 0x38c419836b0f4e 0x5fc167861f00a2 0x1bfc35f86f70ece 0x3144b289350e32))) (q (q (w 0x30c45281e51002 0x19c0ef8823107a 0x180427a86dc80cf 0x17542cb82c50c9e) (w 0x19c024805d0187 0x17ac5f88b9680bb 0x24dc27a8acf03bf 0x19c02e85d50c9e)) (q (w 0x2b2c3d2405d8092 0x11cc04285e680cf 0x7960e38232810b 0x32a20f6c1ab0621) (w 0x8dc0594239891e 0x28ec0d581f7046a 0xbb4189831518a6 0x5440ac86fb072e)))))) (q (q (q (q (q (w 0x314c4f28314846b 0xcbc36889ea846f 0x88a11ec0dd0452 0x2772122c08b094e) (w 0x2d3c122819f02ce 0x320a122c23d0666 0xccc6294257865e 0x2302138c9d10012)) (q (w 0x13e4276849712ee 0x15442d38ce084eb 0xaee37d815084f3 0x110c06c8b0319fd) (w 0x8a176c38d079a 0x4c40a4808900c6 0x8c0cb80628293 0x1c465e406382a2))) (q (q (w 0xcbc54c814900c6 0x37406c82ed0662 0x18e20381f104ea 0x10b42228a7b0045) (w 0x101c2a784d704f2 0x101c0f884ab00c6 0xccc13a80dd0012 0x17e433440638662)) (q (w 0x15ac152826e81b3 0x87420881b11986 0x3642a7414994aa 0x9d450a40d98aa2) (w 0x28ec5e5831683e3 0x19e44858197125e 0x247c3ea88bb043e 0x9e60f883330662)))) (q (q (q (w 0xa960f883331181 0xa940ac82390035 0x329a11cc0dd04ea 0xe345b5801b014a) (w 0x9d406e80890472 0xa9465e8279054a 0x15aa052c3330faa 0x24642f786690616)) (q (w 0x2c7c36c875d19fa 0x2a6446c8411008a 0x215c15986791216 0x37448980a51a5a) (w 0x1fec197883b0632 0xccc0f888bb123e 0x16a413740a58662 0x3641e9830b0362))) (q (q (w 0x1f5403181dd0aa2 0x2943cf82ed0666 0x26c51d831681b3 0x8c407081a503fa) (w 0x7d437084b30072 0x103421087290e62 0x23646928045097e 0x1a8406c83ef07fe)) (q (w 0xacc48081491232 0xbb4031885703ba 0x20ec18c80a50f3e 0x23bc3ea88bb065e) (w 0xccc19887fb1192 0x2c7c538854080c7 0x15d415981c30b72 0xf4c49788c0814b))))) (q (q (q (q (w 0x8d411e81f703da 0x9d400d840908ae 0xe5c1cd838d18a6 0x18c17b802105ea) (w 0x30a407b40d981ba 0xf5451d83150932 0x37417b81ed0356 0x30c40a4c06318a6)) (q (w 0x18c17b8c5301b2 0x5240fb40d981ba 0x8417a83971382 0x36406e806305ee) (w 0x3dc1e9818c81b3 0x7dc11b81ed02ce 0x102422b8235047a 0x314c13a80d90036))) (q (q (w 0x8417a8397071a 0x340406e806305ee 0x18c62980dd05ee 0x5b44fa813081b3) (w 0x29d4266824502a2 0x7dc00c84ab071a 0x262c4f582f5072e 0xbdc629827501b2)) (q (w 0x5420a4c0dd00c6 0x59e0c789f502da 0x4c407b88cf02a1 0x452098c4d702ce) (w 0x4c2086c10d0576 0x6408684110292 0x27ac1cb81f70026 0x12ac17b8c531316)))) (q (q (q (w 0x18c17a838d01b2 0x2302009c0dd04ea 0xe6c00984c91532 0x9d406c84ab05ea) (w 0x2302009c0dd00c6 0x6ac5a784c7099a 0xe6c06c84ab0026 0x9d403182f505ee)) (q (w 0xeac2df401381ba 0x366611811a80c7 0x2d9a086c20f03a5 0x2182098c5c10b9e) (w 0x337a0a4c19300a2 0x126c4d241678822 0x74e5d188b2831b 0x13ac0eecb830c9d))) (q (q (w 0x6360c688b683e3 0x7de06284f91015 0x8c619988f1169d 0x1c0417081f7149d) (w 0x8de1ec88b8846b 0x14e45158589175a 0x11454242398e62 0x1e941508c92847b)) (q (w 0x9be02e87fa848b 0xb8a13ac3fb0889 0x9e616781cd06da 0xc741038add14b1) (w 0x7e2152c1bf059a 0x7e6124824b058a 0x17a124cb710325 0x2d7445c405f9ae2))))))))) (q (q (q (q (q (q (q (q (w 0x1fa46bb8b21115a 0x2f3c325424b9052 0xbb62b388b88577 0x20a20a4c96f0291) (w 0x1e1a1a3cc5f173e 0x1e242e28289058e 0x26ca163c7bb16ce 0x90e03e83910486)) (q (w 0x71c02284c11509 0x302c5858829115a 0x1bfc35f81d28727 0x22dc1c9887b1286) (w 0x352c30f8181173a 0x21844058adb0fd2 0x191406f80db01aa 0xe8600f801d0176))) (q (q (w 0x22dc51585890aa5 0x2ec0e9880a8777 0x21ec4308d4b0fd2 0x74c37c894283a7) (w 0x352c0c0839310f6 0x188432c80bb0fd2 0xeec06d880b10c2 0xe8445e801d003e)) (q (w 0x2f120e9c0df01aa 0x7c445a43a18b2a 0x133c1d041f183a6 0x3fc4fe87888743) (w 0xe8c1aa831701c2 0x16bc423828b050e 0x29cc67e81fd055a 0x1a4c4a3822f0466)))) (q (q (q (w 0xb8437f86fd0d7e 0x20a41a181c7008a 0x22e42b78bd70b2e 0x28c453a87e91a96) (w 0x2ec26280db01aa 0xe844568017003a 0x4400f81d3116a 0x4616f81f1117a)) (q (w 0x7c400880db15b5 0x4406f88608023 0x445ce88b68023 0x19d2008c01d003e) (w 0x26dc12540178cb2 0x76262887b1166 0x1cf200fc65908b1 0x3a41f880a1052a))) (q (q (w 0x155c08184210846 0x1d9c35f86d30d26 0xb8437b86ff0dfa 0x1442b78531150a) (w 0x103425f8045038e 0x2b6c576801e8143 0x3fe00886590d0a 0x3fc0e9c0a11165)) (q (w 0xccc60588611052 0x29d445c8319003a 0x2ec3dc88af1462 0x1fa45af88b70a22) (w 0x296c20c8542803b 0x71c3108531193e 0x1bf44a386930aea 0x28c445c41f1951e))))) (q (q (q (q (w 0x258443d8c3903e2 0x25bc64b88611052 0x2ec5af88b7003a 0x5241a18632803b) (w 0x22e42be80f305be 0x21ec20b882903e2 0x104410889b281e7 0x7407984170022)) (q (w 0x3fc4a141498176 0x84631080bb0dee 0x8442198a830fd1 0x7445a84bb081a) (w 0x3cc0a488b91166 0x3ce43d801d0176 0x22fc17786531a11 0x2c8455f8633094a))) (q (q (w 0x22d45ae88b90afa 0x25bc3f4887b003a 0x5244b388288293 0x3cc43088b30822) (w 0x35143cd40f3882e 0x22e40fe86c10293 0x3742be8b4f1016 0x22d405d833312b6)) (q (w 0x20a44b087e9003a 0x84645980f31816 0x2eec36a820d18e5 0x26cc14881a30d22) (w 0x251c08181e5045e 0x1bfc37e86bf0d26 0xe4c170817d030e 0x84443080ff038e)))) (q (q (q (w 0x1ee445788ab1166 0x130417d80110176 0x1142ba801d116a 0x25843f48c0b1052) (w 0x126c58c818d01e6 0x7625388b88023 0x19ac1d483cd1991 0x3fe26488ac81e7)) (q (w 0x460088b0b1159 0x90a0c6c6590d09 0x29ca106c847139e 0x144298857118ba) (w 0x7dc5d1880a8423 0x19ac0b8835a8487 0xa220b8ca2d188a 0x2d9c3c482bf0b8a))) (q (q (w 0x5640a784f1025a 0x1f40ca89b300f6 0x19643428adb003e 0x218400887bb06c6) (w 0x1e0c423424b92de 0x67a143c1b3037e 0x269c0ac8157025a 0x26cc03d82c709ee)) (q (w 0x22b43f48b5d10f6 0x44266819f80fa 0x7c56d83630c62 0x18c426286590d0a) (w 0x8e2144c9ef1166 0x192a11ac045046a 0x1e642d784230a2e 0x1bfc49a8d7b0da6)))))) (q (q (q (q (q (w 0x15cc167864105c6 0x35ea11cc61f081a 0x3cc45f41318262 0x7d425784fd0a02) (w 0xfe4210872912a2 0xb4c063867b0e3e 0x4c417182e105a2 0x1443dc88ab09ca)) (q (w 0x187c29c840d0ae6 0x3ce02282391126 0x155c280820517f1 0x1d9c61984af0ab6) (w 0x144394872b03ea 0x108423f83f88473 0x1ddc38f82390846 0xb4c06387970cf6))) (q (q (w 0xb8c170861905a2 0x187c022840d0ae6 0x8d445e80f30262 0x12e43dc88ab0a72) (w 0xa2445980450826 0x15544f788ad0c62 0x80410281ee81e7 0x251c59c8a9718e6)) (q (w 0x1bf40fa87670da6 0x15cc02886f70dfe 0x67a098c531081a 0x16e440588470722) (w 0xb3c54a80c51126 0x22ac09882e305c2 0x22b42b984b9115e 0x67e31087e9116a)))) (q (q (q (w 0x3140fb8a211125 0xa2e17182e1059e 0x17943698a971775 0x29cc10887630a26) (w 0x139426f89390b62 0xb4406388bd033e 0xb8c170828b0c2e 0x22dc310813105ce)) (q (w 0x22bc45587e901e6 0x14425c80110f72 0x15cc14488b3081a 0x22d44f788ad0c62) (w 0x67e29b808481e7 0x156c2ae8a97052a 0x1bf43b386d30d26 0xb8c07786f70dfe))) (q (q (w 0x14410382cd0f6a 0x3ca144c40d0ae6 0x18c42628631099a 0x71c14388b681e7) (w 0x3fa079c0f3050f 0x25bc3f488b316ba 0x21844ad887b0c62 0x15cc6b740f381e6)) (q (w 0x2dd46a686528523 0x2afc45c42959016 0x15cc11b88b685a3 0x132420888ad0aea) (w 0x18c431983371052 0x317c61d42378ada 0x13f444b88b88727 0x29b41d4866b13da))))) (q (q (q (q (w 0x3ac25f895103ea 0xe8e310897c8743 0xe8c41480c3108d 0x1bdc1db88b712da) (w 0x14443d82cd0742 0x7ea061c0fb0726 0x1b4c45a842107de 0x71c14586ff0262)) (q (w 0x3cc2c488b70c42 0x20a445c8045081a 0x30c11b8c0b094e 0x22ac4598411097e) (w 0x4407d8393115e 0x2d7400e40c3882e 0x21ec41488b30822 0x2e7c3f4401d915a))) (q (q (w 0x352a11bc96f12b6 0x3cc11b8861099a 0x8de59588b91052 0x15cc3cd8ab5045d) (w 0x31cc54b81ee8743 0x1db43ae86d30e5a 0x2a5a0f7c0510ed2 0x318c3488ac31576)) (q (w 0x31cc2a185a10d02 0x144298857314e6 0xeee20681c70c42 0x155c1dd8a8b0eb5) (w 0x14c42b9889903de 0x4c4173840d00a2 0x1141d08201040a 0x21ec53a88b5038e)))) (q (q (q (w 0x13343f48d4b16ba 0x22bc45588611166 0x2cac45c88290f72 0x8dc2c488b70972) (w 0xeee4b78b4c83df 0x1404154866f117d 0x3434188822309fa 0x22dc45a83bb03da)) (q (w 0x2e845a184ad0b12 0x22cc5ae887b0022 0x20a445c896f0fd2 0x2cac456823703de) (w 0x7be0e28635098a 0x7ba11bc0c51745 0x90c52741ef929a 0x1c2c51e88931446))) (q (q (w 0x103425a87490d32 0x12e402883d91172 0x140407584170822 0xcdc43d84c5116a) (w 0x22fc2cb86310632 0xcf443086590186 0x22cc0f789bb0fd2 0x202c51188928487)) (q (w 0x2544ea81810782 0x9e43e18a3c8553 0x288c1ce8893108e 0xaa406281f71016) (w 0x22d412188b70c42 0x196406188bf098a 0x12e419e88610632 0x22cc07585970c62))))))) (q (q (q (q (q (q (w 0x26ec3f4833710f6 0x19cc45a40c383de 0x165c31884c50487 0x251c13e82d08553) (w 0x7344bf85b90dfa 0x321a1ddc61f059a 0x10342b782090902 0xa141838abf1172)) (q (w 0x1443dc88af1156 0x412142c0eb059a 0x11921e0c041030e 0x103425a8ac30a06) (w 0x2e6c1a98abf1172 0xb8c0de86810782 0x24c438786bf0e5a 0x190414287050e12))) (q (q (w 0xeec10688930d0a 0x131445a82a9117e 0x31405f80c71016 0xc643dc88af1156) (w 0x165c31884b900a2 0x3ac20b8411059a 0x1fa419b887b1166 0x30c45e861f1376)) (q (w 0x6f60f7833d10c2 0x259445c84e70ded 0xa1643d8893157e 0x202c56d81810129) (w 0x22fa154c8bd0c3e 0xeee1dd83c98ce6 0x1a141428a2913a9 0x187c43d80eb1126)))) (q (q (q (w 0xeec1064285917a 0x104425c88b50552 0x1fa445980eb082e 0x6f414284c5117a) (w 0xcdc43d87e90632 0x26ec2cb86310972 0x30c20b84111166 0x6f60f7833d10c2)) (q (w 0x19cc4a88b89078d 0x5f40c3820d8dee 0x14404a894313aa 0x225a04ac61f059a) (w 0x19ac45c872d09fa 0x22fc1838bd90e12 0x8340a983c30532 0x22bc455817d030e))) (q (q (w 0x3ac16680510f72 0x279c123417d8752 0x414348803702b6 0x8ec34c81fd0416) (w 0x13f420684b50e92 0x19a433588b90bc6 0x22bc1e288bf17b2 0xea407587bb0f72)) (q (w 0x2bac1e0867d0366 0x1c0434c82091522 0x13f425a87490476 0x5f4334866b0bc6) (w 0x22e420680510752 0x25406380bf17b2 0x22bc3dc80eb069a 0x3ac0288c1f1156))))) (q (q (q (q (w 0x2565ec88b9081a 0x2b0c36285030255 0x1cb45758353096a 0x2fc06386f70e1e) (w 0x10cc3828709018a 0xb34028878f13aa 0x2fe320861f01d6 0x39e0fa80e70cd5)) (q (w 0x1440a983c10d6e 0x39c37b415381d6 0xea41de83bf02a6 0x103404a8893017e) (w 0x19cc45f8bd91172 0x131445a81b5108e 0x22f40de88b7002e 0x22cc20880eb0186))) (q (q (w 0x1ee445788ab082e 0xcdc43d87e90632 0x12e419e886100a2 0x7bc4dd85970c62) (w 0x5e2cb863101fe 0x18bc65f80f305a1 0x5c41481ef0632 0x10343c58b3a812b)) (q (w 0x22b445982cd0f76 0x15f42ca88b71172 0x92404a8631134a 0xc6443d83430496) (w 0xb7c00b882903de 0x63432c8adb003e 0x1d430782c6817f 0x1f43dd87871366)))) (q (q (q (w 0x1e1c4d38b668187 0x3cc45c8c990f76 0x2b6c05f80c30c5e 0xd8c32c801f031a) (w 0x5c41481ef0632 0x1a4c4a38c10803f 0x14c437b86fd0ece 0x22e445681c712da)) (q (w 0x16242be8595116e 0x25409d40bf8ada 0x21ec1a180bf0c62 0x5c41481ef0632) (w 0x316a04ac01f05be 0x269c3c340bf8bde 0xd840b3826c8187 0x30c22083cb025a))) (q (q (w 0x42c13640e78f76 0x90a07fc36102a2 0x9b41ac814316c6 0x3fc45f841119be) (w 0x30c073809900ee 0x22e405f84f70f76 0x5c414862f01e6 0x25422081ef0632)) (q (w 0x22e42f880110c3e 0x5c414862f01e6 0x31a203bc1ef0632 0x187c04a80770616) (w 0x20a431780f31172 0x15840f78319002e 0x3cc45c84c90822 0x5c41483190c5e)))))) (q (q (q (q (q (w 0x10345ad407783de 0x12ac45983ef097e 0x71c298804509ee 0x165445b88b9115a) (w 0x18c42b685890afa 0x5c414801100ee 0x187c04a83390fd2 0x1dec11c407783de)) (q (w 0xb9c6028001152e 0x13b445a81311132 0xfbc1fa84ab09ba 0xe84102820116b6) (w 0x22bc45584bf081a 0x71c30f80510f72 0x22b445980450a62 0x15f42ca88b71172))) (q (q (w 0x44318856d0b12 0x7c00b88290632 0x187c04a83390fd2 0x292c5b3400183de) (w 0x3cc45c84c90822 0xc6403b80010c5e 0x600b882903de 0x60008d371179)) (q (w 0x13ac35f86c11169 0x1fa40fb828b0dfe 0xc6431080950672 0x7c00b882903de) (w 0x22e42518c1880ef 0x22dc2c4863101e6 0x7bc18c88ad00ee 0x202c58580171052)))) (q (q (q (w 0x11ac42340778002 0x30e0e381bf116e 0x20a4061807703b9 0x74c45c4077802e) (w 0x22d45af88b71462 0x1bfc45686bf0d82 0x1fa406282e11616 0x22f430f80950672)) (q (w 0x22bc000880b00ee 0x20a4143801f0f72 0x60f78319002e 0x22f403bc6410d39) (w 0x14c42a183ef03f6 0x460088a311172 0x2c8445c81311165 0x22d426088af1156))) (q (q (w 0x1bf44a385750022 0xb3c00f82e30dee 0x20a414380011126 0x22b40288319002e) (w 0x25419c87e91616 0xbb2008c1ef0c42 0x4431780f30822 0x1142ba822f03fa)) (q (w 0xce43f48b0b115a 0xb8c37e8693012a 0x224c167801f0c42 0x5c41482870002) (w 0x22f2000c1ef0632 0x104411a84a70792 0x22b43f488b51166 0x22e458584cd098a))))) (q (q (q (q (w 0x162431880f30972 0x7c1438001116e 0x5c41481ef0632 0xa540c081048003) (w 0x19cc38488bd0d7e 0x1ada008c0eb147a 0x1140c0810508f6 0x7e28080eb097e)) (q (w 0x7c4058ba90885 0x22e452580111126 0x21ec02284bf16ba 0x15f451888b51052) (w 0x745ae88bf1172 0x2c2c45688b30822 0x25bc19987e910f6 0x5c414800110c2))) (q (q (w 0x16b2000c1ef0632 0x2b0418a40118546 0x7600088ba802f 0x1aa200fc0450cbd) (w 0x2eec28383af0252 0x11bc1f586971ac2 0x1c7439285e70aae 0xfdc38f87210e46)) (q (w 0xfc1028201184e 0x2e34116844f07d2 0x150c01681e51732 0x14429885711486) (w 0x24d41b681cd059e 0x251c34986f70ece 0x7c31082790dfa 0x174482402d8566)))) (q (q (q (w 0x9ec2288540812b 0x302c41f40c38b76 0x39e02e88911242 0x3ce63280eb0c75) (w 0x1eec3d7837b0fad 0x42e43c82e281ff 0x4a63cd895704f9 0x4c6384872d1a15)) (q (w 0x1a320a1c31d03e1 0x16e43b041538c42 0x59e2068b3a82b7 0x56e30e815b19f9) (w 0x5f658b8a2d1621 0x61e3ae87950c29 0x1720c6c18107c1 0x20e43fc81b598be))) (q (q (w 0x151c02e891c837b 0x77603d8afa83a7 0x7be0f581d90ed5 0xbf20f8c6791235) (w 0x18d40de82ff0452 0x22e42a3891d12be 0x189432741f78666 0x8361dc890883f7)) (q (w 0xd4a0fbc1f71231 0x284411942358246 0x254c47f42398176 0x7dc44582438312) (w 0xacc3fc88a306ce 0x247448c896f037a 0x274c42a88b90a8e 0x242450b865c848f)))))))) (q (q (q (q (w 0x1fe40de82b3048e 0x222c4e9885512de 0x247448c88a303ee 0x19f2123c8b90a8e) (w 0xd4c01c8103016e 0x1afc0ff82030d4e 0x5ec0c2870f0d26 0x1c143838709175e)) (q (w 0x315453680eb12a6 0x235c02288ff0c92 0x1f3c5eb8aa90ada 0xeac16a88eb118e) (w 0x91c48d864106d6 0x222c3fc83231146 0x24640de82b303ee 0xe645c8547123a))) (q (q (w 0xacc01c82431211 0x228c123891b06d6 0x151c48e8919037a 0x7dc44588b90ff2) (w 0x22e412381f08073 0x17ac2e285ac8487 0x5e405d8a47088a 0x315402281050206)) (q (w 0xd441278b0b11ae 0x1c14384870f0d7e 0x131447f8a6d01d6 0xe442a82431212) (w 0xb543fc81bd0646 0x24640fb888b0756 0x22e41b58547123a 0x228c123891b0c82)))) (w 0x73 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039872),(2,1026919682631073957),(7,2353017036080757964170407656497157),(8,1071986469458403503),(9,140200014946461),(10,9187491969137722589336),(11,846806604211158374365969178694),(13,125357748953229),(14,64),(15,2048704128861775915107948880535577),(22,20937430271885136277472212436948164633),(28,1035930181024546918),(35,1582206226354241226135316910358532),(36,9408614132465665376281),(37,62870636594534725597626501),(38,59243748495756043683463301),(40,974901),(43,70125372288515545213771921),(45,756688309946753156),(46,1148453642865803289),(47,7379517376985113370756),(48,900812294652502148),(49,93695551342179360338010153),(51,77076031605454366693408922),(52,56826413419417789363560582),(55,129757741424773),(59,124826203092717423957598258),(62,102815948365981),(63,300845505733192607123278528083850012336273),(64,1031427131153162374),(66,38085258972452033805811718),(70,16980074669),(74,4648966851880647196697),(75,16711147585),(76,95668115996806),(78,742796667557000542237080453137),(80,9409543108633099166708106060957045693906539413510),(82,2535551286409799707734708096147464),(88,74955799158579208879579161),(95,140203236221111),(97,7221280614359363798183568682098724),(100,1031445275443667077),(101,163423802475829895813851561988),(105,1116992224263086229),(108,7969822202239789465736),(113,77078318979136629569290265),(115,4648872271340535873561),(120,10256777031044749778962),(121,337590351573596019634615299846759575167001),(123,10604445847),(124,65288709594695617777664136),(127,138550545801277),(133,762627285965543622970643488804),(134,55617339989819574940057736),(135,1139529466135158937),(136,7969822190145161535621),(137,17613853133046236291952358486117171206),(144,93091014645396300601139245),(148,287234733911822009344501006372),(152,11474338737941583159369),(155,140204712616117),(157,1144051209113862297),(161,31133566426172603503026196),(162,4158364442789934264793842955886716),(163,765084727047605648524881272868),(164,10367534095717563441190),(165,16711630906),(169,126035018231859364537737266),(170,77075920911479125621055640),(173,309521885859327508242703425577),(175,9150616505835381342361),(177,16980574442),(179,2089338279360887780989009563893801),(182,10403119255),(183,103366643761308),(184,1148521271623024774),(185,495233748711255771530059260052),(190,77077323026176457013723270),(195,8458074324795401645828788655194148),(197,1947304454500553425822304321011718),(198,1967611627137079826317532117278728),(201,139653010366582),(206,123156108116120),(207,311994441391885296072235548678),(208,93091568047717962198982692),(210,221502997050022458877900482694169319042982900651851780),(211,125905692557461),(212,130869835760325128897200163),(215,69520245237368733740368022),(218,9408960966812181528601),(220,881448370804920226187361820717),(222,77078208514892801268785192),(224,124825944703176458405077017),(226,16711753912),(229,881451091183162264282357735469),(232,119989614136321549866778630),(233,8485961676806271860761),(238,8117414164280642871429),(239,17114685664),(241,138553766879285),(242,732891939054749636707565772808),(246,855785096552423587),(247,1035927431708713062),(248,1135033556780458049),(249,74960189997141789355679880),(250,3383639),(251,126456119599206),(252,4706083584322330963100201137537156),(253,2072796),(262,139103656788064),(264,33249445000048515221987369),(266,74960263297666644355293209),(271,10805772439),(272,819750800968704162),(273,1035923583082487970),(274,584378731420946396319946408099),(275,129758077427876),(277,2535558723117052854100721871953958),(280,75264118597542821405933720),(282,777463219196383572383053897757),(283,693275741660924309345717690393),(284,6004058762843396261029020357009416),(285,849260116210154832831204081686),(286,14622988718104872805142602800060112916),(287,762606125262424594248332714009),(288,8701393906630612214259998047576086),(290,77077507344980263189037206),(299,824258248953725061),(301,75263897236567199928655909),(308,16782984223636575101623001793100513305),(311,9408956453866705453096),(312,100617461973124),(314,15705120965),(316,93091568209847548784320557),(318,107598678076772488548261924),(320,128658431582413),(324,94294990662982280011278212583117310116574190970896390),(328,732891635790277062173288349721),(336,126455314186407),(338,309516445692932055387276156969),(346,732891937394493123879929782280),(349,2535603293493636245479785067151410),(351,97318390186118),(368,11363464596172608667668),(370,4427117170555915646861382201766686396117991428),(373,136345952133193),(376,1121506270525694024),(383,9187455930443958083736),(384,11437260579666835849238),(385,9408960974516548599960),(388,8486529193584326156325),(390,15571132580),(402,589386175366227660190707159678207494660102),(419,1121496367068815385),(431,112162736808107),(441,309515537485952346419324362778),(442,1148518521636069520),(457,136899398672437),(462,139102986281117),(464,2089338279360887753959164321497096),(465,93091014622876103306788909),(472,16980344876),(475,16980582629),(476,2072801),(493,1144019320927797409),(496,1785000614852978234564148384178184),(502,123151275597849),(510,1876169),(512,990910678767476869),(517,136345415131161),(520,1638599),(521,1884359),(522,15705145479),(531,20273120547286420639477940779015880745),(537,15237406969484752117785),(542,269902968788186869195566759980),(545,102816485245085),(546,1917132),(557,130857454641328),(560,16979828780),(570,828762947824410776),(572,732891636823335267096655667241),(577,1513262256791060496),(586,1008921229187940496),(595,140204444541126),(639,245448422574920625371612360378276047588127240658165766),(642,136903694655641),(643,8032096675049588280127517135863814),(644,12913288357932669026334),(646,15034212510),(647,17047478430),(669,136904566972569),(675,1040449),(676,31133566376635756515336233),(701,16980574304),(705,136904701575369),(706,2109620692288901001425447855497252),(711,16711983305),(721,107598678090285486655184964),(730,123315045777652445849600045),(740,136355348521004),(749,16643973223),(752,732891939128536610253557800968),(755,1648386740300103726),(763,9408879909721712230534),(774,139653681873022),(776,9335119977567713230892),(777,13540207406371123019780),(781,12655015938598263078962),(785,1116995524073168924),(786,2072813),(787,1582208708279871308746537518120969),(803,139104060137645),(804,15436529783),(806,16980025501),(815,2048704128861775915107948880535560),(816,124824800887934903998930969),(817,89070643503128),(822,846777347407552660),(824,126939609415521811590152224),(830,14499438098204019703812),(831,855787295844180131),(832,14647012050793696116740),(833,118759403888793),(834,138550947848245),(835,128450877253388956818538501),(836,15089733908562725355524),(837,15089787958356128956422),(838,15385134061507276718130),(839,765084727195193116863389728804),(840,14610172612439680614406),(841,3481897),(842,3514653),(844,3547417),(845,31132238197548901095252000),(847,93089501971846010809688084),(849,3219725),(851,14462598659850004201478),(852,126940679326662691903455254),(853,14794640053176776130566),(854,11621998270470528188466),(855,15705350341),(856,1026932878649893029),(861,3449113),(863,3514649),(865,3219739),(867,3416349),(870,128452205653182433972502536),(871,3481959),(873,3514697),(877,3449129),(880,3547433),(881,9372085528807869751422),(884,3416365),(885,824258248618221716),(886,3481901),(887,3547437),(888,193133457167108237248782532614),(896,3547445),(901,3547447),(902,3383611),(903,3416379),(905,93697912764113224678694962),(909,3547457),(918,3514711),(919,14499618272979467206722),(921,109962035494984),(922,14610298737421724516418),(923,125907840114851),(924,92369849450536),(925,15053020595190753755202),(926,237708971168674583382570696710),(928,16711983288),(929,3449175),(931,139648849444990),(933,1062960024790573201),(936,125355198283876),(939,89070911914012),(942,3416421),(943,3449189),(947,3383655),(949,126454709911654),(953,10872717398),(956,89070643478552),(959,138549337817212),(960,16980385997),(961,136904567005348),(962,123156175028320),(966,11437260579666835972134),(967,11437260579666835972118),(970,3416445),(971,14647012061241271173124),(973,13208332683068834390054),(978,1148520721598988442),(981,94568872706092),(987,257522661221276436268543426585),(992,10604470301),(993,2548021),(1011,98960409042969),(1028,837755300987019325),(1032,128656551936028),(1048,138555108892737),(1062,93091014645395750912434217),(1076,1135035763789889564),(1084,102266795630643),(1089,1134996177076527228),(1098,1582191373794258791636246970105860),(1101,11437445230550093045801),(1102,16711876777),(1104,1071986469189820585),(1106,1523770),(1112,136354273919004),(1136,19275590951876742564770219432142381064),(1138,13171439187774589681686),(1140,56219662739487185380483108),(1142,139104865829085),(1146,732891939054745133107468615688),(1148,1135007165749575733),(1170,1116991667996926007),(1172,99517145063558),(1173,8486344542155005001830),(1174,16644940005),(1176,3416373),(1178,3449141),(1180,2150158270771006118228631549427716),(1181,105015844192401),(1182,77076068507949713904205980),(1183,103367511472571335861411862),(1185,93091568025198314727579668),(1187,3481957),(1188,2924853),(1189,103367511472574634463518793),(1190,16711614633),(1192,3383607),(1193,215421214094099937019488895001),(1194,136904298635417),(1199,16711614617),(1200,16711606425),(1201,15705317597),(1202,11363757331797856657428),(1203,16711590057),(1204,136351589875861),(1205,37782658519623655907237908),(1206,11363649245956488470569),(1207,16711590041),(1208,8560118005452541993105),(1209,127558718169252),(1210,2150158270771006118235229424582662),(1211,136903694672053),(1213,8486344533357234012204),(1215,93091900251239226087456813),(1216,762606125262424593148619890729),(1219,15938518356124035113030),(1220,101167217803417),(1221,125906229436550),(1222,1148547662855405769),(1223,139104060145821),(1224,96721112518173455911616544),(1226,129757741818020),(1229,136904768422041),(1230,101716973527080),(1232,990910678432129177),(1234,16711983320),(1235,127557107556497),(1236,1116993324244590724),(1237,127558718529700),(1238,14966554779),(1239,1031427680908771462),(1240,26296534919090384597655577),(1241,10872717376),(1246,101716168220724),(1249,136902688022697),(1251,16644939820),(1254,98966919217204),(1256,16644325508),(1257,16980025517),(1259,136351589933221),(1260,4706083584322330994628697533776004),(1261,762606125446910048283285200916),(1263,105015240040582),(1264,9372085469423772082229),(1265,8052879221495280078494403244793862),(1267,97318121750662),(1268,124522606299482950872514580),(1269,828761848581095558),(1270,17114652862),(1271,16712007881),(1272,140203236311206),(1275,74960337611633373218013332),(1276,139102986346669),(1280,846776247359135892),(1281,2190755283370248495375868175425577),(1283,1135006073687121981),(1285,1117023565176963248),(1287,16980574445),(1290,139102986346653),(1292,1139534405145436213),(1293,16711876809),(1294,16711753881),(1295,1148520721666203798),(1297,16980074653),(1298,846779545894019226),(1299,7969822190145161461893),(1302,1148522920890466438),(1304,16711999713),(1305,1148547663124029610),(1306,94905178138069340432818202),(1308,846779546565075101),(1309,1148522920622030982),(1312,1117018063993380901),(1313,267426182052009765736313929769),(1314,1013431976445870225),(1316,129208187396292),(1317,129208187412678),(1319,16980418780),(1323,1004400035360940166),(1325,732891635790277066021579030536),(1326,732891636823294734149783724068),(1327,1121496367135924249),(1328,881488572200419183259267137589),(1329,93695551328666912121307177),(1330,93696104717478324525719593),(1331,1148520721666203814),(1332,136904298659993),(1333,136904298651801),(1334,93694961032856553415655449),(1335,136904567431369),(1337,13134568225872584024105),(1338,16711950520),(1339,94906986175694842307764274),(1340,257522660409556646080314417160),(1342,14966800539),(1343,99139185693987378546917384),(1344,103366442524825),(1345,16711491737),(1346,1785000614852978234564148115701768),(1347,16783288447400322568032357254172934152),(1348,1144013269854789657),(1349,8377090783555307047928350718484553),(1350,93091568007183366327926804),(1351,11363649243207575085076),(1352,93091900048576693099929636),(1354,309517654655852345188011106340),(1357,93696104703966975753502742),(1358,93091568047717962198982676),(1359,534852968530387177594783252633),(1360,19275590939496133135402816916963885064),(1361,2353026940205645760928668862193700),(1362,1121500773102297238),(1365,842272647731773588),(1366,1067482319874031792),(1367,1071971074013790377),(1368,1135033556780163125),(1369,1144052852273422389),(1370,2941225),(1371,846773498580123788),(1372,16980345037),(1375,140203303690438),(1377,103367511445551387431854150),(1378,129208187396260),(1380,1040434329870999715),(1382,837765198806908986),(1383,128656552034344),(1385,62870636635070971071570060),(1387,93091568025197764837482537),(1388,1026913077574344741),(1391,1071985917890527405),(1392,1148547111555825837),(1393,1148544912532775088),(1394,130855642439825),(1395,2089320948503085798947426310479913),(1396,136351589965989),(1399,990910679035838597),(1400,140203505017022),(1403,1026915284315185189),(1404,130856716443824),(1406,17114685630),(1407,99139628415845147576156228),(1408,1058450378587480221),(1410,93697912764109926076661782),(1411,247750820803390055008567647469292686180376),(1412,93089501971846010809516037),(1413,2040009),(1415,13208364209366676987945),(1416,1148541612789465222),(1419,1013430876934242449),(1422,16979959965),(1423,732891031327367254858969456648),(1424,16711999704),(1425,756688304644497463),(1426,8560226109437932511365),(1428,12147408936),(1429,16711999672),(1430,17281748978009432141264988485082857480),(1431,846777897163530403),(1432,100059920670745),(1433,131403183644839),(1434,16980484140),(1435,742796666782169733297973993489),(1438,51987610601501251000934425),(1439,1121496366599028761),(1440,16783288479585856710620094892066676758),(1441,616563659587973295451311218838),(1443,17114652831),(1444,128656552149046),(1445,1008892082800304153),(1447,101167352037528),(1448,573066081850892548735194810884646171254792),(1449,16980082732),(1450,128656552132660),(1452,99438428776358243396517924),(1453,19275915559573569796012425065751937032),(1454,3800421132487614603289),(1455,16711983329),(1456,2941237),(1458,12214788199),(1460,5679545161548999289758971408359432),(1462,17114316911),(1463,17113669695),(1465,1139514621720625180),(1468,84628054292737532555853841),(1469,107598678076773038303813667),(1470,17114710079),(1474,138554170245244),(1477,309516143387694676285791215654),(1479,119686534126683053747281926),(1480,69521499670006186899742745),(1481,125906229436460),(1482,1071983718397567139),(1483,17114685662),(1484,107598678072269438676475945),(1489,693275741660924309344107044884),(1490,2393542236974530709961834781392904),(1491,123158724812825),(1493,107599010100150317097525289),(1494,54503135050321405615291169881274523656),(1495,19608222461947780761275046981909266440),(1496,732891939128536614101915607048),(1497,2393581853172072248880866102132744),(1499,13245293721362440577094),(1500,65304613132084923109252828698909917188),(1501,1764762774112797123438590556241924),(1502,1008905833206161504),(1505,2231322579062277784232364159156265),(1507,128654404575399),(1508,16980459741),(1510,17114194087),(1512,129757943210201),(1513,11400637341586013569074),(1514,16980418785),(1515,16712007905),(1516,140203236565190),(1517,2393557092557860778727296989315092),(1518,16712007833),(1520,9408699767387495653534),(1521,17047478433),(1522,1144053409278304382),(1523,2393596711475411674350242604179526),(1524,17114579055),(1525,16711999689),(1526,17113669727),(1529,17114710240),(1530,886400735498763035597200875593),(1531,19275591006346104293335960376427356180),(1533,12138489073641265348630),(1535,136354811256997),(1536,136904567087273),(1537,14966767767),(1541,16711606441),(1543,139102986543292),(1545,287228687880555185774088364040),(1547,107598382910851808959569961),(1552,15034212507),(1554,140203303690406),(1557,1148545463832084614),(1558,105015105847459),(1559,905319193217540233),(1560,108312969625734),(1562,16980476138),(1563,100067639099449),(1564,100066832883765),(1566,7969822190145161576581),(1568,60755311621173496046141574),(1569,126455380893740),(1571,125356406186101),(1573,70126146975193350909526149),(1574,8818602117611753029788),(1575,8560118007651766509701),(1576,99516675170438),(1578,1035937872303824921),(1579,2231322579063310946032723608133657),(1581,140203705983159),(1583,16711491641),(1585,2150185509078721673959301611405318),(1587,842274297670394025),(1589,1139539363417718836),(1590,136350314766485),(1591,136354811158693),(1593,107598235323386771469148165),(1594,765078077844714621297160953892),(1595,9298154421375527026716),(1597,93392729577952896121978905),(1599,900812295256481924),(1600,16040960204),(1606,16644915404),(1607,128656552067116),(1608,9297969753445880012840),(1609,1148520721598955670),(1610,136903694557337),(1611,136904298537113),(1614,17114579007),(1616,855786745148711066),(1617,31133566426172603503026198),(1618,8264979114614571147327),(1624,7379517314305567694857),(1627,136905171460262),(1629,1139539363417735222),(1630,1148541612319703174),(1633,1148547113099509926),(1634,99517413482653),(1635,837755296960454709),(1637,8707800064226497896588),(1638,9408879910273145839760),(1639,123153289109600),(1640,11437427216151650689062),(1642,139104127189044),(1644,108202661339699891323461673),(1645,93091568047718511887687716),(1646,1134990675491168280),(1649,32644797613773472336879657),(1650,77077323026176456745287814),(1651,125907236135076),(1652,1035937876733141093),(1653,193140409191569816914415919108),(1656,56826413320329801267052684),(1657,55617340003333672759754888),(1658,103367511405016790553763859),(1659,1144052858850623553),(1660,93089686439286747905204244),(1662,13134644787066249257001),(1665,93091568047714663261380649),(1667,93393799696300595745464356),(1671,139102986395821),(1672,136350314733717),(1674,37782547717562023912316964),(1676,136903694672025),(1677,125906229436456),(1681,1117002665797935145),(1683,136351656124457),(1684,1630311),(1685,6789226070776797757576),(1692,138555109056565),(1694,842272647731814548),(1695,1144052852273717313),(1700,2211045117290069552543043246432293),(1703,810740296265965593),(1706,732891031327407791653662302216),(1710,1116976274834137129),(1712,118477608307068424572575750),(1713,136351589900328),(1714,1116991667996925993),(1715,1116985073611890761),(1716,136351657033785),(1717,8486322021404397543481),(1718,16980574396),(1721,59489240650537402473281080076882337830),(1722,842272647731642501),(1724,1121523865665069209),(1725,51346218560332230417144628113108705288),(1726,2072764),(1728,1121498023382646808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472573 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90e06b833f13d5 0xe648c896f0071 0x297c6b582430ff1 0x90e45c81f70fa2) (w 0x91e33c8b5f1211 0x2aaa124c8b91236 0xe2c0f7844300d2 0x3582034c0390fa2)) (q (w 0x2ebc4a882031772 0x2941f186d707ea 0x31540228b41163e 0x2f5c585856d11ae) (w 0x70c15986791212 0x231c3e780e301d6 0x151c48e888b11d6 0x7dc32488ff1172))) (q (q (w 0x92412189111236 0x1fe2034c06910aa 0xe409b806912de 0x246445c8547123a) (w 0x215403d897a8073 0x21542ea898e80d3 0x2ac41bc83771032 0x38e01c887106c6)) (q (w 0x4de1148a830379 0x7c20dec1df0889 0x2c740f841df9446 0x24441db81f083df) (w 0x228c3fc801f03ef 0xc9c58588d703be 0x2154159803910e2 0x247409b883903de)))) (q (q (q (w 0x2fca0efc9190a8e 0x246c27c864f0bf2 0x77c26686790c62 0x144448c8547123a) (w 0xc644af839283bf 0x7be48c803910e2 0x80e260804507c1 0x175432784f50379)) (q (w 0x49409f41bd923a 0xed444a897509c2 0xf9c021803d0532 0x30c5cc81e5045a) (w 0x1bfc34a81830566 0x1bf44a386ed0d26 0x71c66d89350e32 0x6f40f840c38c42))) (q (q (w 0x1f3c0618855024b 0x222c67488eb118e 0x235c10187f912c2 0x20640c181ef1616) (w 0x4dc41c81c703be 0x38c48c8547123a 0x30e01c88710a22 0x49628885470249)) (q (w 0x8b41f383b50c4d 0x49442a82b303ca 0x1a4c38c80c30182 0x222c66d86fd126a) (w 0x71c10187f912c2 0x23ac463862119d2 0x20640c1803910e2 0x2c2c46b81ef03be))))) (q (q (q (q (w 0x151c48e81371072 0x24640fb80e31232 0xb940638b088183 0x38e0278c4a8187) (w 0x1112060c0c11171 0xdc4171412588b6 0x33449541bd859e 0x77e4b0888a819b)) (q (w 0x8320f8c31912bd 0x65c67241f78182 0xd0c2a3891d197a 0x29d411487d11172) (w 0x31440c84ed098a 0xe443880c11212 0x1f44672420d8ff2 0x29d41a184c5123a))) (q (q (w 0x24242a382290072 0x8f2121c8b90182 0x269446b8c550612 0x21c42098015047b) (w 0x83411481ef0072 0x30448487f9098a 0x8f2121c24302f2 0x13b440c817f1616)) (q (w 0x21c445c84c50486 0x1fe406089090072 0x21c4558820d03de 0x22e2106c1f70072) (w 0x8343fc81ef03a6 0x124c56f41d39232 0x19a42858a2d057e 0x1f4422285eb172e)))) (q (q (q (w 0x151c48e80c11212 0x8360cc8a4483df 0x2bba11ec5471239 0x19fc3b5824381aa) (w 0x30448484c709d2 0x4bc512424983a6 0x151c48e83d10ed6 0x74c26382430492)) (q (w 0x7bc060890909d2 0x6642638b1683df 0x926060890903a6 0x244418481471301) (w 0x4dc123856d1072 0x92426e891917ae 0x28b444582cd0636 0x1f442a3891d079a))) (q (q (w 0x187c55880c11212 0xe443881f71236 0x19ac4d6835a826f 0x215409b8547123a) (w 0x77c48c413783de 0x258c58b41478636 0x2c4433481990bd6 0x24642a384d3123a)) (q (w 0x74c06089090fa2 0x199457c844483bf 0x124c1068b1715c2 0x74c0cc87d1057e) (w 0xf4451680c11212 0x24642a384d3123a 0x74c06089090fa2 0x77c0fb8137074e)))))) (q (q (q (q (q (w 0x134c4d241378072 0x74c06089091232 0x13c41af8ab683bf 0x3346788159057e) (w 0x1f4442a80690722 0x30448481d3032a 0x1a3c54a898080d3 0x5f2066c5b90c3e)) (q (w 0x33a403480cd09ba 0xc2448c84d3143a 0x20e419381df1222 0x7dc558891b0fa2) (w 0x4dc0ca803910e2 0x1a6060890903a6 0x24240348c971231 0x1a611e81d30182))) (q (q (w 0x44c44a853318e5 0x7fc313865f0572 0x23fc1a880ed01de 0xeac3c7878d14ca) (w 0x2c2c2b6888b11ae 0x231c3e78bd712c2 0xb3c558805111d6 0x1bdc38689510c82)) (q (w 0x20e442686fd128e 0x7dc48d8919192e 0x228c0e980c11212 0x51c01c887100d2) (w 0xe601c887103a6 0x22e401c81df1221 0xc2a389b28073 0x3063ed8069800e)))) (q (q (q (w 0x2b3401880331926 0x1ecc048808f010e 0x71c2988d148063 0x1ea401c87cd0f5e) (w 0x28c44d283190666 0x1f2c53a84c51816 0x1f5c01887b30cf2 0x1052043c7bb0faa)) (q (w 0x13ac32787810b86 0x304c58e87568123 0x71c31084c10f56 0xe43d7802d008a) (w 0x1ea46a787cd0f7e 0xedc58584a704e2 0x26cc33b87471816 0x21c01880350006))) (q (q (w 0x1ecc3ea89610cc6 0x2443e54031800e 0x19ba018c0870062 0x170c32740878bc6) (w 0x33626287d48123 0x3fa077ca750fa9 0x1c043d7896d1432 0x33643d1876f12aa)) (q (w 0x26cc3ea803116ba 0x10da089c0070006 0x1f5401a802f0b2a 0x1741a087a2826f) (w 0x1c00189b301de 0x4dc3df81130f52 0xd425380390912 0x1f1c06689a50f9a))))) (q (q (q (q (w 0x44c3d48c5f0faa 0x1f3401c81370f7e 0x1f1c06689a5094e 0x3363ea80350912) (w 0x1e8c1a0874103f1 0x1ebc4d9831b00ba 0xc11489670b2e 0xc4019802f000e)) (q (w 0x18cc3ea402f8faa 0x51e4af87d481df 0x5663318b5d0f8d 0x3bc2ca87bf028e) (w 0xbc25380390f52 0x1c01a87d50062 0xc4003815881df 0x32745f48bc2828f))) (q (q (w 0x1f1c28682cd081a 0x1f54047833f0f5e 0x1c00189b30642 0x1ea406681590062) (w 0xc401784a70072 0x3bc00380350faa 0x23c58587be811f 0x1f42047c0c10faa)) (q (w 0xd401985730ace 0x151c3ed40338ada 0x1c001802f1366 0x121c2648136805f) (w 0xbc3d480330f7e 0x193a019c7d5011e 0x174331408f89ea 0x1d1c53a8a830632)))) (q (q (q (w 0xe2060c9b30a8e 0x15dc01c40cd8afa 0x5662f7803881df 0xe20bec5610071) (w 0x158c01c41d38ace 0x7be2b2803883bf 0x88a0fbc56b0071 0x15fc01c41f98aaa)) (q (w 0x8362aa859c83ff 0xe2111c5810071 0x85c01c423d8af2 0x91e2f48038842f) (w 0xe2124c5f50071 0x86c01c421d843a 0x92e55f80388437 0xe2136cae30071))) (q (q (w 0x28cc01c42719642 0xa1e5ca8038850b 0xe2145cbd90071 0x2d1c01c4295894e) (w 0xaa64f680388533 0xe2163cbeb0071 0x2b2401c42d19856 0xb9e65b803885cb)) (q (w 0xe2150c5550541 0x263401c42ed9986 0xc26578803885fb 0x310a18dc8a10071) (w 0x1554674434d8aaa 0xd7e666803886b3 0x6ba1b8cb2b0071 0x160c01c41af8aaa))))))) (q (q (q (q (q (q (w 0x8962aa8224874f 0x2e421ddca4b0071 0x17dc01c43bd8aaa 0xf066128038877f) (w 0x8c21e1c9f10071 0x155412242318aaa 0xf162aa8b42848b 0x1d4201cc0bf0071)) (q (w 0xd44d282950226 0x151c3a387730faa 0x2fe00380031366 0x2fc399848d026d) (w 0x2fe00180070e72 0xc05f82290181 0x1f5426287d5000e 0x1e1425d8772817f))) (q (q (w 0x3060038003017e 0x311c3a881c70511 0xc644d289cd01fe 0x1de44af84cd12de) (w 0x943a3829516ba 0x1e1401887d5006a 0x3043b98739017e 0x9632280070006)) (q (w 0xc05f86730f09 0x25b2012c025000e 0x2734380875706f2 0x25bc3b789b3021e) (w 0x10240a38cd9099a 0x1d1c1db82950ea2 0x105c012877f00d2 0xc43ea8033006a)))) (q (q (q (w 0x1c00187730e72 0x945858732804b 0xbc00180070faa 0x15a003c0090007) (w 0x332a004c5990922 0xe0c34f4025880a 0xc614e8220805f 0x295a019c0030131)) (q (w 0xc15f40358006 0x1a60018a2c80af 0x277a04cc0031475 0xc4f340bf8006) (w 0x3fe00182d08183 0x3142087c0031251 0xc4f541138006 0x51e00189ae826f))) (q (q (w 0xefa110c0031881 0xc04042898006 0x51600181448103 0x262a15fc0031861) (w 0xc0b842d18006 0x97c03e816e8007 0xa4c04f804682df 0x226c0b08a5d11ea)) (q (w 0xc741668051060e 0x3845d24047840e 0x18840dc409f954a 0x13d4308864682c3) (w 0x241a0b8c2731a1e 0x32944d282710a92 0x13340b88b1d198e 0x221c5418835116a))))) (q (q (q (q (w 0x31d41d1417192c2 0xddc4d28271120e 0x5c442882b3037e 0x30e441a8887059a) (w 0x13345418961116a 0x1bf434981e482e3 0xacc01780450aea 0xedc42888d3120e)) (q (w 0x2054062808d1616 0x1fd4194805d1446 0x6e645a890f02e2 0x1fd41958c5f1069) (w 0xa4e16388d284bf 0x7c183c3b7120d 0x241a1dfc2b311a6 0xefc163858f005a))) (q (q (w 0x1fd442888b50092 0x5c412f81b90296 0x2a1a024c90f121a 0xc1c469804507da) (w 0x2c2c45a805d1696 0x2c7440a80c506de 0x6e40a5825f0092 0x243448781710fea)) (q (w 0x28605088fa8093 0x22d20b8cc0b1069 0xc7444341b98a8e 0x97e19587f512c2) (w 0x12648581b90091 0x1112183c2470b59 0x24321b7cbc91572 0x88c0f743bf9afa)))) (q (q (q (w 0x6d611481b483df 0x329434d82690525 0x6d441a832d110e 0x24343268b4b121e) (w 0x124436896f0fea 0x242c0a588b50a8e 0x3ec1df838f0606 0x21444b38907121e)) (q (w 0x2434024886d13a6 0x9a648588b50a8e 0x9a4149c96f0fe9 0xedc485804910da) (w 0x19c2024c90d1216 0x243a134c32d16a2 0x20d2181c547036a 0x1d04199833d077a))) (q (q (w 0x26aa1dfc9a50992 0x26941df823d05a2 0x151c125890e847b 0x13240668411116a) (w 0x25dc1de42d184e2 0x22d40da88351616 0x6e448743bf85a2 0x2ef21dfc3bf0373)) (q (w 0xbd41798b4f0356 0x1af423e86cc878f 0x38403081050166 0x3ec1e2828303d6) (w 0x7f40a442838666 0xbdc05d8b4f020e 0x9a41d282ad0506 0x27c1d48099079a)))))) (q (q (q (q (q (w 0x243c009819d1696 0xd8c45a8547065a 0xef40228333078e 0x3ec02486450452) (w 0x241c2b78ccf0972 0x1324469840d047a 0x5261df88fb05a2 0x5260a489671069)) (q (w 0xa4a0cec961110d 0xcfc54041498292 0xc0c29d87f4847b 0x241c41a88b51216) (w 0x1c1449883a31302 0x12442883850c3e 0x2a0c3fa4269859a 0xb9a149c3030507))) (q (q (w 0xa4c41a8a6302b2 0x242c45a8547121e 0x9a43c681fd059a 0x20d418f828284d3) (w 0x9a6134890b063a 0x74a141c3031169 0x11420888f503fa 0x33416388d30aea)) (q (w 0x251c141883519fa 0x241c4bf86fd0d26 0x1fd418f82cd0092 0x3ac58281d285cf) (w 0x11452d88fb0822 0x20d43fa858f11a6 0x1bdc37e89510d26 0x14441a81bf15ae)))) (q (q (q (w 0xb3402483850c3e 0x162414187f5063e 0x2a0c141c7f505ce 0x269426a88d285cf) (w 0x11e415289070ae6 0x22d40c982b30552 0xc7414183a900a2 0x20d456b86fd0d26)) (q (w 0x1241c2861f05ce 0x9a642882691216 0x12e43188595174d 0x2c7c15988b48507) (w 0xcac3b280450dc2 0x165441a8cfd11a6 0x18c44838597019a 0x23ea173c049134a))) (q (q (w 0x33f4469875b1516 0x16543178907106a 0x1442c48597019a 0x1d7467e43038092) (w 0x2c7c14a831d8db2 0x22d42a382b3121e 0x12419580450822 0x5c446989071216)) (q (w 0x242c585890b0fea 0x2742414171910e 0x108c2d7873f0892 0x1b4c5d680c30842) (w 0x1b6436f86e91262 0xa2c2b9840d0466 0x163c4698411008a 0x151c159890f11f6))))) (q (q (q (q (w 0x1d0441a8319116a 0xb9c18181711802 0x23143e4825b0506 0x1fd402483850c3e) (w 0x287a04ec8871216 0x2142061c7a502da 0x67204ec269013a 0x2e2a04ec09d04d2)) (q (w 0x187c0e5417183fa 0x27604e890a833b 0x4da0e5cc210cd5 0x524485425b81ae) (w 0x4da04ec09d10da 0xb5403b42698676 0xa0e029837480ef 0x179a149c2931215))) (q (q (w 0xa4c45a42e78c26 0xc0e16183748527 0x20d40a4825f10d9 0x328212fc90b0526) (w 0x72e1e6809d0396 0x242a06fc0df1ae9 0x2f4c0de433b9616 0x187412f8641059e)) (q (w 0x71c02885310092 0xa4c41a814910da 0xe1c06280a0870b 0xe1444f81cb102a) (w 0x1f244b087f50372 0xa4c41a804911c6 0xcec469890704be 0x286485814910da)))) (q (q (q (w 0x1c04171837b1169 0xb3447d8cd90ede 0x21b40e380a1110e 0xcec469890b0292) (w 0x20d402489070c3a 0x242a050c25f0526 0x20520dcc0a1134a 0x6f4609889f0396)) (q (w 0x524436861f04be 0x6cc3c140498092 0x22d42a3890f0092 0x1fd402283bd1af6) (w 0x234c0dc84b9099a 0x2742e88293106a 0x163c050890b0b12 0x12647d80a11216))) (q (q (w 0x242a04ec48705f9 0x2292024c04905a2 0x2c74511885b005a 0x151c58589208143) (w 0x2862a380a08293 0x114609881f1a7e 0x130416f8a89038e 0x1ffc0a488dd0c42)) (q (w 0x151c02480510326 0x151c67b41b9803a 0x151c07341bd803a 0x70437b812081cf) (w 0x31440f8b1d10b6 0x62402880e717ee 0x25420686210982 0x6e40de89e10a8e)))))))) (q (q (q (q (q (q (q (w 0x52446e82df1512 0x12402881930ffe 0x1832073c01d0a8e 0x162427a84a31492) (w 0x151c49089a5149e 0x12407389171a7e 0x1832073c01d0a8e 0xeec5f2864f0ba6)) (q (w 0x248c1638411019a 0x39c00e85471242 0x526163841081cf 0x2454453884d1079) (w 0x215c4d288528327 0x11bc23985568373 0x215c585884a837b 0x72e1dc80488383))) (q (q (w 0x14c446f8bb70379 0x2f5c5ea856d11ce 0x23bc028847108de 0x1142b98bb284bf) (w 0xa4e238846f08da 0x23cc12f865b01cd 0x1fbc02e88ae81cf 0x23bc47b882f1506)) (q (w 0xedc4b688e684bf 0x22bc4408ae707be 0x261c3f7870112c2 0x11c423780510526) (w 0x2c2c46642d191de 0x97c46f88ef05a2 0x23ba073c8f301ce 0x97e07384b91436)))) (q (q (q (w 0x39c02484bb11bd 0x239a168c25f119a 0x22bc50c896d17aa 0x81c2ae876f0e02) (w 0x11cc4778a6b1102 0x23cc2b6846f00a2 0x325441742d185a2 0x23bc07384b905a2)) (q (w 0x39c25c88ef0c62 0x1fbc25f88de85a3 0x39c12f88cd05a2 0x233425f829281cf) (w 0x6d446f8d29002a 0x22bc2a388f700ba 0x563f788ef00a2 0x8ee103823b096d))) (q (q (w 0x22ba12fc59511dd 0x5402482938cf2 0xa4c073401581ce 0x25b45b08b0e85a3) (w 0xdec53788e70677 0x1246bc8881115e 0x23bc239825f05a2 0x5212fc01501ce)) (q (w 0x52168c8ef17ba 0x239a1c2c8ef12be 0x1dbc380896d0b12 0xce444082070aba) (w 0xb44457837b070a 0x23bc239846f00a2 0x23342b9801501ce 0x2a0c41740e784be))))) (q (q (q (q (w 0x56477801501ce 0x1fbc1958c5f105d 0x122073c01511de 0x7c4073425f94d2) (w 0x12200ac01511de 0x52412540e7899e 0xb46208828a83e3 0x1221c2c4c30091)) (q (w 0x134c0244387898a 0xee627580488747 0x1221dec4c70091 0x13cc02443bf8a36) (w 0x65e0cb8048878b 0x1220cac1950091 0x13bc02443c789da 0xf2e27880488793))) (q (q (w 0x1221ecc4e90091 0x142c02443df8912 0xf8e28e804887c3 0x1221f5c48d0091) (w 0x149402443ed8926 0xfe628f804887ef 0x1221fdc4d10091 0x148c02444038a42)) (q (w 0x6460c88048880f 0x1220c7c18f0091 0x14bc02441998332 0x103e29380488813) (w 0x122209c5290091 0x14b402444158a56 0x1066288850c8093 0x213220dc5110929)))) (q (q (q (w 0xddc0904425864e 0x9e631082788243 0x8da033c3cd00cd 0x18a44a54237863e) (w 0x10a61908a02863f 0x7a216c629130d 0x18740c3401f8652 0xbfe26682fe830f)) (q (w 0x80a016c3270059 0x18ac21342038656 0x3ce16f80f2884f 0x194a04fc629013d) (w 0xb1c477443b8772 0x10fe2a388ae858f 0x23bc07fc0cd01fd 0xb1e163843f11ee))) (q (q (w 0x181a221c1f5063d 0x8ec02e444987d6 0xc6445787ef01d6 0x25dc31a85051102) (w 0x11cc23788ef070e 0x18a400a886708e2 0x23da11dc2c711be 0x23ba11dc23b087e)) (q (w 0x270c417443f876e 0x239c2b78571119a 0xb1c00a8867087e 0x11bc257444d91de) (w 0x6f43b6872d08e2 0x18a422688e70a62 0x1fba0dec8df058e 0x12e425e8639067e)))))) (q (q (q (q (q (w 0xb1c00a8867037a 0x56477823b11be 0x165446684bb0379 0x23bc11d88df002a) (w 0xf642074015887e 0xf6420441bd87be 0x9a221fc445058f 0xa4c11d426981ae)) (q (w 0x102200ac01511e6 0x6ac0fc423b87be 0x7e600a86908357 0x1a9a149c0150e69) (w 0x54355444d802a 0x116600a868a88a3 0x1cba22dc0150e75 0x5421e4465802a))) (q (q (w 0x11ae00a8974887b 0x318a236c0151775 0x54192446f802a 0x62e00a818a864b) (w 0x1bc2238c0151a91 0x545c74473802a 0x11e600a8d6088ef 0x24e223dc0150e79)) (q (w 0x542da447f802a 0x69600a81a48903 0x11a241c01519d5 0xe1c3184015802a) (w 0x12161d18504808f 0x20a2243c3d91691 0xba04bc349012e 0x207c36c80c51262)))) (q (q (q (w 0xcac15980a1163e 0x304c40f40a1808a 0x9c445484b91446 0x22fc15980a1003e) (w 0x245c46e8621008a 0x7e0df83b71616 0x17042d681ad057d 0x2861238ac51492)) (q (w 0x1812195c0e70821 0x166422444898182 0x122e1d485488893 0x672246c7010859) (w 0xfac21b419d9292 0x124e02b8602891f 0x19aa18dc1590635 0x5f224ac3d507c2))) (q (q (w 0x2ad43cd417d8822 0xca250c22d092f 0xf8424944a3832e 0x262252c5eb172e) (w 0x10d2253c66907da 0x68222bc43708ae 0x193a256c0630f86 0x5d408b44b58772)) (q (w 0x79e0f38ac4822f 0x25da12bc257000d 0xeac63d44b7870e 0x2414448810b0ffe) (w 0x18cc6058a830632 0x245c31089210b2e 0x21dc45482cf149e 0xdb445f86e3142a))))) (q (q (q (q (w 0x293c48b81cd1152 0x42e3718a1510ee 0x4ec45f8ce304e1 0x7c32787ff0b5e) (w 0xe7442d8a4f122e 0x22a44908a1510ee 0x183200fc6e31446 0x20fc0858395181e)) (q (w 0x1b8c1ce885b003e 0x9c200fc4f90122 0x253441f4091870e 0xdb60288a9a8217) (w 0xee42048be3081d 0x17f43274395870e 0x248c1dc83950c62 0xae45d84395870e))) (q (q (w 0x10c15c81e4873b 0x12c607684b083cb 0x10ea261c3eb0bfd 0xfac20444c5871e) (w 0xec2264c385098f 0xde411f43b18772 0xadc15781f8847f 0xade139839e855f)) (q (w 0xe7e0cc81910065 0x107e227844b083d 0x179a225c3bd023d 0x1fc204429b8536) (w 0x113e1f6840880ff 0x2622267c3bd0239 0x12d446d41d583aa 0x2c7446d44d18b5e)))) (q (q (q (w 0xddc1bd880d1096 0xaf467944d386f2 0x38e2c680e2857b 0x135619a899b1201) (w 0x240226bc3a31a31 0x12aa26ac4d50b2e 0xfb405944db877a 0x4760cc811c89bf)) (q (w 0x2600480210441 0x123a010c96110e5 0x1022247c05907f6 0x2cc08f807f029a) (w 0x137a03fc19900a6 0x43400382c300e6 0x2bfa0a6c3350112 0x1cc02680b307de))) (q (q (w 0x434161810913a2 0x13625c83350112 0xaf40f084d713a1 0xcd407a8033021a) (w 0x42619a814d099e 0x43415e81e1000d 0x4240cc81910066 0x132c08c4109866a)) (q (w 0x35c189816902e6 0x1a086c33101ea 0x4720a6c1eb03b2 0xc3c1538033185e) (w 0x5a615f84aa823b 0x7fc0b9c41103ed 0xa9e1e0815903ef 0x2ae08f80ab0811))))))) (q (q (q (q (q (q (w 0xdd215ecb731039 0x442189c20f03e6 0x1cc6278ad30856 0x24841ba83350586) (w 0x132161c8bb0a8e 0x344408a80e117f6 0x313c2b6804f0222 0x135420685db066a)) (q (w 0xdd4027810905d6 0x236445d85471242 0xcd41ba81f3042e 0x13c45d85471242) (w 0x1364e882c313a2 0x248419a82830625 0x134084c8bb0a8e 0x10145708444809b))) (q (q (w 0xdd405780730046 0x3444181804f03c2 0x42445d85471242 0x20ec08489d1009a) (w 0xcd44d48a668047 0x13645d85471242 0x12ca039c4911649 0x1cb420685db05d6)) (q (w 0x26b2057c79b0eda 0x19ac03380b300e2 0x24841e683ed0332 0x2bc071891280cf) (w 0x34a400488d900ce 0x83c10b804f0592 0xdd407080f503fa 0x287c6338a67009a)))) (q (q (q (w 0x151c49084d5066a 0x31bc12640099176 0xcd41ba80530592 0x163445d85471242) (w 0xfb41de807e809b 0x123a033c3750592 0x25c41ba40718b32 0x22ec2a38921066a)) (q (w 0x248419a806680ff 0x582033c8bb0a8e 0x35b2057c40d11ca 0x247c32784f9127a) (w 0x8405785af0b72 0x14c0708d2b1ac6 0x215c1ba83150622 0x19c175804d1226))) (q (q (w 0x151c49084d50046 0x8641d83351176 0x116c34482530351 0xba42dd85b319ea) (w 0xb3c310816118e6 0x15bc2068531039a 0x1da43ae876f0e02 0x14e3cd876d0e5a)) (q (w 0x2be19a8d11026d 0x1cb4561805310e6 0x7f4107879b0eda 0x2324175840d0042) (w 0x22ec45283670fa6 0x13448985db10ae 0x8c033800909aa 0x83c05740099076))))) (q (q (q (q (w 0x2446c859900fe 0x1cc4ec40219076 0x166406082210066 0x14c044837480a7) (w 0x166403f82130042 0x13400488d900b2 0x151c49083351a52 0x26011883b1176)) (q (w 0x2410b822300fd 0x17449040099076 0x95a010c5470652 0x84439820f12d2) (w 0x20ec00487fb1176 0x84439832f169e 0x243fd883b1176 0xd4c26c82ba8013))) (q (q (w 0x39c1d340218d5a 0x151c0da885a8047 0x8f4503404d90ae 0x2a0c42b405386c6) (w 0x1ce5ee885680cf 0x1414334848b1081 0x13d41b18c8f0bd6 0x151c42d864f16a6)) (q (w 0x19c4108b35108e 0x133413889611086 0x215c039858910a6 0x2be5b7854880ff) (w 0x216c28288410676 0x19c410854700a6 0x215c4b08843099a 0x162403f884710a6)))) (q (q (q (w 0x215c266807304e2 0x5dc20c40538fc2 0x215c1c381b880cf 0x7d423684b280e7) (w 0xb8454286f7030a 0xfd41e384ab0176 0x200c102820107de 0x2bdc60983a116b6)) (q (w 0x210c1998841140e 0xd345ae840d097e 0x3340228531109e 0xec442c861d0382) (w 0x18c42b680730a72 0x20841c3832d0c6a 0x215c4248847009a 0x2cf4421407380a6))) (q (q (w 0x38620b81c080ff 0x2084070807f1095 0x1fe0298847009a 0xbdc1e981ab169d) (w 0xbfc2068113013e 0x1fc1998977109e 0xcb442b885b0312 0x2084022854701f6)) (q (w 0x212c2608847009a 0x3fc029807301c2 0x151c42b885b01c2 0x3340f8407f908e) (w 0x304c230880281c3 0xedc4298af70c42 0x215c03980450982 0x14c423804d1042)))))) (q (q (q (q (q (w 0x1360e0807f1082 0x211a029c20706d9 0x1cc02688590cf2 0x1ce1fd811c809b) (w 0x30a03fc3cd035d 0x3411740e38542 0x18fc149400d8016 0x13f418f40e78c7a)) (q (w 0x426227803281ff 0x54a033c0670cd1 0x2444640e781ce 0x87414381728223) (w 0x46463f811a822b 0x4760c784a28237 0x19e2f58067172d 0x219209bc3870c69))) (q (q (w 0xa7c33441539436 0x1320b0c5f30c0a 0x15c55b41a9934e 0x6e62e284a4835f) (w 0x21ac42f82d502cd 0xea4024819900d2 0x15c57c8b548383 0x6e40e083e10cca)) (q (w 0x17ec1f186668383 0x7c61598b8a83c3 0x124a0e0c1e10381 0xf843328b550bae) (w 0x109a0f0c40f0372 0x1a442f864105aa 0x1340e081e107da 0x30dc103867903e2)))) (q (q (q (w 0x9c444e86311046 0x21bc0a9854710ee 0x218462383a910ba 0x7ce2a388608383) (w 0x13415981c30941 0x59c16a88a5011a 0x208c138886b040e 0xc6443080fb1b02)) (q (w 0x54c1d4856d0c6a 0x70443a863110ba 0x31ac32741c190de 0x18c433485f90bd6) (w 0xf645aa420f90ee 0x17ac33c839f0812 0x21d433485fb0be6 0x21dc3188861041e))) (q (q (w 0x70668c81c103e6 0x2ae2107c06716a9 0x83e43a820f09ea 0x21d41078cd50969) (w 0x84e18e8d54841f 0x85e2eb85c516a9 0x8862f584a70371 0x1e43698a7f08d1)) (q (w 0x17cc2ab80330eda 0x7841f086690bc6 0x2d541ec83df037a 0x84c02682170442) (w 0x1034314885d10c2 0x14c443584bf16ba 0x54c022857504e2 0x218203cc3190fc6))))) (q (q (q (q (w 0xc643f1807900ba 0xac40d24079870e 0x39434080e903f2 0x54c102849682a7) (w 0x15cc0db81c908da 0x19e443041a5808a 0x7e6107838703c3 0x85e2118515063d)) (q (w 0x83c43781e100f1 0x18d40fc89a50382 0x2df4668407983f2 0x1d9c2ae855b0bc6) (w 0xc7a0e0c62b12a2 0x7862ae876d0e5a 0x21da0fcc3871349 0x1220f9c07903e6))) (q (q (w 0x7cc439420f873e 0x2e141e28810847b 0x9341e48c76849b 0x95e6588824849b) (w 0xf02141c05d0fbd 0xa4e2b6820703fa 0x1320a4c14903a5 0x3cc48041d383b6)) (q (w 0x76e2a388ba81e7 0x15b40a482931242 0x22da0a4c1fd040e 0x2372149c9170a8e) (w 0xfac107429f9616 0x124402a8438841f 0xaee2e8804c8543 0xb0e1dc89f90099)))) (q (q (q (w 0x132174cae50099 0xe6402642eb93a6 0xbcc23a823085ff 0x38e0718a668463) (w 0x132179c61b095d 0x25cc026408d811a 0xc4e673804c8607 0x8ea006c00d0029)) (q (w 0x345474015873e 0x1dbc380870b0dc2 0x361038b0f038e 0x13201fc03f0569) (w 0xe4402642b5872e 0xb16162804c862b 0x13213fc27f0099 0x76402641eb83d6))) (q (q (w 0xc761c5804c83b3 0x132197c5d70099 0x9cc1d243358b8a 0x161398004869b) (w 0x9aa1b3c5df0099 0x9cc165426b84e6 0x1ee03d804c8597 0x1321b6c5cb0099)) (q (w 0x98c026426184c2 0x96612c804c84c7 0x13212ec25d0099 0x9cc530407580ea) (w 0xe2e580804c86eb 0x1321c8cae10099 0x9cc5e3405780ae 0xe6639b804c872f))))))))) (q (q (q (q (q (q (q (q (w 0x1321d2ccc50099 0x1e0c026407d80fa 0xf16574804c874f 0x132139c2731665) (w 0x204026415582aa 0x5160a2804c8103 0x1321e4c9f70099 0x77402644059402)) (q (w 0xb96172804c83bb 0x132215cb2f0099 0x5bc02641a7834e 0x37e06f804c82df) (w 0x13218dc31b0099 0x6e4026406f80de 0x113e249804c8373 0x13222dcd3d0099))) (q (q (w 0x88402641af835e 0x1360a6804c8443 0xe9425582bf05f1 0xe1c15a83c701ba) (w 0xe9659f87e4829b 0x229406f816f000d 0x3345ae890481bf 0x23740b7c7ff1122)) (q (w 0x20fc1c386311616 0xcf419f80010a8e 0x1a230c1370666 0x7ae20282f903d6) (w 0x178c174c2e90889 0x14c40dc876f0ab2 0x23f410383ed064a 0x230c3e2888511a2)))) (q (q (q (w 0x2d9459480030fe6 0xccc0408a1b0ada 0xe1c3188137067e 0xe048800108c2) (w 0x212040c3871435 0xd441a985a50246 0x156438782b90562 0x14c43828a790ede)) (q (w 0xeac0318045064a 0x234447e820705aa 0x230c3e288851026 0x2045b28b290fe6) (w 0x15b419f83330632 0x190432d83870c62 0x2024202c9a5064b 0x4dc0488003114a))) (q (q (w 0x4230814d070e 0x1fdc0b387ec8007 0x21223ac5891616 0x2c3c15c82b10b4a) (w 0x203446a81231362 0x196c50d8b5d0f7a 0xd441a98475134a 0x1c14383870f0d9e)) (q (w 0x18c416a83ab00c6 0x2161b586410506 0x3a607483f108f5 0x108421182b90562) (w 0x1a6436983e7020a 0x12fc3b7876d0e36 0x6941fa8b5a88eb 0x103425f853108da))))) (q (q (q (q (w 0x1b6c11c81068917 0xae41f387190d76 0x8041028ba50916 0x5fc31484750f36) (w 0x142211cc40d097e 0x1b1c18f813f09c6 0x41c35b86b903ea 0x12fc1a782f90176)) (q (w 0x13f40438556869f 0x18a434682f30ed2 0x72434386bc810f 0x1a04083806507ea) (w 0xd3c17c874d0176 0x2e9416e848b097e 0xebc026808705b6 0x103411c83a9075a))) (q (q (w 0x95c30e8531097e 0x1624585888910fe 0xa0c32d86310ada 0x1ec4314836b0c82) (w 0x1f94403817f10fa 0xe1c0a68003010a 0xccc2308319067a 0x9c40008137067e)) (q (w 0x236a001c0df070e 0x2c2c026c90316ba 0xa0c1c3827100cb 0xccc4478319067a) (w 0xcfc00187fd08c2 0xe21d8001026e 0x155c3ba85a30bcd 0x1d9c3ae867d0106)))) (q (q (q (w 0x3940db81c9034a 0x2cb45ad87290e56 0x12fc29886290842 0xf8c0dc4083881a) (w 0xfbc2558487172e 0x2c2c43f82570106 0x21f4444817f0c3a 0xc9404287e50f62)) (q (w 0x18c42b6833303f2 0x4141865b070e 0xad418e88a505de 0x121418c800306c6) (w 0x21e2308137067a 0x21c44780650ff9 0xbfc00082830666 0xcf424283190006))) (q (q (w 0x1012032c461026e 0x19440382bd010a 0x22940008333070e 0xc1b182b5063a) (w 0x4dc19e84850632 0xe1c3827108c2 0xe92032c61d0a85 0x1343fe40859646)) (q (w 0x2e4c113404d911e 0x2f340d582f6810f 0xccc4bb8b4f0936 0x19e402640df92de) (w 0x2141418003029b 0x25bc4b380df1616 0x34fa042c2eb01c2 0x2142a3800305d6)))))) (q (q (q (q (q (w 0x16bc5bd40038002 0x151c4b08890810b 0x6965ae88fc81bf 0x1fda0dbc2610b59) (w 0x13420d2c889034a 0x81c0e18aa303e2 0xccc4d2887f11aa 0xacc0708137070e)) (q (w 0xbc441687ed065a 0x121400189670002 0x4dc199804c8393 0x12144b3883d01c2) (w 0x114583404d8396 0x70c30e82130b72 0x3841c389a5034a 0xccc00082830566))) (q (q (w 0x121400189670632 0x1360e4804d026e 0x1e5c20e8507095d 0x1d7439682e30a86) (w 0x16dc2d8803d0e02 0x1da43b682b90562 0x128409483a10ede 0x14c419380510f36)) (q (w 0x1e9a094c40d038e 0x20da0d2c7a10682 0x20da0e4c5890b2e 0x7c61a083a3134a) (w 0x334138832b0495 0x89e1c3889c819b 0x6f422242398fbe 0xcba125cb97037b)))) (q (q (q (w 0x2fc6168603000a 0x90c2048007073e 0xb9a002c3df07b2 0x155c104820b01da) (w 0x25443b381c1060a 0x4842c286f707ea 0x14432d8377039a 0x90e20682cd0a62)) (q (w 0xfb42d6825d0065 0x90c12bc1b9066a 0x19940028acf0b3e 0xea4415824b07c2) (w 0x92e1ef8ace800b 0x17cc1cf82c7159d 0x1457e86690496 0xd6441289a51066))) (q (q (w 0xce41a083a303e2 0x69402680790472 0x4dc18c800100ba 0xd043f64005819a) (w 0x402e8005105a 0x932002c1370632 0xde41bd84090372 0x15240cc83ed06ee)) (q (w 0x178c33483a900d2 0x15c4256800d0296 0x21fc46a8621038e 0x13403c80010f7a) (w 0xce407d80050632 0xe8c13889a5026e 0x7c61ec8444834b 0x290c197869b1111))))) (q (q (q (q (w 0x331c43c85af088a 0xaac1e78603114a 0x5e40ca839f017e 0x13403c8001087e) (w 0x4dc19c80050632 0x2fe1d18271134a 0x2fe05f83df0889 0x156c3058d0304ad)) (q (w 0x70438386f70d9e 0x103416682071136 0x15cc02888fd1112 0x7065cb83e10bd6) (w 0xddc1bd8b531205 0xb342a4816706c6 0xf842f5825682cf 0x223a11cc0bf172e))) (q (q (w 0x290c2d785b9096a 0x56c1dc888e8497 0x6641f6840909ba 0x92c30b887900d2) (w 0x7040b3823906ee 0x13403c8001017e 0x269409b83390632 0x141d18271034a)) (q (w 0xf7c16340bf8752 0x19a42f9839f088a 0x2fe05f8afd0746 0x3dc46d824511d1) (w 0x17e408e808f025e 0xe1c1ec86310812 0xd0c18c8001088a 0x14c409b8229017e)))) (q (q (q (w 0x140268079038e 0x4be2f9803307da 0x10343f980c51025 0x1d9c380855705c2) (w 0xfbc2a1875b0eca 0x102408e80a308d2 0xf64298862100a2 0x111431885f9034b)) (q (w 0x1405f8571038e 0x13403c81370632 0x17cc01983ed0bc6 0x19a433583e1025e) (w 0x5b403f41c195fa 0xe1c0e0407f86b6 0x8a41a1807f06c6 0x2fc0268137000a))) (q (q (w 0x16bc1c381a482db 0x5b4452836519c6 0xcc1f6812f088a 0x19ac2f185f307c2) (w 0x40e385710cd2 0x4dc18c804d00f2 0x4be57e80bf000a 0x47408380c5102d)) (q (w 0x10b4204869902f2 0x11425f83d9081a 0x26943fb88d511fa 0x4dc18c804d00f2) (w 0x5b61ef80bf000a 0x1c04681861917cd 0x15cc028840d085a 0x11141c3816c834b))))))) (q (q (q (q (q (q (w 0x19a433585f309fa 0x2fd2097c12f15fa 0x19940de416d8ae6 0x338c2d781b9089e) (w 0x229404c83ed070e 0x8a41a183d5079a 0x2fc066812f026e 0x40268079000a)) (q (w 0x72c2dc87fc8383 0x196c67181c1005a 0xf3445280790002 0x2fc1a180cd025e) (w 0x4dc02680050452 0xf9c07e84b2805b 0x7d4498871919f2 0x8cc36b86d90db6))) (q (q (w 0xd9402881bf0566 0xf1c08e840881fb 0x4744708816823b 0x12fc07e83b103c6) (w 0x235402288fd081a 0x11c2b6802d0fee 0xd941678387134a 0x2641e988a507da)) (q (w 0x33409783a9079a 0x1411480bf0686 0x13403c81370632 0x34a413640058002) (w 0xb605380ad086e 0x32002c0810009 0x338c452400d8ae2 0x19c00240478b5e)))) (q (q (q (w 0x3374000404d86de 0xa0a040c04d000a 0x2cc407080bf829a 0x140008081036a) (w 0x2fa066c04d1616 0x1345858b31036a 0x2f4205fc001000a 0x1b84216411d8576)) (q (w 0x1142b9840d0466 0x6fc33c88db1206 0x17403c811d0566 0x162418c83330972) (w 0x1345858741134a 0xf3433584fd0072 0x140008081019a 0x53619980e2825f))) (q (q (w 0x236c26081a51205 0x17403c81e30cf2 0xc5403f41a58fce 0x5d4122407f879a) (w 0x69403f8419135a 0x13f4040812f029a 0x316c01c866b0bc6 0x40668c0b079a)) (q (w 0x1fe0268b0b000a 0x64c260840d0919 0x192040c8db1206 0x71c21280659292) (w 0x19e404040cd8a62 0x1fc0708b0b00f2 0x140008c0b0726 0x5b2040c04d00f2))))) (q (q (q (q (w 0x64c29886f70ece 0x14446d89151206 0x13f433385e30cf2 0x2c2c070804d0102) (w 0x1e41c9828300fe 0x20600280011816 0x2044d285890239 0x1b4c20682168103)) (q (w 0x1b5c36f890303ea 0x130402285730466 0x6fc0028b0b11b6 0x19e400080e10566) (w 0xa0c02680050102 0x302c00080790726 0x4026800519ba 0x4c1a682308103))) (q (q (w 0x38404080030666 0x1fe03f804d1816 0x13400280bf19b9 0x104414a807f0002) (w 0x2d6420f404d9616 0x209203fc47f08de 0x155a040c2090402 0x1d1436780bf8536)) (q (w 0x1a0403f87771586 0xac20684bb0a62 0x1c04546882480ff 0x2d6c3b2803d0016) (w 0x38631083f518e6 0x9f43ad8767017d 0x14c4340807f0eee 0x21f203fc02b081a)))) (q (q (q (w 0x52a05fc82b040e 0x338c47c8377011a 0x2d4a08ec0011486 0xd8c47c812f86ee) (w 0x25bc03c89610002 0x107c27f414d809a 0x1bfc0fa86d3063e 0x4740a682e30dee)) (q (w 0xb4c0158207040a 0x12ec20680e100fe 0x2fc4af83190a62 0x188454189610102) (w 0x15b44b7807900a2 0x13426682710c62 0x3242015c65b000a 0xb8c090814b011a))) (q (q (w 0x12cc3a487010342 0xb4c015882501da 0x432d80e100fe 0x18c42b6895f0632) (w 0x25bc03c862100a2 0x103400284bb0a62 0x133413880bf0102 0xae0268a8312c2)) (q (w 0x1fe59a808f159d 0x1fe03f86791079 0x401581c715b2 0x19c4b78079134a) (w 0x13454184cd000a 0x1403f80008057 0x482040c04d1506 0x20456c85b31a0e)))))) (q (q (q (q (q (w 0x25845418001104a 0x18842668271134a 0x206026896f00f2 0x178c0fa80ff0ccd) (w 0x188413e82110eb6 0x193a05fc1c7081a 0x16bc2d8888f1976 0xac0408207017e)) (q (w 0x1e4266827112c2 0x19c25d804d12de 0xf7444d402b800a 0x206385870112da) (w 0x2040a68129111d 0x9c0a583e9011a 0xe8421285430566 0x258400081c70942))) (q (q (w 0x18c42b6895f0632 0x14c44b780790c42 0x1da43ae876f0e02 0x1334138802b0f36) (w 0x48403f4027809a 0x1dbc3808027104a 0x4033802b0f36 0x1e44b08a83000a)) (q (w 0x134266827112de 0x1345418832804f 0x1dbc37081e48057 0x178c35a8b0f08a2) (w 0xecc1da866901e2 0xa405a81670752 0x3ec0008ca30286 0x18c42b6895f0632)))) (q (q (q (w 0x1e401584cd04e2 0x9c442804d12de 0x32013c04d12c2 0x21fc269882d015e) (w 0x2c2c00080270f7a 0x9c44b08a8301f6 0x1e44af8319099a 0x782006c04d12de)) (q (w 0x178c47e84bb081a 0xea464e866909fa 0x2354028856d000a 0x81c4b780791616) (w 0x7244d289611112 0x13341388631001a 0x2fb42ae4027809a 0x1c1c367840d0262))) (q (q (w 0x140138a6311fa 0x1442b6895f0632 0x1e41668b0b11aa 0x2584444820712de) (w 0x18c400681c9134a 0x1602684cd04e2 0x2006c363025d 0x2412013c00501be)) (q (w 0x1f6455989230252 0x81c31085751196 0x13344b7827103e6 0x14000854711ba) (w 0x24143b38cd88053 0x7cc006896d0dee 0x2374266896f04e2 0x20fc0148547000a))))) (q (q (q (q (w 0x1400082930a8e 0x9e5418b0b004e 0x18c4319833f0275 0x9e00280270b12) (w 0xcb40e3800d0319 0x7c40f80270ffe 0x2642014c0050a8e 0xc04f82b306fa)) (q (w 0x2414206802903e6 0x624260816f103e 0xe541b88633003e 0x1ffc022832d1246) (w 0x71446e87410526 0xae0028547004e 0x13600285470215 0x1b6c0f98d550005))) (q (q (w 0x248c01587190052 0x13419680450cf2 0x1d0414981370982 0x151c3ff81c511ba) (w 0xa60008027000a 0x6fc0c083830405 0x1ffc2a380008057 0x84a026c027000a)) (q (w 0x20fc58588dd008a 0x1400082930a8e 0x7e402680290632 0x11642404079844e) (w 0x1e603c809080ff 0x1e400085470729 0x1f40a54079800a 0x12ac06d80071a2a)))) (q (q (q (w 0x2d6c40f83ef078e 0x241425f840d1826 0x14c446e8045072a 0x2c2c2b881c70c42) (w 0x20fc48b83870122 0x14000854703f2 0x89c02680290632 0x13603c800303e6)) (q (w 0x34fa03cc38b0889 0x40028547003e 0x3ac5a0401f809a 0x237448281c30982) (w 0x248c1db8b0b0526 0xccc15988910cf2 0x62401483190006 0x151c02680270ffe))) (q (q (w 0xa7a040c0050002 0x2040f9804d0056 0x7c40f80270ffe 0x23600280010a8e) (w 0x6cc0e383a70525 0x23458588dd0406 0x62404081f306f2 0x207c02680270ffe)) (q (w 0x140008547003e 0x248c1db82928103 0xcf40f9861f0c42 0x151c0028081107e) (w 0x252046c0290002 0x8fc37f86bf046e 0xcdc0f98891011a 0x207c040883f067a)))))))) (q (q (q (q (q (q (w 0x42a387ff003e 0x9c0148319009a 0xb142244001800a 0x7e0208472800b) (w 0x1aba013c0011241 0x1192014c54b048e 0xeb4226806b04aa 0x13613d8277075e)) (q (w 0x1ae07280bd0201 0xd2417a842b0225 0x2360e983128103 0x70c2dc8389030d) (w 0x27e15885e08123 0x206a057c3b508d5 0x35c0f540b58002 0x116c1728112817f))) (q (q (w 0x37606e80b481b7 0x28206fc1b7000d 0x9640d840a181de 0xcdc09b40e18432) (w 0x3c61e380b481cb 0x27ba07fca230169 0x34405a410b8ada 0x4760ca80b481a3)) (q (w 0x9a097c3eb04d9 0x346c17b41318552 0x50e0ff84388277 0x944093812300fd) (w 0x1e641a883530c96 0x4c203fc6410e22 0x441d41238752 0x20a414180268297)))) (q (q (q (w 0x25e18c8333012e 0xafa008c5ed0021 0xef400a414d83da 0x223413380c2802b) (w 0x9d40668585114a 0x15c4694843107de 0x3360e3837b0a62 0x16c06681ff02c1)) (q (w 0x9c0cd80330802 0x8a41a588bb03b6 0x19202dc2df0002 0x31421889db07de) (w 0x15b405a85311a52 0xb40cb80a7025e 0x103c0b5805b015a 0x18741f583850992))) (q (q (w 0x247c1bd81db004e 0x22ec3fd81c70396 0x65c204402d8002 0x2f341e1405b87da) (w 0x2ec25583ef0106 0x1140e38027150a 0xa12032c4bf0aea 0x3554206833504ba)) (q (w 0x1bf436986930846 0x278c646847d0dfe 0x5e423b823b0812 0x16c019828d00ca) (w 0x15d41bd87d31192 0x304c05a841107c2 0x18740e38901097e 0x236402281cb123e))))) (q (q (q (q (w 0x76c013826f005a 0x16e00087fb1176 0x1bf434983e50465 0x1140e3847713c6) (w 0x21422740658aea 0x4140f28d5508da 0x1bf435f8693128e 0x12fc2ba80450dfe)) (q (w 0x229462d888c8107 0x31c041842519b6 0xa342f98065150a 0xdec30e87d31192) (w 0x9c1378045038e 0x1fec25f88bb03b6 0x2bf41cb40658002 0x30c1e68a6702aa))) (q (q (w 0x109466d88a5111a 0x562042c1c70002 0x41423680830402 0x1afc25f8a85018e) (w 0x8cc158822f0dfe 0x15d40e386fd0d26 0xcbc0124083808a 0xe440598c8d00c2)) (q (w 0x8cc6aa82ad00ea 0xcc04286fd0d26 0x16c1fc840300ca 0x240425f8c13016a) (w 0x247c1bd861d07c2 0x8a41a581c70396 0x15d43fd804505be 0x9c137802d11b2)))) (q (q (q (w 0x9600088bb03b6 0x232420a81790105 0x72c48f837b0c3a 0x1a4c0f280250ff6) (w 0xb446c85750dfa 0x22ec0ed802704de 0x1034176405b8002 0x11f41ef8423191a)) (q (w 0x63c02d40618002 0x304c05a8061082a 0x18742088901097e 0x1b4c01281cb123e) (w 0x1a4c11781fd0dfe 0x1140e385750dfa 0x9c137802d11b2 0x43fd88bb03b6))) (q (q (w 0x21460980b4804b 0x1144808025097e 0xdec30e802d11b2 0x1fec0e381cb123e) (w 0x9c13782290696 0xb7c00088bb03b6 0xea40298308804b 0xb61668a6d01d6)) (q (w 0x316c110896b1149 0x1bdc4a8802d111a 0x3142f589db1202 0xf1c1ec80b5191a) (w 0x9bc0e3802509ba 0x76c013861d0ff6 0x72c48f88bb06f6 0x4d40c540258002)))))) (q (q (q (q (w 0x9ec1f3825102ba 0x1c34376871906a2 0x26c37b86fd126a 0x1904167827906e6) (w 0x16e415983a90132 0x88457e81c7114a 0xdec3e9800918b6 0x3ec0e5891f1176)) (q (w 0x76c01385eb004a 0x7f4153402d8002 0xea43c6854900a7 0x25b437b895115fa) (w 0x44019405b804e 0x90c0dc833507da 0x34a403888d90ade 0x16c41d859f1192))) (q (q (w 0x94480802d111a 0x72c48f88bb06f6 0xea45cb83e10fa6 0x40ed802715fa) (w 0x88c097817c8023 0x2e5c1f080c10022 0xb4446805b1076 0xdec0ed80270bd6)) (q (w 0x40e5891f1176 0x40ed81228023 0x20ec197831a805b 0x16e000896d0242) (w 0x1bdc4a880530f19 0x76c013802d00b6 0x72c48f88bb06f6 0x14e0008011191a)))) (q (q (w 0x16e0e6819d1521 0xc1407681d101cd 0x1c2c29882cd00a2 0x1dbc3b4870105c6) (w 0xcbc30185e30aae 0x10342b7805b058a 0x152441d807111b2 0x14430e87d31192)) (w 0x72c48f88bb06f6 0xf7c2238901004a 0xb340008011191a 0x1860298d290a62))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,249),(1,16711589932),(2,1062960024320213036),(3,1327236),(4,16644497448),(6,139092583489589),(7,2353017036080757964170407656497157),(8,1058401444212178997),(9,140200014946461),(10,990904629641551968),(11,846806604211158374365969178694),(13,125357748953229),(14,64),(15,1480737233094692327422290854748166),(16,170161456581016519663373506318195396927538),(17,136902687375456),(18,684602675140427829),(19,2080894),(20,1076490068884758630),(21,29319144589005041095122969),(22,835647),(23,93089354384378223936118804),(24,819752450236145826),(25,11678236816),(26,122607426191521),(28,140200283398246),(31,732891937394493123879929847825),(35,71635717464888489873416233),(36,999917878492004448),(37,62870636594534725597626501),(38,224496517633702051110784440429413223650274833057579014),(40,974901),(41,3763590707379429630005),(43,11879563308),(45,309516143387771241878174212141),(46,1148453642865803289),(47,7379517376985113370756),(48,3726674682542176002101),(49,93695551342179360338010153),(51,17114685537),(52,140200551866512),(53,693273021577830163784080236563),(55,129757741097004),(56,905332388095271008),(57,497709628789835538729289326688),(59,124826203092717423957598263),(60,918838790138863660),(61,86321126219820),(62,102815277228076),(63,38365811934417415478852602962684551777559777509382),(64,74960337611633372882468908),(67,1062978170289299500),(70,125907236053036),(71,16980476109),(72,1032479775533247787902085439517),(74,4648966851880647196697),(75,9187311814155498094632),(76,140200551833744),(78,1148547661110517862),(79,732891939128577147048250646536),(80,15772459110),(82,2535551286409799707734708096147464),(85,544758906068948990119115890784),(87,17614096549201299612075528565802795014),(88,74955799158579208879579161),(90,1277980),(95,103366240968748),(96,11879653534),(100,1031445275443667077),(101,163423802475829895813851561988),(104,10268876828),(105,1116992224263086229),(108,7969822202239789465736),(109,842272647462830124),(110,12147925020),(111,1071986469457920044),(112,824254950083420204),(113,77075920911479125285470311),(114,136901479964768),(116,137490028736778762099179811403584896106502),(119,15638241382),(120,14831845404),(121,5030488226941050578894585420029977),(123,10604445847),(124,65288709594695617777664136),(126,9500741993869500067702028919354185931919250890760),(127,16980074524),(132,8117540265619965067360),(133,16711753833),(134,824258248886706329),(135,12148088997),(136,16643440680),(137,12148031637),(138,130854165962854),(139,67405584157618780838723720),(141,534850550051423518200377278596),(142,88520954478620),(144,11363649248705267540013),(145,8456552511),(146,130857589080240),(148,93546701835827399253224833194959567599432638325374982),(151,1148528417710063712),(152,12751716454),(155,16711614560),(157,1031425481885515816),(161,7969930299079092404326),(162,507612847020255638760138440748),(163,125906699329684),(164,57728051781671),(165,1376296),(166,887313592546156709),(169,1814552551833783966794040988508782424703842140082917130244),(172,17114718310),(173,309521885859327508242703425577),(175,9150616505835381342361),(177,16980574442),(180,990910676351598740),(182,886400735498758529248056123433),(184,413509755853664142514096283689),(185,130855306838118),(190,130857454600294),(195,1032479775680835256241600561188),(199,88521357631584),(200,88521357598816),(203,88521223315552),(204,88520954880096),(207,311994441391885296072235548678),(208,93091568047717962198982692),(211,125905088454700),(212,127557107327020),(213,783718705347731559),(215,846770199038361644),(219,1071986469458173996),(222,128657760387168),(229,2072672),(233,125905155678252),(234,828761848581218457),(236,99516876611628),(237,2031743),(238,8117414157133615767596),(239,130857454321766),(243,1058473471150301353),(245,103366240927788),(247,1071965574308085862),(248,15705284704),(250,3383639),(251,130857521430630),(253,2072796),(255,15638012006),(262,9150634524630863642727),(263,8191327256759149731936),(264,33249445000048515221987369),(265,2535556246632622053998949011103752),(266,74960263297666644355293209),(269,96218475946086),(270,100616522457190),(271,10805772439),(272,1148547109877448748),(273,15637749862),(274,584378729834503880285938278503),(277,2535558723117052854100721871953958),(282,777463219196383572383053897757),(285,990910679035936864),(286,1474612),(288,8701393906630612214259998047576086),(292,140203773485158),(301,101167217844377),(303,136901546942560),(304,129204093214764),(305,129205167022124),(308,12148088985),(309,837765199679471661),(313,131403116503085),(314,15705120965),(318,107598678076772488548261924),(319,103915325792300),(320,128658431582413),(322,1148547663123529830),(323,1071967224515027046),(324,1148518520897798246),(325,140203102093414),(328,732891635790277062173288349721),(332,17114062950),(336,8560262138234817159313),(338,309516445692932055387276156969),(339,17114120294),(340,17114316902),(343,14610114067294798987270),(346,103915996815404),(347,851282596235280429),(349,15906676780),(353,139100368404524),(357,797232802831663149),(360,140203102109798),(372,130857588367404),(373,16980025388),(382,1148547661311844454),(383,139100905971756),(384,11437260579666835849238),(385,127558718095404),(387,129758144053350),(390,15571132580),(398,103916399665196),(407,15906480172),(410,15906725932),(413,33249260523578037876727849),(419,1121496367068815385),(422,1135011022429716525),(431,9408668240538890272870),(435,139104127393836),(438,139104127639596),(442,881488572200130949032610013229),(450,14564270176),(451,16711884896),(460,125907840032812),(462,6003850765341303988623667343007752),(463,95668317397088),(476,16980353120),(477,129208187142246),(478,14563876960),(479,122610379333728),(480,140203303157862),(482,136351589900332),(483,14832345184),(484,74960337611633371808694316),(485,121509793472608),(492,14832738400),(493,1144019320927797409),(495,14027432032),(496,140202699120736),(497,122610379268192),(501,14027399264),(502,14026940512),(507,121510061940832),(509,119310501748832),(510,1876169),(515,121510598811744),(516,990910679237263456),(517,136345415131161),(519,999920078052524128),(520,1638599),(521,999920078052130912),(524,14966571105),(525,941364485729419361),(530,11363649248705535975465),(531,2474741204868184376578898745770025),(532,267426182052032287033119842345),(537,15237406969484752117785),(542,32947139744651717296799788),(545,15237474527328661594185),(546,1917132),(549,6789122479188067024992),(550,1765436344710070278),(551,1071986467646193708),(555,8560262140434176327816),(556,1841997538375368710),(557,842272647463206956),(568,269902968419188930727979065381),(572,14462540113055049785350),(573,29017208385589903601303558),(575,262470491963644302907209203716),(577,21763063050494030152540164),(578,136901345615968),(580,1071984268623028382),(586,140200014766176),(600,103367511432038939214929939),(602,16980476000),(603,136901480063072),(609,1071986469257158752),(610,139100771754080),(611,990910678767501408),(612,120959769247840),(621,990899680429899872),(644,12913288357932669026334),(647,17047478430),(675,1040449),(701,16980574304),(711,16711983305),(740,136355348521004),(749,16643973223),(755,1648386740300103726),(777,13540207406371123019780),(785,1116995524073168924),(786,2072813),(816,124824800887934903998930969),(822,846777347407552660),(830,14499438098204019703812),(832,14647012050793696116740),(833,118759403888793),(834,138550947848245),(841,3481897),(842,3514653),(844,3547417),(845,31132238197548901095252000),(849,3219725),(852,126940679326662691903455254),(855,15705350341),(856,1026932878649893029),(863,3514649),(865,3219739),(871,3481959),(873,3514697),(877,3449129),(880,3547433),(884,3416365),(885,824258248618221716),(887,3547437),(902,3383611),(903,3416379),(905,93697912764113224678694962),(909,3547457),(918,3514711),(929,3449175),(933,1062960024790573201),(942,3416421),(943,3449189),(947,3383655),(959,138549337817212),(970,3416445),(987,257522661221276436268543426585),(992,10604470301),(1048,138555108892737),(1076,1135035763789889564),(1089,1134996177076527228),(1106,1523770),(1112,136354273919004),(1140,56219662739487185380483108),(1142,139104865829085),(1170,1116991667996926007),(1174,16644940005),(1176,3416373),(1178,3449141),(1181,105015844192401),(1183,103367511472571335861411862),(1185,93091568025198314727579668),(1187,3481957),(1192,3383607),(1193,215421214094099937019488895001),(1200,16711606425),(1202,11363757331797856657428),(1207,16711590041),(1220,101167217803417),(1226,129757741818020),(1230,101716973527080),(1232,990910678432129177),(1240,26296534919090384597655577),(1246,101716168220724),(1251,16644939820),(1256,16644325508),(1259,136351589933221),(1268,124522606299482950872514580),(1281,2190755283370248495375868175425577),(1285,1117023565176963248),(1287,16980574445),(1297,16980074653),(1299,7969822190145161461893),(1306,94905178138069340432818202),(1308,846779546565075101),(1312,1117018063993380901),(1316,129208187396292),(1319,16980418780),(1326,732891636823294734149783724068),(1329,93695551328666912121307177),(1331,1148520721666203814),(1334,93694961032856553415655449),(1337,13134568225872584024105),(1339,94906986175694842307764274),(1342,14966800539),(1344,103366442524825),(1345,16711491737),(1354,309517654655852345188011106340),(1358,93091568047717962198982676),(1359,534852968530387177594783252633),(1360,19275590939496133135402816916963885064),(1361,2353026940205645760928668862193700),(1366,1067482319874031792),(1367,1071971074013790377),(1406,17114685630),(1415,13208364209366676987945),(1423,732891031327367254858969456648),(1432,100059920670745),(1435,742796666782169733297973993489),(1454,3800421132487614603289),(1460,5679545161548999289758971408359432),(1462,17114316911),(1468,84628054292737532555853841),(1477,309516143387694676285791215654),(1484,107598678072269438676475945),(1489,693275741660924309344107044884),(1493,107599010100150317097525289),(1510,17114194087),(1517,2393557092557860778727296989315092),(1520,9408699767387495653534),(1535,136354811256997),(1537,14966767767),(1547,107598382910851808959569961),(1559,905319193217540233),(1562,16980476138),(1566,7969822190145161576581),(1574,8818602117611753029788),(1579,2231322579063310946032723608133657),(1581,140203705983159),(1590,136350314766485),(1600,16040960204),(1606,16644915404),(1640,11437427216151650689062),(1645,93091568047718511887687716),(1660,93089686439286747905204244),(1662,13134644787066249257001),(1665,93091568047714663261380649),(1672,136350314733717),(1681,1117002665797935145),(1683,136351656124457),(1684,1630311),(1692,138555109056565),(1706,732891031327407791653662302216),(1710,1116976274834137129),(1713,136351589900328),(1714,1116991667996925993),(1715,1116985073611890761),(1716,136351657033785),(1721,59489240650537402473281080076882337830),(1726,2072764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472573 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x113a032c3d90029 0xcbc03280930be6 0x9c0e5891f00b6 0x32341ef802503b6) (w 0x16e02980010022 0x1c441d8b6d0675 0x1841d4805b11b2 0x76c01380531a52)) (q (w 0x72c48f88bb06f6 0x23a2029c001004a 0x22ec0e5891f18b6 0x14c4468009038e) (w 0x14c400081db004e 0xf8422e8a9e80b7 0x17cc1cf820f0476 0x76c01383fb00b6))) (q (q (w 0x4464683df004a 0xc5a02dcd290002 0x6a402b809901ea 0x8442d785b90c0e) (w 0x11c2ff4061881a 0x7f403085e318b6 0x16c46c820d0252 0x14e43e988c90ae2)) (q (w 0x247c45d837b0c3a 0xf7c48080250396 0x241148011191a 0x76c0138053111a) (w 0x344426d40478002 0x305c32583ef09ba 0x19ba02dc5750c3a 0x16a030c3e107aa)))) (q (q (q (w 0x27422788d90b72 0xf7c00081cb123e 0xa84144406582b2 0x16c46c83fb03fe) (w 0x18403285af08be 0x1bf449a89470f32 0x4544528641084a 0x2402381590072)) (q (w 0x446468053111a 0x22ec1bd81db004e 0x9400081cb123e 0x11e079888c8023) (w 0xb7c45d89250021 0x151c01340538002 0x23642ba891280b7 0x449640618002))) (q (q (w 0x5f2038c06100cb 0x469180710052 0x22ec08580610ada 0x30bc07c402980b6) (w 0x19e41cf820f07c2 0x86c26580d71176 0x5642b682870782 0xd34336405b8052)) (q (w 0x271c1e080310072 0x34c09783eb05fa 0x4cc32282290cf2 0x22ec2b6802900b6) (w 0x16e1e286ea8063 0xfec02a8199023d 0x1c610e82a680ab 0xbda02dc0d700b5))))) (q (q (q (q (w 0x2f84153407581a6 0x151c01382a90532 0x1d40ec89888107 0x8340ac4075878a) (w 0xfb422780858c0e 0x18204ec089004e 0x29da018c5710062 0x17ac38285ad0e1e)) (q (w 0x1a056c2d514c6 0x21c056828504c2 0x267418c85c900de 0xeac1b181db004e) (w 0x1d445d805b111a 0x247c18e88a50c82 0x20a043c0bf05fe 0x21c489861d084e))) (q (q (w 0x247c16a83ab0c82 0x2fc18e82ff114a 0x1d418c899d1176 0x180a02dc05b111a) (w 0x1341f34075810a 0x61c38c817f09c6 0x1b6436d80b50dd2 0x23240228d550026)) (q (w 0xacc0ed80270fa6 0x13645d837f0b72 0x1c44e880190095 0x229402687fb0332) (w 0x358c1e281b30072 0x76c0138bff1226 0x119c05940198136 0x17ac3fd8c8d0332)))) (q (q (q (w 0x84c3028037008a 0x236403a8019041a 0xf140ed80271176 0x244c6b1806113ae) (w 0x1a8c036401997fe 0x56c09e877508a6 0x190412a83e70bce 0xea40b6827704f6)) (q (w 0x1d9c38d86ef114a 0x299c18889010bb6 0x1d6c3b28205007a 0x14c45c582130356) (w 0xacc46c81b319fa 0xdfc2dc81db004e 0xde045809b1176 0xdc03880d30895))) (q (q (w 0x275c1f680190152 0x9c5ff89131ac6 0x66419883c503b6 0x229200cc8bb0cf2) (w 0x13410980378072 0x26c00c87fb008a 0x358c03088d90366 0x76c0138bff1226)) (q (w 0xda00cc8bb078a 0x2d43748b37009a 0x84c6aa80130db2 0x16e40ed8027008a) (w 0xd7a009c8bb06fe 0x1fec198831102e2 0x6cc00c80990026 0x358c159806111b2)))))) (q (q (q (q (q (w 0x2ffc48988bb078a 0xba00cc1db004e 0xe3405a402f818a 0xe62208280806f) (w 0xff40148d2305a1 0xf60a280788053 0x1ec0ab8165035d 0xd8c441877f03ba)) (q (w 0xddc342807d06f6 0xf2025c379016a 0x12c03e877f06ae 0x220c3bf807b02ae) (w 0x1a1403e837b06c6 0xf61bb8379016a 0x1f43bf807b035d 0x21a413180b506c6))) (q (q (w 0x1a141bd8379007a 0x1a41ed404b86ee 0x4b451c835d029e 0x98c02580930112) (w 0x1dfc03d803d10d2 0x1f41bd83631106 0xde405a83770d0a 0x4464400d801a)) (q (w 0x12e00087fa807b 0x151c01380670969 0xd9c047404d86da 0x1542026c04d088a) (w 0x448f40678932 0x108c1f9847a80d3 0x27c0a9817b0842 0x41c0818b79081a)))) (q (q (q (w 0x104402284bf0516 0xa41fe890111b2 0x17407d80251226 0xf41948547004e) (w 0x1bfc36986bf0fa6 0x1b633c86fd0d26 0x2ec30f8329153a 0x33e2038cc6d0346)) (q (w 0x1c4452807d00da 0xca42a3802700ba 0x1b663681a30176 0x3ec48986790049) (w 0x38c44640718652 0x3ec154890116ba 0xf3402340758452 0xff446c80750752))) (q (q (w 0xb3c2058aa0808f 0x23640228047114a 0x2d40bf807107fa 0x3416f834b00da) (w 0x9c02e822901f6 0x2ec30f83290a8e 0x2d7448040478002 0xb4403a83cd111a)) (q (w 0x9448983fd11b2 0x8a407d82df0696 0x316c626844480db 0xf1c1ec83cd092a) (w 0xe1c09b84ab0686 0xb7c33c806d004e 0x9c02e822901f6 0x229402383290a8e))))) (q (q (q (q (w 0x1e600087d280eb 0xe1c52082bb00cd 0x6cc05a83c70956 0x25940d08d03018a) (w 0x151c013805d05be 0xb3c023861f0652 0x19a03dc67900ea 0x5c4968bcd0356)) (q (w 0xa2c031840d111a 0x104448080251226 0xe1c1c2834b11b2 0x14416f84ab0972) (w 0x9c02e822901f6 0x1d402383290a8e 0x1bdc0fa89510cf2 0xfc03f401780f6))) (q (q (w 0x2bf421e80290752 0xb3c3e9802500e2 0x49c23886fd0d26 0x11142cf803d027e) (w 0x50422a80fb07b2 0xf1c05a80c502fe 0x192c37f86950cf2 0x24d43cc801709ba)) (q (w 0x1d4320861f00f6 0x151c013805d001a 0x8d200bc0010652 0xea407e403f875e) (w 0x10344468afd0442 0xb4448084bf16ba 0xa446c80450d5e 0x2294012891307fa)))) (q (q (q (w 0x17407d800100da 0x5c1948547004e 0x5e034867900d2 0x150a012c00111b1) (w 0x244c29885710c42 0xfbc1ff80010552 0x16bc57e8c34808f 0x4154891314e6)) (q (w 0x17401786fd128e 0x151c0138017009a 0x23b2031c3a90652 0x163c527858b1492) (w 0xea4012804700c6 0x24d44a3871907ce 0x2d4015802f0dfa 0x13415981bf001a))) (q (q (w 0x151c013805d002e 0x1112015c1890652 0x19a42d380170ba6 0xbe2a380270752) (w 0x1094023c0011225 0xbc1f387171262 0x17402682b3001a 0x9c32781890652)) (q (w 0x288c45284f90a8e 0x193c2e6802b002e 0x72c00b802b09f2 0x10c1ce4017802e) (w 0xbe1de89a08057 0x22ea021c34104bd 0xc02d405d868e 0x176598805c80b7))))))) (q (q (q (q (q (q (w 0x25a031c5c3060d 0x44e34067867a 0x1c60068cda80db 0x79a03ac2c90e95) (w 0x18b4258407b8b1a 0x1fe0e980e080fb 0x1ca042c5470129 0x74c18140738616)) (q (w 0x226314816c810f 0xaa01fc369007d 0xc1e4402b8642 0x8631f80208117) (w 0x9a040c0030101 0x1994013408f879a 0x2560ac80268127 0x9a04bc5eb004d))) (q (q (w 0xf5401340998be6 0x27e1e980268137 0x9a056c3d1004d 0x92401340b3879e) (w 0x30e1f08026817f 0x9a062c66f004d 0x19ac01340c78cd2 0x9e3338026819b)) (q (w 0x2d2069c65b0a1d 0xe6c05a40cf819e 0x38e27c80b481c3 0x2d2073c3cb0169) (w 0x63c05a40ed832e 0x3d615a80b481e7 0x66a05ac1510169 0x4cc1a640f98266)))) (q (q (q (w 0x3f609982b681f7 0x5ac0608aad04e9 0xfac2648599081e 0x41e04b86028207) (w 0x113a085c099018d 0x3045574127866a 0x2fe05f81728253 0x194a096c419004d)) (q (w 0x13f4013412f81c6 0x3c425541338bc6 0x23c063413581a2 0x103425f8420827b) (w 0x5060ff84c2827f 0x2cc019862500e9 0x2540f74075815a 0x50e1f58142828b))) (q (q (w 0x20ec025832d1175 0x23c07d414f8002 0x32342d38a81018e 0x54602d81db08c6) (w 0x154187815b017d 0x229401981190c82 0x9c047809f077e 0x244c08e80cf018e)) (q (w 0x323403281510b4e 0x3594086805b06fe 0x20ec45d81db1ad2 0x13740e58001123e) (w 0x1560a7831908c6 0x15411480010011 0xf8c0bb84888233 0x53e1118027018e))))) (q (q (q (q (w 0x5460278319144d 0x5440c883f70911 0x2234029891282a3 0x17602e87fa82a7) (w 0x402e83bd02a1 0x3620a8c11900aa 0x13c18c840701aa 0x300c61e404f80ba)) (q (w 0xef402e83190092 0x154000805d009e 0x13e0a885fd0232 0x35600081530479) (w 0x15418c81d5000d 0x4642e080d5009e 0x1114000811900ba 0x13e2318c8108c6))) (q (q (w 0x15638287691ae5 0x4206ac00103b5 0x40328913009e 0x8b40fe80be8233) (w 0x56c03081c30566 0xfc423f415186fe 0x73c01083050172 0xeac51a853d0376)) (q (w 0x14c413e862b05aa 0x240a7888d0ade 0x13c46c81511076 0x169c2cf87d31192) (w 0x254406a8463191a 0x1e7437087930e1a 0x190432587990ebe 0x187403688bb06fe)))) (q (q (q (w 0x448f80651226 0x862d784dd0396 0x2234298862b00ed 0x169c41d8009029e) (w 0x1e4c06a8463191a 0x22ec1bf86410c96 0x194489861d00da 0x13740e58001123e)) (q (w 0x5fc07840778b5e 0xf5c1f380730096 0x77c14e80c30752 0x7fc3028027018e) (w 0xfac03b815b0566 0x192c3ce871b0042 0x16bc26e88a50c82 0x118c64685a7009e))) (q (q (w 0x35403289130c3a 0x247c03688bb06fe 0x50a010c1cb0002 0xefc16580a9093a) (w 0x181401381df053a 0x20ec50183eb03fe 0x31c06183a90252 0x1b402785af004e)) (q (w 0x223445d80651226 0x169c06a8021027a 0xfac0008463191a 0x2fc382871280e7) (w 0x70c2148091152a 0x184a03bc37f00c2 0x82410585e7017a 0x3ac3db8c5717b6)))))) (q (q (q (q (q (w 0x12c0bf800f097e 0x53c341856f0a62 0x18b407880771076 0x13f41df83a91202) (w 0x1cc46c8027018e 0x22ec010813d111a 0x187406a8119047a 0x1942cf85a71226)) (q (w 0x23243e9806d191a 0x13740e58001123e 0x8602784630b5e 0x24a027c09f018d) (w 0x84024860301a6 0x37407a81ea80db 0x1de04b80c680e7 0xc4205cc0970b59))) (q (q (w 0x38409740bd84e6 0xcc40a6802e817f 0x77a069c0d70dd6 0x1b420440e183ee) (w 0x2ce059810a80db 0x29f2085c011008d 0x30c05a80330166 0x1024209801b07da)) (q (w 0x3441de81350992 0x12a00dc11d01e2 0x46611e80b5802e 0x1ce00d801d00e6) (w 0x13a094c1cb0ff9 0x3b401980998132 0xd2400c84c901e6 0x3c400082f905ea)))) (q (q (q (w 0x198200cc01b01ba 0x84c44686d7005a 0x23640228013163e 0xacc02381c300c2) (w 0x2232009c001003a 0x3b44a980330132 0x4c264817901e6 0x240400c8037114a)) (q (w 0x8f4000804b01e2 0xacc00d80b506fe 0x72c0348073003a 0xc6ae40198296) (w 0x74193823d00b6 0x47c054806c8037 0x13c1df83e30066 0x323404b80c7004e))) (q (q (w 0x131a01bc11d01ce 0x1ac4375406187f6 0x1841de802f0476 0x12146b4810d006e) (w 0x8f418c811d019e 0xbe00e8019064e 0xbc01bc1371ab9 0xbe00e80190632)) (q (w 0xc6401781371075 0x49c17440198032 0x9d46948430805f 0x29c0178097012a) (w 0x1324207816b01f2 0x9d4197846880c3 0x28c0178097088a 0x13241f5816b01f2))))) (q (q (q (q (w 0x23c05e836080db 0xc9c11e4073827a 0xc60188046811f 0x2eaa008c0110479) (w 0x1b644a8875d19a2 0x28e0e1822d0dae 0xb405181fd01c1 0x70c30e8aa3012a)) (q (w 0x1ca051c05b0b72 0x43433680fb0f82 0x2232039c0d70662 0xc415980730146) (w 0x11c008848500b6 0x46322801d0032 0x6c24280731a4d 0x640088327047a))) (q (q (w 0x223a008c645003a 0x247a00dc91f12c2 0x8f424280318af6 0xca02dc0110216) (w 0x34c04f839f0156 0x223406b83b9021a 0xc8411e825f0036 0x7402d8319064e)) (q (w 0x202008c011077a 0x16942f3401b863a 0x16c587808280b7 0xd4401f84590efa) (w 0xac415c870f0d9e 0x29b44d887050e0e 0x19041d582d51202 0x464001801b114a)))) (q (q (q (w 0x6402580790702 0xbec00e8011008e 0xf9c14b80ae8037 0x2cdc13b8b9909c6) (w 0x1ba43ae80910e32 0x29436c86db07e2 0x15b401280451aaa 0xe041c386310046)) (q (w 0x2a8c0bf8079007a 0x16e430e82b30386 0x18640a48baa8047 0x25443ae8a6d0602) (w 0xf9c07587150e2e 0x2a8c011802d1202 0x6c0e182b30b72 0x12c0bf83810c3a))) (q (q (w 0x6400e8011008e 0x15c04e80328037 0x504063809b013e 0x46400189c7012a) (w 0x12aa011c011003a 0x111413a803d87b2 0x30c0244057870a 0xfac18b80f7043e)) (q (w 0x156446c81fd070a 0x1262ed89010112 0x11425f8b690521 0x1b60f8806c80b7) (w 0x1b8402d88d9019a 0x25c024876f0d32 0x12c0bf80c70bc6 0xba02dc0031202)))))))) (q (q (q (q (q (q (q (w 0x27c04d803307da 0x23641c281bc805f 0x178c04b80930112 0xf9c38a8767005e) (w 0x12c0bf805b0752 0x31a019c0031202 0x3a4211402f805e 0x12fc206813f020a)) (q (w 0x1b40de405b808a 0x1b4c02d406d870a 0xae43b7876d0d32 0x236401980890562) (w 0x178c04b806d0ae2 0x24040118531005e 0x11c08c8003111a 0x44025817f00f2))) (q (q (w 0x5a2011c019003a 0xbe41c281410042 0x229407d81130026 0x191404a813d022a) (w 0x22341c080230096 0x46400d80011202 0x4e00c801d0022 0xea406385e30091)) (q (w 0x1d943b3871b07ce 0x15c42988cfd0eb6 0xacc000888d0026 0x12c0bf801b0046) (w 0x741c080470022 0xc6401b40138032 0x4e00e80110026 0xc04082ff123d)))) (q (q (q (w 0x223426282148037 0x6c00082b3123e 0x6408c80130252 0x247a00cc01d0022) (w 0xc200dc0030586 0x4c08c8019096e 0x460a5801d0022 0xfac002802100c1)) (q (w 0x30c1eb4005870a 0x66029888c8027 0x8e04a82230c09 0x6411e89bd04b5) (w 0x8a402380430012 0x2d400e40198022 0x374045402f8032 0x10cc4f4403181ea))) (q (q (w 0x36c22d840d0176 0x7a019c4bf01d6 0xfc1a88105051e 0x1c14384870f0d7e) (w 0xb5432083ab14da 0x12fc01988a51362 0x3ac00187d30452 0x236200fc17f0702)) (q (w 0x174018801f000a 0xc00d87fb1202 0x74008802f047a 0x1f92002c2fb0032) (w 0x44200dc7fb01ca 0x6c00b823d0006 0x740088229000a 0x19c09b40038032))))) (q (q (q (q (w 0x2dc01d80ca800b 0x1f200fc101020a 0x1b0c3a9812b0a12 0x5ec23c818508b2) (w 0x7e07584bf003e 0x12ac04b81030b59 0x7c46c838500ae 0x93c128825309b2)) (q (w 0x1cb41a88a350c96 0x1c2438787950d7e 0x19041d58a6d0e0a 0x37431188a505aa) (w 0x18743e988c901e2 0xbec02e837f0b72 0x8a400287fb123e 0x11c00c80b5047a))) (q (q (w 0x7e008801d0006 0x25411183bb0249 0x1c541f382ad127e 0x12fc38489510e5a) (w 0x155c09986a8805f 0x192c36782af0272 0x1d0c340810107ce 0x1adc38a87930e8a)) (q (w 0x15bc21984b3001e 0xb640fe8145081a 0xc0430b861905ae 0x16e430e802f14da) (w 0x5fc075862d06fe 0x104226402f897e 0x1a6403581050cfa 0x3c10484b30e92)))) (q (q (q (w 0x14c4206856f0f6e 0x18b401683b3076a 0xbc25f817f01d6 0x23243fd88d90822) (w 0x187417d805d0fa6 0x3e11480051202 0x53c01380350991 0xfac04a80230166)) (q (w 0x860108102805b 0xb415689b11149 0x82011c3eb0046 0x25c13a4021870a) (w 0x34a421780210bfe 0xe142cc83eb0046 0x247c480801f001e 0x8f411480050ff6))) (q (q (w 0xc0238019016a 0x442001c011003a 0x6c00b823d000a 0x4411480190006) (w 0x19e4001c1cb003a 0x72002c069003a 0xdd2007c005009a 0x1334255863107de)) (q (w 0x109437e8947141e 0x3fc32788a50b5e 0x8f402580e301a2 0x74023800f000a) (w 0x297409183e68023 0x1bf449a86930e32 0x25c09e888d0242 0x3f4312864f11da)))))) (q (q (q (q (q (w 0xacc11e80011afa 0x60c04780470386 0x14008837d0006 0x2fc008c01d001e) (w 0x18c0b14019800a 0x9c0bb83d70546 0x223434d80950262 0x35f41c788a512de)) (q (w 0x7e04b80268037 0x7ec010c8ed0832 0x3c4b7801b021a 0xc00c81830022) (w 0x46002804b003a 0x31a00cc2b30161 0x23b401080970136 0x64446800303f6))) (q (q (w 0x46be838f114a 0x5c11e80bf05d6 0x52c0088005003a 0x66056812c8023) (w 0x7ea00dc0011061 0x45a002c00501c6 0x31416080c1006a 0x323425480970c02)) (q (w 0xfbc2a285af0c9e 0x1d4694843508ae 0x2a0c02c84cb0b32 0x6406340218a62) (w 0x16bc32788ed012e 0x251c010802504fa 0x2a0c08880710dfa 0x660e686210452)))) (q (q (q (w 0x2b403180c11415 0x88c04a813106aa 0x2a0c6be80fd0032 0xc023801b047a) (w 0x12c002800f0022 0x41a00cc23d002e 0x193c27a88ed0836 0x23b449d80768043)) (q (w 0x42010c64f0042 0x82011c01904d2 0x90424184170c4a 0x1afc0828ba30016) (w 0xeac1568a6d0e12 0x3ac452895305aa 0x35f4042838f097a 0x12c08880090646))) (q (q (w 0xdf40c182290002 0x4400780050046 0xa002c0190006 0x35400e80050036) (w 0xa002c1470007 0x154c00140098b1a 0x3e2a880028017 0xa008c1e90005)) (q (w 0x1704001401983ae 0x761cc80028037 0xa010c6af0005 0x2ffc0014023932a) (w 0xb60648002804b 0xa017c15f0005 0x3bc0014031811a 0xd60d380028067))))) (q (q (q (q (w 0xa01bc0a10005 0xc34001403b80f6 0x1061fe8002807f 0xa021c1d30005) (w 0x1bc0014047810e 0x13603280028093 0xa029c07f0005 0xa400140578276)) (q (w 0xe01c80028053 0x5e3fd80171175 0x1e00c8011000d 0xcc00180370889) (w 0x36402f811a8007 0x840054011805a 0x94375400b809a 0xce0d6826a8033))) (q (q (w 0x5e00080170479 0x43c004803b0015 0xde00b814b0017 0x7c39484fd0885) (w 0x3c1f780210842 0x103400b804d004a 0x114014800301aa 0x10446c8901006e)) (q (w 0x236200bc04b0002 0x5c48084bf0082 0x22ea00bc04b0002 0x10c01a40298cf2) (w 0x6600c8016806b 0x16b46be827f0045 0x7ec4768625012e 0x4014891f01aa)))) (q (q (q (w 0x3f41aa80c6806f 0x23b404b85ad006e 0x35f40fd86251162 0x4014891f01aa) (w 0xa448f80bf006f 0xa448f40398002 0x267402b40298002 0xee00b803701ae)) (q (w 0x1a6c452838f0009 0x60c01d8019111a 0xe401482eb1176 0xc000803701ae) (w 0x2401f4005802e 0x141de80108013 0x1c0044011802e 0x41a28010800f))) (q (q (w 0xe7c2fd84088013 0xef40298047036e 0x4600b801b000a 0xf64646809701bd) (w 0x1c02080d50012 0x14000804d0092 0x111424e80108013 0x44e8801d0062)) (q (w 0x2602680490012 0x7c1cf80c30211 0x6c40108265093a 0xef400089d1001e) (w 0x5c02680d5000a 0x44011802c8023 0x5c0268005077a 0x1114010803c8023))))))) (q (q (q (q (w 0x6e00b8005077a 0x4f42d6804f0065 0x13406a801b012e 0x7f444680110012) (w 0x24159822b054a 0x1034003883b1ace 0x22ec02088d91202 0x247c001823d0002)) (q (w 0xac0cf40098002 0xecc1da855d0ab6 0x24c402a87670d26 0x250c10386f70dfa) (w 0x22ec00680510fa6 0x236406a8901081a 0x3600180010082 0x400480351a21))) (q (q (w 0x2494006401b802e 0x2ec11e8d391176 0x240038d671076 0xc000804111b2) (w 0x111404c8014801b 0x13400881ad0172 0x8ac44681fd093e 0x1c41d8d67001a)) (q (w 0x2364480840d0036 0x22ec06a80050082 0x4688891f047a 0x1e00180170012) (w 0x4a004c0050395 0x894063802704ca 0xbc01080970172 0xef40128023001e)))) (q (w 0x13406a800b0032 0x2400380d70002 0xb8003000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h60 h64 h73 h96 h105 h107 h109 h120
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2472573 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u106 Z1753 106),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u7 Z304 7),Z4039,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1109,Z2029,Z3322⟩,⟨⟨Z569,(R (R Z4144 u60 60) u107 107),Z569,Z569⟩,Z1362,Z2388,Z3570⟩,⟨Z771,Z1516,(R u120 Z2680 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,Z1842,(R u57 Z2955 57)⟩,⟨⟨(R u7 Z343 7),Z4059,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R u106 (R u105 Z2152 105) 106),Z3372⟩,⟨⟨Z599,(R Z4166 u60 60),Z599,Z599⟩,Z1399,Z2468,Z3633⟩,⟨(R Z810 u96 96),(R Z1548 u96 96),(R u37 Z2703 37),Z3895⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,Z1013,(R u101 Z1892 101),(R u57 Z3112 57)⟩,⟨⟨Z446,Z4082,Z446,Z446⟩,(R u120 Z1215 120),Z2241,Z3439⟩,⟨Z678,Z1440,Z2564,Z3716⟩,⟨Z876,Z1566,(R u120 Z2780 120),Z3918⟩⟩,⟨⟨⟨Z191,(R Z4019 u96 96),Z191,Z191⟩,Z1056,(R u101 Z1938 101),(R u64 Z3221 64)⟩,⟨⟨Z493,(R Z4117 u107 107),Z493,Z493⟩,Z1309,Z2333,Z3515⟩,⟨(R u7 Z722 7),(R (R Z1499 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3780⟩,⟨Z902,(R u64 Z1615 64),Z2804,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3964,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z932,(R Z1761 u97 97),(R u57 Z2914 57)⟩,⟨⟨(R u71 Z320 71),Z4044,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1126,(R u120 Z2051 120),Z3327⟩,⟨⟨Z576,Z4148,Z576,Z576⟩,Z1366,Z2406,Z3578⟩,⟨Z777,Z1520,(R u120 Z2684 120),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3984 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,Z1856,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z366 71),Z4064,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R u106 Z2161 106),Z3385⟩,⟨Z611,Z1406,(R Z2484 u128 128),Z3652⟩,⟨Z833,Z1553,(R u101 Z2736 101),Z3900⟩⟩,⟨⟨⟨Z164,Z4003,Z164,Z164⟩,Z1020,(R u37 Z1906 37),(R u64 Z3172 64)⟩,⟨⟨Z457,(R Z4097 u60 60),Z457,Z457⟩,(R u120 Z1227 120),(R u106 Z2263 106),Z3456⟩,⟨Z686,(R Z1445 u96 96),Z2579,Z3724⟩,⟨Z880,Z1590,Z2786,Z3925⟩⟩,⟨⟨⟨Z264,Z4024,Z264,Z264⟩,Z1067,Z1957,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z500,Z4121,Z500,Z500⟩,Z1313,(R u106 Z2366 106),Z3528⟩,⟨(R u71 Z739 71),Z1503,(R Z2645 u123 123),Z3786⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),(R u120 Z2833 120),(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,(R (R Z1813 u97 97) u107 107),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z328 71),Z4049,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R u120 Z2056 120),Z3334⟩,⟨⟨Z589,Z4153,Z589,Z589⟩,(R (R Z1389 u89 89) u123 123),Z2435,Z3593⟩,⟨Z791,Z1534,Z2688,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3989,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z995,Z1866,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z370 71),(R Z4069 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,(R Z2193 u41 41),Z3417⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1423,(R u57 Z2490 57),Z3660⟩,⟨(R (R Z859 u89 89) u113 113),Z1557,Z2758,Z3905⟩⟩,⟨⟨⟨Z182,Z4010,Z182,Z182⟩,Z1025,(R u37 Z1912 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u106 Z479 106),(R Z4106 u107 107),(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1244 57),Z2267,Z3469⟩,⟨Z700,Z1469,(R (R Z2592 u113 113) u122 122),Z3756⟩,⟨Z884,Z1595,(R u120 Z2792 120),Z3930⟩⟩,⟨⟨⟨Z284,Z4029,Z284,Z284⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z515,(R Z4127 u60 60),Z515,Z515⟩,Z1328,Z2370,Z3545⟩,⟨(R u71 Z746 71),Z1507,Z2651,Z3816⟩,⟨Z910,Z1724,(R u120 Z2839 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3975,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,Z1822,(R u57 Z2927 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R u106 (R u105 Z2145 105) 106),Z3339⟩,⟨⟨Z595,(R Z4159 u60 60),Z595,Z595⟩,Z1394,Z2457,Z3616⟩,⟨Z802,Z1544,(R u120 Z2692 120),Z3876⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,Z1001,Z1870,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4074 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,Z2223,Z3433⟩,⟨Z659,Z1430,Z2541,Z3668⟩,⟨Z869,Z1562,Z2771,(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z187,Z4015,Z187,Z187⟩,Z1050,(R u101 Z1933 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z483,(R Z4111 u60 60),Z483,Z483⟩,(R u57 Z1251 57),(R u37 Z2285 37),Z3509⟩,⟨Z704,(R (R Z1495 u89 89) u125 125),Z2616,Z3764⟩,⟨Z895,(R Z1603 u96 96),Z2796,Z3937⟩⟩,⟨⟨⟨Z289,Z4034,Z289,Z289⟩,Z1101,(R u101 (R u71 Z1999 71) 101),(R u64 Z3280 64)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4131,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R (R Z1339 u89 89) u122 122),(R u106 Z2374 106),Z3564⟩,⟨Z758,Z1512,Z2675,Z3823⟩,⟨Z915,(R Z1737 u42 42),(R u120 Z2886 120),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u106 Z1755 106),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u7 Z305 7),Z4040,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1119,(R Z2035 u56 56),Z3323⟩,⟨⟨Z570,(R Z4145 u107 107),Z570,Z570⟩,Z1363,Z2389,Z3572⟩,⟨Z774,Z1517,Z2681,Z3835⟩⟩,⟨⟨⟨Z87,Z3981,Z87,Z87⟩,Z966,Z1843,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z362 71),Z4060,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),(R u106 Z2154 106),Z3373⟩,⟨⟨Z602,Z4167,Z602,Z602⟩,Z1400,Z2474,Z3635⟩,⟨Z811,(R Z1549 u96 96),(R u37 Z2712 37),Z3896⟩⟩,⟨⟨⟨Z160,Z4000,Z160,Z160⟩,Z1017,(R u101 Z1896 101),(R u57 Z3118 57)⟩,⟨⟨Z451,(R Z4087 u107 107),Z451,Z451⟩,Z1220,(R u106 Z2260 106),Z3443⟩,⟨Z681,(R Z1441 u96 96),Z2565,Z3719⟩,⟨Z877,Z1571,(R u120 Z2781 120),Z3920⟩⟩,⟨⟨⟨Z192,Z4020,Z192,Z192⟩,Z1058,(R u101 Z1939 101),Z3231⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,Z1310,Z2339,Z3519⟩,⟨Z728,Z1500,(R (R Z2642 u113 113) u123 123),Z3782⟩,⟨Z903,(R u64 Z1616 64),Z2806,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3965 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z935,Z1765,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z321 71),Z4045,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1128,(R u120 Z2053 120),Z3328⟩,⟨⟨Z578,(R Z4150 u60 60),Z578,Z578⟩,Z1372,Z2418,Z3579⟩,⟨Z780,Z1531,(R u120 Z2685 120),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z977,Z1861,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z367 71),(R Z4065 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),(R (R u106 Z2169 106) u122 122),Z3386⟩,⟨(R Z621 u5 5),Z1408,(R Z2485 u128 128),Z3653⟩,⟨(R u65 Z840 65),Z1554,(R u101 Z2742 101),Z3902⟩⟩,⟨⟨⟨Z178,Z4005,Z178,Z178⟩,Z1021,(R u37 Z1908 37),Z3183⟩,⟨⟨(R Z465 u42 42),Z4101,(R Z465 u42 42),(R Z465 u42 42)⟩,(R Z1229 u96 96),(R u106 Z2264 106),Z3463⟩,⟨Z690,(R Z1446 u96 96),(R (R Z2588 u113 113) u122 122),Z3746⟩,⟨Z881,Z1591,Z2788,Z3926⟩⟩,⟨⟨⟨Z267,(R Z4026 u107 107),Z267,Z267⟩,(R Z1070 u69 69),Z1958,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,Z1314,(R u106 Z2367 106),Z3530⟩,⟨(R u71 Z740 71),Z1504,(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z907,(R u37 (R u1 Z1672 1) 37),(R u120 Z2834 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3972 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z948,(R Z1814 u97 97),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z330 71),(R Z4050 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),(R u120 Z2057 120),Z3335⟩,⟨⟨Z591,(R Z4155 u60 60),Z591,Z591⟩,(R (R Z1390 u89 89) u123 123),(R u64 Z2438 64),Z3610⟩,⟨Z795,Z1535,Z2689,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3991 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z996,Z1867,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z386,(R (R Z4071 u96 96) u107 107),Z386,Z386⟩,Z1193,(R Z2194 u41 41),Z3422⟩,⟨Z652,Z1424,(R u57 Z2493 57),Z3663⟩,⟨Z864,Z1558,Z2760,Z3906⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,Z1028,(R u37 Z1914 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z480,Z4107,Z480,Z480⟩,(R u57 Z1245 57),Z2268,Z3486⟩,⟨Z701,Z1470,(R Z2593 u122 122),Z3757⟩,⟨Z891,Z1597,(R u120 Z2793 120),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z285,(R Z4031 u60 60),Z285,Z285⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R u64 Z3267 64)⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,(R (R Z1336 u89 89) u122 122),Z2371,Z3546⟩,⟨(R u71 Z748 71),Z1509,Z2657,Z3818⟩,⟨Z911,Z1725,(R u120 Z2841 120),(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z3977 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,Z1828,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,(R u7 Z1148 7),(R u106 (R u105 Z2147 105) 106),Z3341⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,Z1395,Z2462,Z3619⟩,⟨(R Z805 u96 96),Z1545,Z2693,Z3877⟩⟩,⟨⟨⟨Z156,(R Z3996 u60 60),Z156,Z156⟩,Z1004,(R u37 Z1885 37),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z440,(R (R Z4076 u60 60) u96 96),Z440,Z440⟩,(R Z1205 u56 56),Z2228,Z3434⟩,⟨Z663,Z1434,Z2547,Z3670⟩,⟨Z871,Z1563,Z2772,(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z188,Z4016,Z188,Z188⟩,Z1051,(R u101 Z1934 101),Z3211⟩,⟨⟨(R u106 Z484 106),Z4112,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u57 Z1253 57),(R u37 Z2291 37),Z3510⟩,⟨Z705,(R (R Z1496 u89 89) u125 125),Z2618,Z3775⟩,⟨Z897,(R Z1604 u96 96),Z2797,Z3938⟩⟩,⟨⟨⟨Z290,(R Z4035 u96 96),Z290,Z290⟩,Z1102,(R u101 (R u71 Z2000 71) 101),Z3317⟩,⟨⟨Z546,(R Z4140 u107 107),Z546,Z546⟩,Z1341,Z2375,Z3566⟩,⟨Z764,Z1513,Z2676,Z3824⟩,⟨Z916,(R u106 Z1749 106),(R u120 Z2891 120),(R Z3957 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R u106 Z1756 106),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4042 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1121,Z2048,Z3324⟩,⟨⟨Z571,(R Z4146 u107 107),Z571,Z571⟩,Z1364,Z2394,Z3574⟩,⟨Z775,Z1518,Z2682,Z3837⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z968,Z1845,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z364 71),(R Z4062 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1171 71),(R u106 Z2156 106),Z3382⟩,⟨Z606,Z1402,Z2476,Z3642⟩,⟨(R u1 Z814 1),(R Z1550 u96 96),(R u37 Z2716 37),Z3898⟩⟩,⟨⟨⟨Z161,Z4001,Z161,Z161⟩,Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3158⟩,⟨⟨Z452,Z4089,Z452,Z452⟩,(R u120 Z1221 120),(R u106 Z2261 106),Z3445⟩,⟨Z682,(R Z1442 u96 96),Z2566,Z3721⟩,⟨Z878,Z1572,(R u120 Z2783 120),(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z258,Z4022,Z258,Z258⟩,Z1062,(R u101 Z1940 101),Z3257⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,Z1311,Z2343,Z3521⟩,⟨(R u71 Z733 71),Z1501,(R Z2643 u113 113),Z3783⟩,⟨Z904,(R u64 Z1626 64),Z2819,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3968,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,Z1773,(R u57 Z2918 57)⟩,⟨⟨(R u71 Z322 71),(R Z4047 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1129,(R u120 Z2054 120),Z3331⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,Z1373,(R (R Z2430 u107 107) u109 109),Z3589⟩,⟨Z785,Z1532,(R u120 Z2686 120),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,Z1864,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z368 71),(R Z4067 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,Z2180,Z3388⟩,⟨Z628,Z1411,(R Z2486 u128 128),Z3656⟩,⟨(R u65 Z843 65),Z1555,(R (R Z2748 u113 113) u125 125),Z3903⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,Z1022,(R u37 Z1910 37),Z3204⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,(R u57 Z1239 57),(R u106 Z2265 106),Z3465⟩,⟨Z696,Z1447,(R (R Z2589 u113 113) u122 122),Z3753⟩,⟨Z882,Z1592,(R u120 Z2790 120),Z3928⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4027,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z509,Z4123,Z509,Z509⟩,Z1325,(R u106 Z2368 106),Z3531⟩,⟨(R u71 Z742 71),Z1505,Z2647,Z3791⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R u120 Z2836 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3973,(R u65 Z65 65),(R u65 Z65 65)⟩,Z950,(R (R Z1817 u97 97) u107 107),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z331 71),Z4051,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),Z2059,Z3337⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,(R (R Z1391 u89 89) u123 123),(R u64 Z2443 64),Z3614⟩,⟨Z797,Z1536,(R u120 Z2690 120),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z997,Z1868,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4072 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1194,Z2195,Z3427⟩,⟨Z654,Z1428,(R u57 Z2497 57),Z3665⟩,⟨Z866,Z1559,Z2762,Z3907⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,Z1032,(R u37 Z1915 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u106 Z481 106),Z4108,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1248 57),Z2269,Z3501⟩,⟨Z702,Z1475,Z2594,Z3758⟩,⟨Z892,Z1598,(R u120 Z2794 120),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z287,Z4032,Z287,Z287⟩,Z1077,(R u101 (R u71 Z1988 71) 101),(R u64 Z3268 64)⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,(R (R Z1337 u89 89) u122 122),(R u106 Z2372 106),Z3547⟩,⟨(R u71 Z749 71),Z1510,Z2663,Z3820⟩,⟨Z912,Z1728,Z2843,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3978,(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,Z1833,(R u57 Z2951 57)⟩,⟨⟨(R u7 Z338 7),(R Z4057 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1161 71),(R u106 (R u105 Z2148 105) 106),Z3351⟩,⟨⟨Z597,Z4161,Z597,Z597⟩,Z1396,Z2463,Z3620⟩,⟨(R Z807 u96 96),Z1546,Z2697,Z3879⟩⟩,⟨⟨⟨Z157,Z3997,Z157,Z157⟩,Z1005,(R u37 (R Z1888 u5 5) 37),(R u57 Z3110 57)⟩,⟨⟨Z441,(R Z4077 u96 96),Z441,Z441⟩,Z1209,Z2230,Z3436⟩,⟨Z667,Z1435,Z2562,Z3689⟩,⟨Z873,Z1564,Z2773,Z3915⟩⟩,⟨⟨⟨Z189,Z4017,Z189,Z189⟩,Z1053,(R u101 Z1936 101),(R u64 Z3218 64)⟩,⟨⟨(R u106 Z485 106),Z4113,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u57 Z1254 57),Z2329,Z3512⟩,⟨(R u7 Z707 7),(R Z1497 u125 125),Z2619,Z3776⟩,⟨Z899,Z1608,Z2798,Z3939⟩⟩,⟨⟨⟨Z293,Z4036,Z293,Z293⟩,Z1103,Z2011,Z3319⟩,⟨⟨Z547,(R Z4141 u107 107),Z547,Z547⟩,Z1352,Z2382,Z3568⟩,⟨Z765,Z1514,(R u120 Z2678 120),Z3825⟩,⟨Z917,Z1750,(R u120 Z2897 120),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3963,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R u106 Z1758 106),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z319 71),Z4043,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1125,(R u120 Z2049 120),Z3325⟩,⟨⟨Z572,Z4147,Z572,Z572⟩,Z1365,Z2395,Z3577⟩,⟨Z776,Z1519,Z2683,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,Z1847,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z365 71),Z4063,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),(R u106 Z2158 106),Z3384⟩,⟨Z609,Z1405,(R Z2482 u128 128),Z3651⟩,⟨(R u1 Z817 1),(R Z1552 u96 96),(R u101 Z2729 101),Z3899⟩⟩,⟨⟨⟨Z163,(R Z4002 u96 96),Z163,Z163⟩,Z1019,Z1905,Z3166⟩,⟨⟨Z454,Z4093,Z454,Z454⟩,(R u120 Z1224 120),(R u106 Z2262 106),Z3452⟩,⟨Z685,(R Z1443 u96 96),Z2567,Z3722⟩,⟨Z879,Z1577,Z2784,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z261,Z4023,Z261,Z261⟩,Z1064,(R u101 Z1941 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z499,Z4120,Z499,Z499⟩,Z1312,(R Z2351 u42 42),Z3527⟩,⟨(R u71 Z736 71),Z1502,(R (R Z2644 u113 113) u123 123),Z3784⟩,⟨Z905,Z1627,(R Z2830 u56 56),Z3944⟩⟩⟩,⟨⟨⟨⟨Z61,Z3969,Z61,Z61⟩,Z945,Z1787,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z327 71),Z4048,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1132 7),Z2055,Z3333⟩,⟨⟨Z583,Z4152,Z583,Z583⟩,Z1384,(R (R Z2434 u107 107) u109 109),Z3591⟩,⟨Z788,Z1533,Z2687,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z994,Z1865,Z3098⟩,⟨⟨(R u71 Z369 71),(R Z4068 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1184,(R Z2191 u41 41),Z3390⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1422,(R Z2487 u128 128),Z3658⟩,⟨(R u65 Z849 65),Z1556,Z2753,Z3904⟩⟩,⟨⟨⟨Z181,(R Z4009 u107 107),Z181,Z181⟩,Z1023,(R u37 Z1911 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,(R u57 Z1242 57),Z2266,Z3467⟩,⟨Z699,Z1459,(R (R Z2591 u113 113) u122 122),Z3754⟩,⟨Z883,Z1594,(R u120 Z2791 120),Z3929⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4028,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1971 7) 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z512,(R Z4126 u60 60),Z512,Z512⟩,Z1326,Z2369,Z3534⟩,⟨(R u71 Z745 71),Z1506,Z2650,Z3792⟩,⟨Z909,Z1712,(R u120 Z2837 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3974,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,Z1818,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z332 71),Z4053,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1143 7),(R u106 (R u105 Z2144 105) 106),Z3338⟩,⟨⟨Z594,Z4157,Z594,Z594⟩,(R (R Z1393 u89 89) u123 123),(R u64 Z2449 64),Z3615⟩,⟨Z799,Z1543,(R u120 Z2691 120),Z3875⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,Z999,Z1869,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z392 1),(R Z4073 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,(R Z2196 u41 41),Z3432⟩,⟨Z657,Z1429,(R u57 Z2499 57),Z3666⟩,⟨Z868,Z1560,Z2770,Z3908⟩⟩,⟨⟨⟨Z186,(R Z4014 u60 60),Z186,Z186⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 Z482 106),Z4109,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u57 Z1250 57),(R Z2274 u107 107),Z3508⟩,⟨Z703,Z1487,Z2615,Z3763⟩,⟨Z894,(R Z1600 u96 96),(R u120 Z2795 120),Z3936⟩⟩,⟨⟨⟨Z288,Z4033,Z288,Z288⟩,Z1098,(R u101 (R u71 Z1997 71) 101),(R u64 Z3274 64)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4130,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R Z1338 u89 89) u122 122),(R u106 Z2373 106),Z3563⟩,⟨(R u71 Z751 71),Z1511,(R u120 Z2674 120),Z3821⟩,⟨Z913,(R Z1734 u42 42),Z2850,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3979,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,Z1839,(R u57 Z2953 57)⟩,⟨⟨(R u7 Z340 7),Z4058,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),(R u106 (R u105 Z2150 105) 106),Z3353⟩,⟨⟨Z598,(R Z4165 u60 60),Z598,Z598⟩,Z1397,Z2466,Z3632⟩,⟨(R Z809 u96 96),(R Z1547 u96 96),Z2700,Z3881⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,Z1008,(R u101 Z1889 101),(R u57 Z3111 57)⟩,⟨⟨Z443,(R Z4078 u96 96),Z443,Z443⟩,(R u120 Z1212 120),Z2232,Z3437⟩,⟨Z675,Z1436,Z2563,Z3691⟩,⟨Z875,Z1565,(R Z2776 u56 56),Z3916⟩⟩,⟨⟨⟨Z190,Z4018,Z190,Z190⟩,Z1054,(R u101 Z1937 101),(R u64 Z3219 64)⟩,⟨⟨(R u106 Z486 106),(R Z4116 u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,Z1288,Z2332,Z3514⟩,⟨(R u7 Z716 7),(R (R Z1498 u89 89) u125 125),Z2620,Z3778⟩,⟨Z901,(R u64 Z1610 64),Z2799,Z3940⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1107,Z2022,Z3321⟩,⟨⟨Z567,(R Z4142 u107 107),Z567,Z567⟩,Z1358,Z2383,Z3569⟩,⟨Z770,Z1515,(R u120 Z2679 120),Z3830⟩,⟨Z919,(R u106 Z1752 106),(R (R u120 Z2906 120) u128 128),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
