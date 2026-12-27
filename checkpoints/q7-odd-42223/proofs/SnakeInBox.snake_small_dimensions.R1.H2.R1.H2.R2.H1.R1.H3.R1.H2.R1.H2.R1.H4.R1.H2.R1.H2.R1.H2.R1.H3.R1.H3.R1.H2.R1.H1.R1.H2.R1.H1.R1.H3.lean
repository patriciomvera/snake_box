import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (lf 56628003282983) (lf 14564335753) (lf 9372026984762366017742)) (node (node (lf 1187975) (lf 10201366552) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 46734814781461) (lf 69826975096895)) (node (node (lf 118208171548823) (lf 15435874356) (lf 118208171548823) (lf 118208171548823)) (lf 93694038668630720082395158) (lf 53332690034775) (lf 3522841)) (node (node (lf 12819095703) (lf 15034081376) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 128108608413863) (lf 3260753))) (node (node (node (lf 2483200005) (lf 10469212167) (lf 2483200005) (lf 2483200005)) (lf 8486322024707362447494) (lf 1794243) (lf 13577312605488510795824)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (lf 62126769446959) (lf 119311441649815) (lf 140203706269886)) (node (node (lf 48930482233353) (lf 139650191573046) (lf 48930482233353) (lf 48930482233353)) (lf 35737953558569) (lf 8265145767599913156766) (lf 3309867)) (node (node (lf 87045020344130017658339344) (lf 1015892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 1908967) (lf 3490139))) (node (node (node (lf 319495) (lf 1695751) (lf 319495) (lf 319495)) (lf 97318121824393) (lf 15906611405) (lf 974931)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 14564384921) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 12885549120) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550750362) (lf 141302345474265) (lf 3506487)) (node (node (lf 123705863905425) (lf 17046683748) (lf 123705863905425) (lf 123705863905425)) (lf 106115691323553) (lf 68727060930667) (lf 3506533))) (node (node (node (lf 11342520453) (lf 17046683655) (lf 11342520453) (lf 11342520453)) (lf 97318390292621) (lf 12396716465226540220432) (lf 2105561)) (node (node (lf 85771907383428) (lf 11543543852) (lf 85771907383428) (lf 85771907383428)) (lf 3557187619) (lf 68725718605909) (lf 3211535)) (node (node (lf 990878240020267148) (lf 15033983072) (lf 990878240020267148) (lf 990878240020267148)) (lf 3557138461) (lf 57731139018789) (lf 3195205)) (node (lf 29140078370853) (lf 1613893) (lf 69826572574827) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 1044949476048404616) (lf 9372022478413690945710)) (node (node (lf 1302663) (lf 139648178307096) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 12544200349672429731908) (lf 14093884496544902398014)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730989123407757334) (lf 69825498701855) (lf 3359011)) (node (node (lf 1318945) (lf 15436734566) (lf 1318945) (lf 1318945)) (lf 96114251527134608856825886) (lf 127558852591782) (lf 3424597))) (node (node (node (lf 10000343173) (lf 11543085063) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 5436448837) (lf 141303419363565)) (node (node (lf 14026940553) (lf 10469998620) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 118761685827734) (lf 141304358904033)) (node (node (lf 84628054252196339615170568) (lf 12482895930) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953542169) (lf 53332690051153) (lf 3309873)) (node (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833759) (lf 16175145129) (lf 3342687))) (node (node (node (lf 1368199) (lf 1106004) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 663631) (lf 1007667)) (node (node (lf 46731190542357) (lf 131952670539816) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 15101272217) (lf 3350935)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 4362559517) (lf 9445746397716005191840) (lf 3195197)) (node (node (lf 8265006124671624773776) (lf 16107143280) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115624206496) (lf 62129722662957) (lf 3424615))) (node (node (node (lf 11342651529) (lf 94568200896536) (lf 11342651529) (lf 11342651529)) (lf 130303739076749) (lf 123709085556881) (lf 8523849851)) (node (node (lf 47830433718291) (lf 139649520484396) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 53332555767837) (lf 3326223)) (node (node (lf 4228128799) (lf 15436636262) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 13134550210374361710628) (lf 3227975)) (node (lf 55528088969221) (lf 11953940561512599404548) (lf 69826438324327) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 876635) (lf 62129856913489)) (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 12544200349672429617172) (lf 141304358887647)) (node (node (lf 7896026205551422750854) (lf 13893025846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12752183462) (lf 123710025195735) (lf 3309863)) (node (node (lf 53330676293663) (lf 1695868) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 62129454243941) (lf 3359063))) (node (node (node (lf 11074117765) (lf 12214255623) (lf 11074117765) (lf 11074117765)) (lf 57727649128457) (lf 7315497029) (lf 9445818464107210014928)) (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91880723694654925561987088) (lf 53332287348821) (lf 17248952513)) (node (node (lf 119307280507029) (lf 123157785346106) (lf 119307280507029) (lf 119307280507029)) (lf 11511056563710617518104) (lf 53332555800657) (lf 3424565)) (node (node (lf 123708011454623) (lf 15033204832) (lf 123708011454623) (lf 123708011454623)) (lf 1581121) (lf 7449976939) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 819207) (lf 22541666230281) (lf 22541666230281)) (lf 10994520702001000833058) (lf 1712335) (lf 13651140118577370775602)) (node (node (lf 46731190509573) (lf 100067101294636) (lf 46731190509573) (lf 46731190509573)) (lf 132503030833297) (lf 104576584825608357357961242) (lf 3522821)) (node (node (lf 88521223397525) (lf 12885917760) (lf 88521223397525) (lf 88521223397525)) (lf 8389091381) (lf 6913040483) (lf 3375425)) (node (lf 87650737709102135901454371) (lf 1153027620231053472) (lf 68726792429613) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 105563317338136) (lf 95118293082253) (lf 95118293082253)) (lf 1062944631225090188) (lf 16174948497) (lf 8523833451)) (node (node (lf 47832446984211) (lf 548916) (lf 47832446984211) (lf 47832446984211)) (lf 3825639445) (lf 68725718556701) (lf 3227927)) (node (node (lf 6375858207) (lf 1597564) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 61029942616103) (lf 3195211)) (node (lf 95119098552483) (lf 12027664488512300269574) (lf 110620845065368920025317422) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 1794253) (lf 62129454063665)) (node (node (lf 3288473609) (lf 10469629980) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 103367511405016791359471638) (lf 140754603065566)) (node (node (lf 31337759301653) (lf 12214632502) (lf 31337759301653) (lf 31337759301653)) (lf 104465886920854) (lf 123710025162911) (lf 3424553)) (node (node (lf 35736342700049) (lf 15033172052) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117039) (lf 1621357445551800420) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 12885426183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347826474012186542088) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645356941328) (lf 15101272279) (lf 3162371)) (node (node (lf 972861642219094152) (lf 12483264570) (lf 972861642219094152) (lf 972861642219094152)) (lf 104466155389082) (lf 12986944728738600517664) (lf 3359031)) (node (node (lf 106113677893777) (lf 139653010145376) (lf 106113677893777) (lf 106113677893777)) (lf 35738356228145) (lf 16040943787) (lf 3375461))) (node (node (node (lf 92918464454789) (lf 16107044871) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 1712209) (lf 7986798679)) (node (node (lf 86321931657363) (lf 11543371820) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 122060556427418) (lf 3227913)) (node (node (lf 121506572230805) (lf 688195) (lf 121506572230805) (lf 121506572230805)) (lf 4362510365) (lf 6913024035) (lf 3506497)) (node (lf 1351717) (lf 680003) (lf 131957302051020) (lf 3162479))) (node (node (node (lf 253969) (lf 13892780056) (lf 253969) (lf 253969)) (lf 4228259887) (lf 5704933395) (lf 1711436586065690716)) (node (node (lf 87421443301523) (lf 688180) (lf 87421443301523) (lf 87421443301523)) (lf 34638441930791) (lf 123709890863261) (lf 3408153)) (node (node (lf 14966595743) (lf 1695828) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 108203214755541699262988326) (lf 3342667)) (node (lf 1368103) (lf 15638077639) (lf 132507192058031) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 15638077577) (lf 8855513644349823500462)) (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 51133264076869) (lf 69826438225983)) (node (node (lf 118209782161559) (lf 16107044916) (lf 118209782161559) (lf 118209782161559)) (lf 93696104730989123407855654) (lf 69825498701915) (lf 3195163)) (node (node (lf 14966579351) (lf 819279) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 1925339) (lf 13577312605488242360368)) (node (node (lf 82209907429036952849055752) (lf 10469802012) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 122609976533143) (lf 17249067249)) (node (node (lf 84626873552489231146975240) (lf 105565599039546) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953558553) (lf 9371954918371161129118) (lf 3178801)) (node (node (lf 87046200935750735069642768) (lf 17046683732) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 15638257833) (lf 3178845))) (node (node (node (lf 581639) (lf 1105999) (lf 581639) (lf 581639)) (lf 128104984289447) (lf 14832738445) (lf 974899)) (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 14564384921) (lf 3260675)) (node (node (lf 10404368998033204142098) (lf 13893107776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466155389082) (lf 141302345375905) (lf 3522871)) (node (node (lf 123708011454617) (lf 131956831289446) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744817) (lf 68726792478821) (lf 3539301))) (node (node (node (lf 92919001391241) (lf 17046757502) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577771) (lf 15101206733) (lf 1908953)) (node (node (lf 85772108734596) (lf 126455380754476) (lf 85772108734596) (lf 85772108734596)) (lf 3557187603) (lf 51133398294557) (lf 3244303)) (node (node (lf 990879889489035404) (lf 819267) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389042221) (lf 59930162274341) (lf 3227973)) (node (lf 55528357437477) (lf 55531042086981) (lf 69826572574823) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 1044953874094915720) (lf 1974385)) (node (node (lf 1433735) (lf 92369446043676) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 12544200349672429731860) (lf 14093884496544365527102)) (node (node (lf 118209782210711) (lf 105565330604086) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730988573316399126) (lf 69825364451415) (lf 3178789)) (node (node (lf 18144022470681) (lf 16107044943) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405495) (lf 1071984270166769830) (lf 3473749))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 11074084997) (lf 11074084997)) (lf 31339370061863) (lf 6241787981) (lf 132507192074417)) (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 62126769446953) (lf 999917878962077846) (lf 141304358904001)) (node (node (lf 84628054252200188107210760) (lf 13893058618) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339638497305) (lf 53332690051105) (lf 3326257)) (node (node (lf 123705863954589) (lf 131955757547606) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751483038) (lf 16175145129) (lf 3375457))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (lf 1044928033423917192) (lf 647239) (lf 811091)) (node (node (lf 29138736029701) (lf 11275305000) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 1777817) (lf 3449251)) (node (node (lf 120409073885339) (lf 12885721152) (lf 120409073885339) (lf 120409073885339)) (lf 8389140539) (lf 9445746397716005126304) (lf 3162431)) (node (node (lf 1335331) (lf 139654083887216) (lf 1335331) (lf 1335331)) (lf 140750441922736) (lf 68727060930637) (lf 3457383))) (node (node (node (lf 6198790635083801870468) (lf 10200973336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 792728653582860428) (lf 132505178579089) (lf 8389615723)) (node (node (lf 30238650343447) (lf 12214255668) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 68725987057741) (lf 3522833)) (node (node (lf 6375612447) (lf 16107044931) (lf 6375612447) (lf 6375612447)) (lf 35738356244535) (lf 13134568224772871192612) (lf 3260743)) (node (lf 55528894341157) (lf 13758931077) (lf 61030076833839) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 12175328519692063703106) (lf 62129856913457)) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 1761367) (lf 141304358887615)) (node (node (lf 1253401) (lf 12214501430) (lf 1253401) (lf 1253401)) (lf 12752183446) (lf 140202833862875) (lf 3326247)) (node (node (lf 18143888220177) (lf 17046683727) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372719) (lf 57731273498665) (lf 3408215))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (lf 89462576903014139050622984) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 91882494649641645491191848) (lf 48934106603545) (lf 17248821441)) (node (node (lf 720660063086346376) (lf 12483067962) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 53332555735073) (lf 3473717)) (node (node (lf 88521223381137) (lf 126458870415456) (lf 88521223381137) (lf 88521223381137)) (lf 4362592313) (lf 7449960547) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 1106020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736874783114616866) (lf 1695943) (lf 8523800679)) (node (node (lf 46732801187861) (lf 102266124582956) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 14967087323) (lf 3547567)) (node (node (lf 88521223397517) (lf 139650862661696) (lf 88521223397517) (lf 88521223397517)) (lf 8389091373) (lf 7181475939) (lf 3408193)) (node (lf 11208532131) (lf 140750441808032) (lf 110016382146554406048989228) (lf 3228009))) (node (node (node (lf 112711552868493) (lf 10201096216) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693858444) (lf 8855446076609906966672) (lf 8523833435)) (node (node (lf 47832447049751) (lf 1597492) (lf 47832447049751) (lf 47832447049751)) (lf 3557072917) (lf 105181121531399715726917660) (lf 3277079)) (node (node (lf 10805829787) (lf 17046683715) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 61029808365639) (lf 3244363)) (node (lf 95119098552453) (lf 12027736546106338197510) (lf 110621361574202983892762670) (lf 3391859)))) (node (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 1925325) (lf 13577312605488510992464)) (node (node (lf 5435957257) (lf 13892812828) (lf 5435957257) (lf 5435957257)) (lf 62125695688749) (lf 103367511432038939215052822) (lf 140754603065534)) (node (node (lf 31338296188951) (lf 126456051843126) (lf 31338296188951) (lf 31338296188951)) (lf 35737953558581) (lf 140202833862815) (lf 3457321)) (node (node (lf 53328528744465) (lf 819284) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117023) (lf 16175145191) (lf 3539287))) (node (node (node (lf 1105927) (lf 12886007872) (lf 1105927) (lf 1105927)) (lf 89464347826477860678582280) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 10403111059) (lf 11274936360) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 15101272279) (lf 3187075)) (node (node (lf 972865490711134344) (lf 139650460008506) (lf 972865490711134344) (lf 972865490711134344)) (lf 12752216234) (lf 12986944728738332016672) (lf 3408183)) (node (node (lf 123705863938193) (lf 15435874404) (lf 123705863938193) (lf 123705863938193)) (lf 4362543153) (lf 130857723322538) (lf 3391845))) (node (node (node (lf 9731907717) (lf 16107233392) (lf 9731907717) (lf 9731907717)) (lf 129205167038635) (lf 62128917192781) (lf 7986798647)) (node (node (lf 86321931657349) (lf 11543412780) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497287824) (lf 1810525) (lf 3326217)) (node (node (lf 720662262378037388) (lf 1597524) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389140533) (lf 55531981545509) (lf 3522881)) (node (lf 29139809902627) (lf 811075) (lf 130307833036972) (lf 3211631))) (node (node (node (lf 385041) (lf 10201235480) (lf 385041) (lf 385041)) (lf 7449485359) (lf 6107619411) (lf 2089087)) (node (node (lf 100615582834835) (lf 14362001460) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930775) (lf 123160135155916) (lf 3424537)) (node (node (lf 10671579287) (lf 14362001487) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 108203214782563847118569510) (lf 3178833)) (node (lf 30239321546787) (lf 14027382921) (lf 140203907735727) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 1044953874766020804) (lf 9372026984762365821102)) (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 48933972254741) (lf 14093884496544902529118)) (node (node (lf 100615985488019) (lf 1015860) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407855638) (lf 69825498701911) (lf 3277083)) (node (node (lf 14966841503) (lf 1695844) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 130857454854342) (lf 3375445))) (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1053962173398220994) (lf 13577312604388730732592)) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (lf 62126769446957) (lf 122060287959238) (lf 17249067233)) (node (node (lf 84628054144109948558278664) (lf 12482797626) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772715033) (lf 9371950412022486253726) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 123159664394326) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866527) (lf 15638257833) (lf 3277149))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 46732801122323) (lf 11275108392) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 1843417) (lf 3285391)) (node (node (lf 87421711769747) (lf 12885590080) (lf 87421711769747) (lf 87421711769747)) (lf 4362559541) (lf 9445746397716005191888) (lf 3277113)) (node (node (lf 123708011454609) (lf 15436054630) (lf 123708011454609) (lf 123708011454609)) (lf 141300197744801) (lf 68727060930661) (lf 3359079))) (node (node (node (lf 10268844169) (lf 85772107743256) (lf 10268844169) (lf 10268844169)) (lf 130303739125925) (lf 16174948557) (lf 17248887001)) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 53332555767885) (lf 3260687)) (node (node (lf 1302559) (lf 1597540) (lf 1302559) (lf 1302559)) (lf 8389042205) (lf 13134568226422340206660) (lf 3342661)) (node (lf 29139809902597) (lf 55531042021381) (lf 62129856897071) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 1044953874766020744) (lf 62129856946257)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 12544182333624451366932) (lf 14093884494345342271550)) (node (node (lf 6715326495144419672198) (lf 12214362166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 69825364418591) (lf 3211559)) (node (node (lf 35736342749209) (lf 16107823216) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 130857387475110) (lf 3490133))) (node (node (node (lf 13221568645) (lf 425991) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 7315529805) (lf 141303419314353)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 62125695639569) (lf 122060220711062) (lf 141304358772929)) (node (node (lf 84628054252200188107194376) (lf 12482936890) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953443865) (lf 53332690018385) (lf 3375413)) (node (node (lf 106113677910169) (lf 14362312790) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588483047582) (lf 1908905) (lf 3408225))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 778319) (lf 811059)) (node (node (lf 46730922074117) (lf 139649252048936) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 1794139) (lf 3482023)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959857197) (lf 9445746397715736690848) (lf 3277119)) (node (node (lf 2617548835) (lf 17046683772) (lf 2617548835) (lf 2617548835)) (lf 140750441922720) (lf 68727060930605) (lf 3506535))) (node (node (node (lf 9887797121271134789636) (lf 100065759117336) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1062946280693907620) (lf 16175079633) (lf 8389615707)) (node (node (lf 47830836387863) (lf 12482723892) (lf 47830836387863) (lf 47830836387863)) (lf 3557187621) (lf 53332555702301) (lf 3178773)) (node (node (lf 4228112407) (lf 16107724912) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 13134568226422339960868) (lf 3342663)) (node (lf 55528894275589) (lf 112163408068740) (lf 69826438324271) (lf 3506545)))) (node (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 1695949) (lf 62129856716849)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 103367511432038939215151174) (lf 141304358756543)) (node (node (lf 18143619768341) (lf 117659958689846) (lf 18143619768341) (lf 18143619768341)) (lf 12282282134) (lf 123710025195679) (lf 3375401)) (node (node (lf 53328528777241) (lf 17047347326) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 62129454243881) (lf 3424599))) (node (node (node (lf 13221666949) (lf 12482723847) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678582308) (lf 7315496973) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 53332287348761) (lf 141303419248833)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124557991190806554) (lf 53332287299617) (lf 3506485)) (node (node (lf 106113677893785) (lf 131956428636256) (lf 106113677893785) (lf 106113677893785)) (lf 4362592305) (lf 109412288176133265261609002) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 15435874311) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 10994736881380318609451) (lf 1827023) (lf 8523800663)) (node (node (lf 46732801122309) (lf 105564659515436) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 14832853147) (lf 3178761)) (node (node (lf 121506840682651) (lf 1695811) (lf 121506840682651) (lf 121506840682651)) (lf 8389091357) (lf 6778806307) (lf 3440961)) (node (lf 11476983971) (lf 565315) (lf 132507057873069) (lf 3359083))) (node (node (node (lf 95118293049477) (lf 13087473688) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 5839167571) (lf 8523833403)) (node (node (lf 84023517438318590189256710) (lf 647220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363446580124630417428) (lf 105181121517887267174711324) (lf 3326231)) (node (node (lf 10805829783) (lf 17047249022) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 108203214782563847118798918) (lf 3260747)) (node (lf 92370051022980) (lf 15503909063) (lf 140203907735787) (lf 3424627)))) (node (node (node (node (lf 2483101701) (lf 10200743943) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 1794255) (lf 13577312605488510992432)) (node (node (lf 3288604689) (lf 10469670940) (lf 3288604689) (lf 3288604689)) (lf 35737416622121) (lf 103367511432038389123694614) (lf 140754602934462)) (node (node (lf 18143619751945) (lf 131953610063926) (lf 18143619751945) (lf 18143619751945)) (lf 31339772813353) (lf 140202699612375) (lf 3522857)) (node (node (lf 53330676293657) (lf 15435874388) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309487) (lf 16175145191) (lf 3359067))) (node (node (node (lf 73735) (lf 1597447) (lf 73735) (lf 73735)) (lf 89464347826477860678565896) (lf 14832738501) (lf 1007735)) (node (node (lf 84672462880915) (lf 13892911144) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 123709622509721) (lf 3195139)) (node (node (lf 972865490711117960) (lf 12885450816) (lf 972865490711117960) (lf 972865490711117960)) (lf 12752216218) (lf 12986944727638820388896) (lf 3424567)) (node (node (lf 123708011454621) (lf 16107044964) (lf 123708011454621) (lf 123708011454621)) (lf 4362477601) (lf 1941613) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 1015815) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 62128917192721) (lf 7986667575)) (node (node (lf 85772108734610) (lf 117659287601196) (lf 85772108734610) (lf 85772108734610)) (lf 3691421747) (lf 53332555817045) (lf 3178765)) (node (node (lf 990879889489084564) (lf 14362894422) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389140525) (lf 59930430971973) (lf 3547567)) (node (lf 55528088969251) (lf 1614019) (lf 1957999) (lf 3285391))) (node (node (node (lf 385055) (lf 117657945423896) (lf 385055) (lf 385055)) (lf 4228243499) (lf 5839151123) (lf 69827243663455)) (node (node (lf 118207768879251) (lf 15033172020) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 121510666272924) (lf 3473689)) (node (node (lf 12819095707) (lf 14362992726) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 108203214782563297027211302) (lf 3211601)) (node (lf 56627600613411) (lf 14564253833) (lf 140203773485287) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 972891882010476680) (lf 9372026984762097385646)) (node (node (lf 1695889) (lf 10201563160) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 51132995510293) (lf 14093884496544902529086)) (node (node (lf 118208171532435) (lf 17046683700) (lf 118208171532435) (lf 118208171532435)) (lf 93696104703966975552176150) (lf 53332690001951) (lf 3178785)) (node (node (lf 8191210140627843104918) (lf 15435874383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96111964126363120197550110) (lf 130857454854310) (lf 3391829))) (node (node (node (lf 78582687194285503361908741) (lf 11275395112) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786663461) (lf 1679437) (lf 132507192107241)) (node (node (lf 11879456905) (lf 131951865233436) (lf 11879456905) (lf 11879456905)) (lf 62125695672337) (lf 122060287959190) (lf 17249067201)) (node (node (lf 84628054252200188107210772) (lf 13087752250) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953542185) (lf 1843297) (lf 3244337)) (node (node (lf 88521357631641) (lf 14362116182) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833775) (lf 1974505) (lf 3318163))) (node (node (node (lf 1237127) (lf 688135) (lf 1237127) (lf 1237127)) (lf 1044931881915957412) (lf 1695823) (lf 1007699)) (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 15101272217) (lf 3326211)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 4362559533) (lf 8302034753247350751392) (lf 3391803)) (node (node (lf 8264866511433774596240) (lf 139653412798566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197630113) (lf 62129722662989) (lf 3408231))) (node (node (node (lf 11342585993) (lf 92369177608216) (lf 11342585993) (lf 11342585993)) (lf 130304007577765) (lf 14027432081) (lf 17181769944)) (node (node (lf 30238247673875) (lf 11543740460) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 68725987057749) (lf 3293455)) (node (node (lf 2214846487) (lf 15435874371) (lf 2214846487) (lf 2214846487)) (lf 11658900736126495326236) (lf 13134568226422340206628) (lf 3211591)) (node (lf 55528894308389) (lf 11953868503918561476612) (lf 69826572574767) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 1044953874766004360) (lf 62129856946225)) (node (node (lf 1695903) (lf 10469408796) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 12544200348022960848916) (lf 115457101795695841518534718)) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 105785658223678075989245982) (lf 3227943)) (node (node (lf 53328528793625) (lf 1015887) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 1908841) (lf 3539285))) (node (node (node (lf 10000375941) (lf 1105972) (lf 10000375941) (lf 10000375941)) (lf 57727112241161) (lf 6241755205) (lf 141303419117745)) (node (node (lf 14027202705) (lf 11274715176) (lf 14027202705) (lf 14027202705)) (lf 62126769446929) (lf 1777753) (lf 17248952545)) (node (node (lf 84122774184073) (lf 117660227125306) (lf 84122774184073) (lf 84122774184073)) (lf 11511056563710617616424) (lf 53332689952801) (lf 3391797)) (node (node (lf 123705863954585) (lf 139652339056726) (lf 123705863954585) (lf 123705863954585)) (lf 9371806279240076607646) (lf 1925227) (lf 3440993))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915941000) (lf 909391) (lf 679987)) (node (node (lf 46732801155093) (lf 11543150636) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 6376104027) (lf 3514795)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 3959857181) (lf 9445746396616225063072) (lf 3350935)) (node (lf 6644097059) (lf 1153027620231053472) (lf 68726792429645) (lf 3539303))) (node (node (node (lf 95117487743109) (lf 102264782405656) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693907596) (lf 15101206673) (lf 8389615675)) (node (node (lf 47832447000599) (lf 12885426228) (lf 47832447000599) (lf 47832447000599)) (lf 3825639461) (lf 68725718556749) (lf 3211543)) (node (node (lf 6375596055) (lf 1015875) (lf 6375596055) (lf 6375596055)) (lf 35738356211759) (lf 1892455) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 69826438291503) (lf 3539313)))) (node (node (node (node (lf 873787397950718084) (lf 3473791) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427555) (lf 1679555) (lf 62129722499121)) (node (node (lf 2214731785) (lf 13087506460) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 103367511432038939215151126) (lf 140203773386943)) (node (node (lf 13745439023113) (lf 123157516910646) (lf 13745439023113) (lf 13745439023113)) (lf 104465886920854) (lf 140202833862871) (lf 3408169)) (node (node (lf 53330676293661) (lf 14362001492) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117047) (lf 62129454227497) (lf 3473751))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (lf 89464347790445215167578120) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491159056) (lf 53332287332377) (lf 1157564758318907584)) (node (node (lf 972865490711134356) (lf 131953878499386) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015911211163) (lf 12986944728738600517712) (lf 3522869)) (node (node (lf 123705863938201) (lf 15033401440) (lf 123705863938201) (lf 123705863938201)) (lf 4362592289) (lf 16040960235) (lf 3539297))) (node (node (node (lf 84122371432581) (lf 15436144742) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 1958095) (lf 8523800631)) (node (node (lf 83418980732527781374738436) (lf 11543273516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030800529) (lf 14967070875) (lf 3211529)) (node (node (lf 86322065875085) (lf 1695939) (lf 86322065875085) (lf 86322065875085)) (lf 4362510381) (lf 7181492323) (lf 3473729)) (node (lf 93469629776035) (lf 581699) (lf 132507057627309) (lf 3309933))) (node (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 6107603027) (lf 8389615725)) (node (node (lf 84023517546408279781031942) (lf 1695796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 123709890977949) (lf 3375385)) (node (node (lf 12819112095) (lf 688207) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 108203214782563847118798886) (lf 3293515)) (node (lf 94569074278532) (lf 8486466157489704943750) (lf 140203907735783) (lf 3539315)))) (node (node (node (node (lf 4630585349) (lf 10201653272) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 1925327) (lf 111225344864161882050265136)) (node (node (lf 5436088337) (lf 117658213859356) (lf 5436088337) (lf 5436088337)) (lf 62125695688745) (lf 122610110881943) (lf 1153061708313116862)) (node (node (lf 31338296188949) (lf 12214829110) (lf 31338296188949) (lf 31338296188949)) (lf 31339772813337) (lf 140202699579551) (lf 3195179)) (node (node (lf 53330676293649) (lf 16107044948) (lf 53330676293649) (lf 53330676293649)) (lf 105015911309471) (lf 132506789404841) (lf 3391835))) (node (node (node (lf 188423) (lf 1105987) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 15906480325) (lf 974947)) (node (node (lf 1220629) (lf 11274977320) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 1777879) (lf 3227907)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 141302345490641) (lf 3473719)) (node (node (lf 106113677861009) (lf 1015908) (lf 106113677861009) (lf 106113677861009)) (lf 11806208975238511067168) (lf 62129722712165) (lf 3457381))) (node (node (node (lf 10268778629) (lf 1106044) (lf 10268778629) (lf 10268778629)) (lf 97318390292645) (lf 12396644407632502292496) (lf 2105577)) (node (node (lf 83572884127876) (lf 123156845821996) (lf 83572884127876) (lf 83572884127876)) (lf 3959857203) (lf 68725987057755) (lf 3162383)) (node (node (lf 990879889489084556) (lf 15033172035) (lf 990879889489084556) (lf 990879889489084556)) (lf 8389140509) (lf 59930430971941) (lf 3178821)) (node (lf 55528894275619) (lf 1630403) (lf 62129856929895) (lf 3309935))) (node (node (node (lf 9961593105864873607174) (lf 123155503644696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 51132995625029) (lf 69827243663423)) (node (node (lf 100615985504407) (lf 819252) (lf 100615985504407) (lf 100615985504407)) (lf 65425170161703) (lf 1826911) (lf 3490073)) (node (node (lf 14966579355) (lf 15033172047) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 131407277777063) (lf 3244369)) (node (lf 30239724216359) (lf 15637995657) (lf 140203773452463) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8e18d832310d5 0x13b622d84ed0a79 0xdc424b864f0609 0x15da4e7c0f30a0e) (w 0x12624e8c2070bca 0x274e32e80ef096a 0xc842bb864d0605 0x6ac04949d58406)) (q (w 0xcdc13741ab8376 0x1b7c3fe872293af 0x276e402872e93b3 0x13f2398c6cb0e61) (w 0x1fe43b944fd8846 0xc4eec4130d7e 0x2786402878693bf 0x1b4c3ad49e38ea6))) (q (q (w 0x27963f587be8eb7 0x27a62b389e78e66 0x1b0600186c10d7d 0x1fc35e87ff0dc1) (w 0x1fec3aa49eb8006 0x27be408873893db 0x1ee44f8c8110f89 0x80c2b3857713e7)) (q (w 0x27d632d855103c6 0x2c24fbc8051005 0x13242a649f9809a 0x1b3c3c649fb8382) (w 0x27f639888068d9f 0x24a4f1c9e30915 0x24a4ffc1b1038a 0x7541114a018372)))) (q (q (q (w 0x281603880b09407 0x1ba603f86c90dd1 0x1c41394a078eda 0x15dc32683069413) (w 0x51c19e4a0b8cb6 0x1b7c3fe86d4941b 0x194236ac07f00aa 0x70404947f18fe2)) (q (w 0x28463678734941f 0x1cbc509c8050df1 0x1cde3698736942b 0x1e5250bc17d09b1) (w 0x286e40a8a198ff6 0x1fec39e4a1d892e 0x1a1250fc8150e7b 0x141429c4a2189fe))) (q (q (w 0x28962f1861c9447 0x289e0bd80bb0219 0x28a63e487fb1029 0x203a515c32d077d) (w 0x28b63dc880f9022 0x1f223a1c6d30e85 0x203c3f147c98ff6 0x28c630e8685145f)) (q (w 0x1eb2519c9f70fc9 0x28de4018a35900a 0x1d643d9c7b50f65 0xc540c0810e9473) (w 0x60c34e4a3b8622 0x1b843ff8770947b 0x1bda51fc07f0826 0x49c520c7391022))))) (q (q (q (q (w 0x29161be86889487 0x1c52523c8110fc5 0x292e1838a4993de 0x1a14526c80f0f55) (w 0x22d435888c8949f 0x131c0e1813a94a3 0x249c41b801694a7 0x29563fd87bc924f)) (q (w 0x295e42489790125 0x1c7a4adc95b002d 0x16b4126471f8ffe 0x296e4ed875294b3) (w 0x297646a82d511c9 0x297416382cb129d 0x28d651a878694bb 0x1c0a52fc4cb0275))) (q (q (w 0xfd42c447038ffe 0x298e2a8888294c3 0xfb2365c6cb0f5d 0x2996206840b086e) (w 0x93c12681d303ed 0x29a640287ba94cf 0xb040494a6b8fca 0x1144229840c94db)) (q (w 0x29c6366873294df 0xa1c539c1770125 0x8441c9831694eb 0x29e61c7809294ef) (w 0x29ee1ee83df0815 0xe5c34d4a7d802e 0x2a0639b82f494ff 0x2022541c20d0629)))) (q (q (q (w 0x150c0e44a858fd6 0x150e1fa84a88393 0xc4a3b5c7dd0ed5 0xb2c1274a878752) (w 0x2a2e2de86349513 0x199a546c28d0125 0xd6c4734a8f8996 0xd6c4434a9186ae)) (q (w 0x2a56508848c9527 0xc4a54bc2110125 0x291c3e24a998716 0x2a6e273853c948f) (w 0x2a7612681d3049d 0x2a7e1cc839b0125 0x234a550c80f1001 0x153a551c357068a))) (q (q (w 0x16b45474aa588c6 0x8441ce830e954f 0x2aae1ce80929553 0xc4a556c1f104d5) (w 0xaec0494aaf8742 0xd040bb8a8c9563 0x2ace0b98a8d867a 0x29e255ac5050d11)) (q (w 0x1b243bc4a79871a 0xc4a364c6f50826 0x2ab400b4ab7873e 0x2ae61b4833c955b) (w 0x2ab255dc2590681 0x1a72556c14902a6 0xe940494abd8a2e 0x95c5564abf8746)))))) (q (q (q (q (q (w 0x69c54680930576 0x2b061ce833a955b 0x12b2561c7710825 0x178c30d4ac587ea) (w 0x2b26148824c958f 0x2b02565c2c10792 0xe7c19e4ac184ae 0x2b040498acd828e)) (q (w 0x2b462de826e959f 0x2b4e32b837d0609 0x1e220e4c1750391 0x2b5e4038ad58ff6) (w 0x2b6614982890499 0x2b6e0da81b71291 0x6d446a8aad1245 0x2b760388ace955b))) (q (q (w 0x2b7e32186490d11 0x1a2e346863d0d15 0x148a346c475092d 0xefa570c17f09ae) (w 0x2752571c099012e 0x195c1b985e30b2a 0xa54147833a93ab 0x159a572c5b70c0a)) (q (w 0x14143454ae78aa2 0x40c2a14ae98bc6 0x1aec3b7841295d7 0x2ac14480928edf) (w 0x2bbe238809295db 0x2bc616c82c50125 0x24a579c2150b11 0x27bc40042c38586)))) (q (q (q (w 0x2bde07f809295eb 0x1bb2288c5110949 0xc06b86b90ffa 0x5e4055809281af) (w 0x1b943ee874c8ddb 0x1aec3bd845e8e9b 0x53235dc07f0dbe 0xcf257cc0b909aa)) (q (w 0x20443c84afb8716 0x164c101823495fb 0xfc020830695ff 0xf4c1cd8a009603) (w 0x80c1814a018796 0x40c18a4b038cb6 0x6be0d78a0e960b 0x1bea507c6450acd))) (q (q (w 0x1ed437f49ed93da 0x7fc1bc83028dff 0x2c2603b8272960f 0x1b1620986c50ee9) (w 0x1b84049827500fd 0x2c2e10683108eeb 0x2c361f5802f0889 0x1232587c5ab0c75)) (q (w 0x40c1894b11819e 0x2c561b483109627 0x2c5e2b4864b0919 0x2c6625b819d024d) (w 0x49a58dc04d0479 0x40c2544b1d8a56 0x2c865348716963f 0x1bf2591ca130f0d))))) (q (q (q (q (w 0x2c96096871b0fd6 0x1622593c7730825 0x14f2594c1f907de 0x1fec38c4a399472) (w 0x2cae10a83108e33 0x15d2366c6cd0e35 0x1b8403f4b2d8aa2 0x1b4e3698700965f)) (q (w 0x1efa37dc7fb0df5 0x1efe33c8701950a 0x1fa542c1950a79 0x2cc615889d993b2) (w 0x2cce16682bd0125 0xe3c19cc1470671 0x3bc32e8304966b 0x2ce61068a3a966f))) (q (q (w 0x129a59dc1f90475 0x29c438d4b3d897e 0xbd4327848a8e37 0x1cbe397878714e3) (w 0xbd259fc1f90629 0x2d0e0f38b4185ba 0x2d1607580e713d5 0x199a5a3c6470915)) (q (w 0x122a5a4c5a7098a 0x15644ef4b4b89ce 0x177c4ef45598aae 0x2d3e034840a969b) (w 0x14f25a8c4cb0b5a 0x19ac4ef4b538f5e 0xff42564b558cda 0xa4453944ad894e)))) (q (q (q (w 0xc1a539c3150626 0x2c842b34b5785ba 0x2c862a8859315fe 0x2d6611981f90631) (w 0x139c0968a130e5d 0x8f2397c4b7019e 0x104a509c1e70b2e 0xd6c4a947798ef2)) (q (w 0x2d7635b866696b7 0x20025afc9f10e29 0x12ec2534b6193e2 0x26bc32e892096c7) (w 0x271c32d892096cb 0x1b2e365879496cf 0x65424b87958a72 0x17dc2c24b6981de))) (q (q (w 0x2db61d28a0c96d7 0x22d415d82c90126 0x23542b289530b2e 0xd8c3228669112a) (w 0xd4433c892306ca 0x1e343da880b0f82 0x11d425884e70912 0x2dbe2e2883b1286)) (q (w 0x25125b8c3ef0929 0x283a5b7c8ef16de 0x200c5a5867905e6 0x1eee27387870f76) (w 0x132c2d68069081d 0x2dce3fc86d8941f 0x284c20980530ee6 0x19e4178866d0cd6))))))) (q (q (q (q (q (q (w 0x13411b4b758b8a 0x16842c3840f03f2 0x1ef42b38551129a 0x79c5ba88070ff6) (w 0x21c42658a0f116a 0x250449e8839019e 0x39c0944b758b8a 0x21c400180551216)) (q (w 0x283c35f86d9159e 0x1dcc45a87f90592 0x104c0ef81e705de 0x19ac44a88d50ace) (w 0xd941b186450cda 0x1f041a886791246 0x2d2c3c687b51016 0x116422e85dd16ea))) (q (q (w 0x1c5c3f286250c3a 0x20e43dd88050df2 0x20ec4a18941127a 0x2dde27385c50532) (w 0xb2418f8acf1215 0x192444a88d505ea 0x19e4491836506c6 0x1ed4405873506a2)) (q (w 0x250c0678b4b0f1a 0x12625bcc4e71076 0x62431e813b01ca 0x1eb4405853d0cf2) (w 0x204440287b50f22 0x2dee3c287870f1a 0x24c57682850b0d 0x34c09e8895034e)))) (q (q (q (w 0xfbc5bd8b4b017e 0x2d440348459015e 0x2de443884cb141e 0x165c2b0894d116a) (w 0xf8c5bb858f0b22 0xf9423a84b109ce 0xf842e2883b1286 0x253c4a288ef16de)) (q (w 0x1a644a94b6f9292 0x12225bbc4ff0a0a 0x2de640283e10f0e 0x9325b7cb6f1295) (w 0x17745bb4b7b80d2 0x1eb43f285370c36 0x11d42e287bb100a 0xff42c44b7d89ce))) (q (q (w 0x242c5bfc215049a 0x199c5478871063e 0xe8459b890a9703 0x19244a9869d06d2) (w 0x19e427f85051246 0x1eb4405853706a2 0x204440287b50e72 0x2d2c3c287870f1a)) (q (w 0x2e045538871019e 0x16442cb894d116a 0x11d42e28b7d0b1e 0x3bc0944b7d89ce) (w 0x93c10a804d1216 0x192417a81d9048e 0x1be440587350cf2 0x1e1c3c688050f6a))))) (q (q (q (q (w 0x139c23a80cf1696 0x4f40d98aac9703 0x23540f9801701b2 0xd941b18351112a) (w 0x21c4034824f153a 0x20ec4a1893f1702 0x4f405b8110955b 0x2db404981b30276)) (q (w 0x2db41a8892296db 0x8541098365112a 0x20ec4a18069049a 0x161c349831096db) (w 0xc7c4858b83842a 0x22d45568b6d10e2 0x124c2c88597129a 0x2df4330865f0b8a))) (q (q (w 0x33c06981a096db 0xac40f38566970b 0x1f0433c83630c8a 0x2d2c3c687b51016) (w 0x1ff43838723170a 0x9ec04e807f0dbe 0x14f430d86250a0e 0x20143d687e50a6e)) (q (w 0x2df435b8b6d0f76 0x17145b789411072 0x139c23a894f1296 0x2db64a288ef1292) (w 0x2dd25bec4b11289 0x2d2c24480d507c2 0x1eec402871709ce 0x2dd64a288ef0b8a)))) (q (q (q (w 0x21c45c2c0ef1215 0x1a6c45a8a0f0742 0x15944a981e707c2 0x1914334868d0ace) (w 0xd4433c89230c7a 0x1e343da880b0f82 0x1eec402879316ea 0x1774308861516ee)) (q (w 0x116c22c85c516fa 0x139c23a88ef08ba 0x141c03f4b75928a 0x1ffc1f786e1092a) (w 0xc2d086bd080a 0x18fc2a88555129a 0x79c30e8567053e 0x132c55388b50b2e))) (q (q (w 0x31406a83e110e2 0x1ef45a58489019e 0x1fec3c887e50f12 0x200c4038811100a) (w 0x250449e88391002 0x1e2627384750b8a 0x1fc1f985070929 0x8f411c829f03fa)) (q (w 0x1eec40287930e2e 0xc55388b50b2e 0xbcc178887100a6 0x20e406780c501aa) (w 0x11d42e28941127a 0x1fc13b861c9007 0xfcc0b385910aee 0x11d429c84950d1a)))))) (q (q (q (q (q (w 0x2e1e13b830296ef 0x2e262b3861d05de 0x22d44e98aa710e1 0x2e242c8859707e6) (w 0x1fc1b483a11216 0x2ddc27f85070d3a 0x1f143d687e50f82 0x20143da87390f22)) (q (w 0x1e143c3878d1022 0x1b6437088031696 0x1fe43ff87690d7e 0x254c20987730ee2) (w 0x1914334866d0cd6 0x19e449186490c7a 0x20e45ba878906a2 0x17145be8941127a))) (q (q (w 0x23bc22e845b08b2 0x1afe4a284e708ea 0x19c4388acf1709 0x15ac1f0840f141e) (w 0x2d2c3c687b50f82 0xbbc178889511aa 0x20ec4a1836506c6 0x251423a88ef16fa)) (q (w 0xf8450788708db3 0x139c5a58489019e 0x1e4431e84988dc3 0x1b641f0840507de) (w 0x248c17786450ad6 0x202c3e083510cf2 0x1e143c688110f6a 0x253445a8aad0dc2)))) (q (q (q (w 0x17145be85910b2e 0x2514273847511de 0xfdc5c088708db3 0xf8445a8405141e) (w 0x159c2b281e705de 0x202c3e086790c8a 0x124c41d8943127e 0x69c3ba473989ce)) (q (w 0x3943b881370ffe 0x125424c84130a0e 0x1dce31e866d0cd6 0x1254001850113b9) (w 0x159c31f85530aaa 0x19e440387fb0f7a 0x79c1f780650ee6 0x21c444a8405081e))) (q (q (w 0x35406983e1116a 0x1b8405f80cf018a 0x1ed43c68b4b0912 0x1eec40287930e72) (w 0x1afc32f86610db2 0x2514477847509ce 0x250c4a0893d1072 0x11642e28b7d1076)) (q (w 0x1d8a35fc45d08b6 0x1ae400146d98ff2 0x1afc5b646b98ffa 0x2df44a78b6f1296) (w 0x6cc0b146bf9292 0x19a434446e180e2 0x1d8e40386788e73 0x11ee23d85010929))))) (q (q (q (q (w 0xb5c3b9c0670499 0x84c2fc85868eeb 0x1e1e12c81d68bf3 0x1e260f8825904d5) (w 0x1e3607284ff094d 0x1e4610985ff0b0d 0x12623ddc42309f5 0x190424547bd88ea)) (q (w 0x200e31f85668f8b 0x277622b84510c71 0x4ea27ec41b09f9 0xea40494aad8206) (w 0x3fc1894b6d874e 0x2dd61698a6c96df 0x1a7e54f851b0d3d 0x2dde1ee83df0809))) (q (q (w 0x2df60f581e11189 0x24a5c0c3e10809 0x28825c2c3950726 0x10e42024a218bba) (w 0x39424b4b89887a 0x2e36034813a9717 0x3825c7c4d30949 0x16dc2124b918066)) (q (w 0x2e4e31c863b0882 0xc425cac2110621 0xfbc5c04b97970a 0x2e6e08181369733) (w 0xc4c18880ff152d 0x115c229858a952f 0x2e7e23a848a973b 0x2e8632584810ad1)))) (q (q (q (w 0x1c6e17a871b0469 0x2e8e06c80f9026d 0x18e25d2c3f50949 0xf3a2cec59d0bee) (w 0xfb42074ba78722 0xf741f64ba996ee 0x2dde5bb8b9287db 0x1ce44318a791275)) (q (w 0x1c40ad4b9386d2 0x28162388a049757 0x24c449d8505125d 0x2ebe26a833c975b) (w 0x13ea5d8c2dd1605 0x79c4704bb38882 0x2ede2de8678976b 0x1fa372c7dd0dc9))) (q (q (w 0xe261c4874d8e9a 0x4d25dcc29f055a 0x4da5ddc0e5009a 0xfd42554bbd81ca) (w 0x1154228854c977f 0x21404183ae9783 0x1b7c3fe87069787 0x68603f81a10e0f)) (q (w 0x2bc2383c70700fd 0x18da5e2c391141a 0x1a1c33c85dd0b7a 0x14342858a3e8c6f) (w 0x2ede5db826c978f 0x2f261b283511125 0x28fa5d3cbc5174d 0x79c4de4bc5812a)))))))) (q (q (q (q (q (q (q (w 0x2f3612d833a9797 0xc3e0238049061d 0x2c6c09e4bcf8126 0x9ba58dc0bf05e6) (w 0x1a72221c4410886 0x42c1894bd189a6 0x2f560d88bce97a7 0x1a145ebc4ff0949)) (q (w 0x2f6e19b826a97b3 0x1f6a5eec2950125 0x104c2f887710ffe 0x28160328a048ee3) (w 0x27aa5efc2590675 0xafc0494be1818a 0x20443f842bf85a2 0x2f8e08483128fe3))) (q (q (w 0x91253ac0ab14e9 0x1af40014be580b2 0x1d363a683868d7b 0x1a1430e8171055a) (w 0x2f9e343861d053e 0x1bcc372c6e500fd 0x2d3e1fa8b4e97d3 0x2fae23a80ef092d)) (q (w 0x15225f6c3f50b09 0xf425f7c6ad0a2e 0x15da5f8c3970d5a 0x2fd62f18bf38aa2) (w 0x2fde1cb86ab07a1 0x289a5fcc46f0125 0x11545704a27808e 0x2be60ac8af895c3)))) (q (q (q (w 0xfda304c4570c11 0x115429043f787be 0x149622a85248a43 0x1812303c4570c0d) (w 0x115c300460588ae 0x148e22a85228c03 0x872111c0490445 0x115c301421d8092)) (q (w 0x87e024821e8c07 0x280a110c0490441 0x11c0864a038516 0x4460238110821b) (w 0x11ca087c047021d 0x114035447388a2 0x1bb622a86ec80d7 0x2d22576c45715d9))) (q (q (w 0xe843504b498d5e 0x167e2cf85f897f7 0x3da07ac03f01e9 0x112422f40f7807e) (w 0xfc602183f088bf 0x14a1f9c04307e5 0xf402a4053807a 0xf9e1ea83e680ab)) (q (w 0x17ca287c44d0a1d 0x113c2f845f3889e 0xfa61ea83e88be3 0x822230c44908c1) (w 0x10410542098082 0x17e61728ad28417 0x150a0e4c0ad0391 0x16ac3ba4ad3897e))))) (q (q (q (q (w 0x2e8e0d38ba28eeb 0x2faa4e8c65b13a1 0xf436a4beb8966 0x27d62c989f48dab) (w 0x2aca532ca7b14c9 0x115c5724a7b811e 0x15661ed85589567 0x273a3b8c44f0ee1)) (q (w 0xfc5a249cf8cba 0x2d164ee8b7695cb 0x2ee25bbc1c517a9 0xbc458d4bb98556) (w 0x16dc31486049637 0x1b1c00146298d26 0xe36180028d8f 0x1fa013c6d1004d))) (q (q (w 0x1b7c03f46c38dc6 0x1fe373807e8da3 0x742051c6eb0145 0x1ddc20941d18e12) (w 0x1b7e3cf84d08827 0x1342371c7a109a1 0x1f542da44d18f3a 0x1b9e3f986508b6b)) (q (w 0x1942375c7f50ca1 0x20440e846518fee 0x134640884d083a3 0x1f2a2dac8110b69) (w 0x1fac3f447098fd6 0x1e663da87988eef 0x1d1a371c7b50dc5 0x201436f4747900a)))) (q (q (q (w 0x1b9e40286e68dbf 0x1c72375c7fb0dd5 0x1d74013471d8eba 0x28e3ae80a2804f) (w 0x1f623a5c7fd0e95 0x1ff4368475d8ffa 0x1d263ff87488da3 0x1af23b0c7ff0ec1)) (q (w 0x1ffc56146bd8ffe 0x1da63fc87688f3b 0x1c3a378c7f90de1 0x1fe43e9470f8ff2) (w 0x1e063ee87808f3f 0x1fa001c7dd0005 0x1e9c209407f8f4e 0x1b6e3a786da8827))) (q (q (w 0x1c4a37ac74f0de9 0x1d3c39547138e9e 0x1b1e3a786c68e57 0x5a1eec3dd002d) (w 0xf7c00b4417882e 0x1086210801687bf 0x5a3a7c83d002d 0x22e400b47a192ae)) (q (w 0x1ed64ba80168f4f 0x5a3e5c965002d 0x25a400b47d3912e 0x1f664ae80168fab) (w 0x5a3eec8f3002d 0x243c00b47e9927e 0x1fce43a80168fd7 0x5a3fac971002d)))))) (q (q (q (q (q (w 0x25b400b47f792c2 0x4e0098424802f 0x1092005c00b0849 0xf5c1f84015802a) (w 0xfce1eb83f287e3 0xfca1f8c44b07e1 0x21143d043f38896 0xfde22983f6884b)) (q (w 0x18a23d0c0491405 0x12c1ef4629852a 0x1d3e01d874e87bf 0x1ed23d3c8270f4d) (w 0x214c3e547b590c6 0x1f4e41187d28f97 0x1f623eac8570fa9 0x21244ad47d99096))) (q (q (w 0x1f7641787dc8ff3 0x1faa3f4c83b0fd1 0x207c3f947eb9066 0x1fd642f87f48fe7) (w 0x5a3fbc84f0fed 0x19745f5401790b6 0x1ff60448a7a8ff7 0x2e9a1e0c3c116ed)) (q (w 0x4c3f447ff8d56 0x2c4a1825904b6 0x7d2402c94304b6 0x9ac2ea80150016) (w 0x173c0f741f584de 0x1ae4360870b164e 0x1c2e00987f883df 0xc12408c2dd0605)))) (q (q (q (w 0x79c451482385ba 0xce4049483d9116 0xaf4166833994f2 0x212602c80b0908b) (w 0xcfa43ac3a10675 0x1b0244bc147073e 0x2bea45cc2e105c6 0x276c39d48f38296)) (q (w 0x24fe23780b0921f 0x2f340094957859a 0x257616383c892b7 0xe2c1e48b6f1665) (w 0xb2415d8bce92c3 0x153c34a854692cb 0x25b62fe85ba92d3 0x25c615085c1147d))) (q (q (w 0x4424bac07104d5 0x27aa501c17b0176 0xc0a53dc8bb116e 0x3945694ac38cae) (w 0x189438c87e696ef 0x2f561518624974f 0x103a5f5c1fb15c9 0x124429e83e108b2)) (q (w 0x1a725fec7850f56 0x1fec1b48bff89fe 0x1e643fd4c01966e 0x2faa601c74109fe) (w 0x543854beb83fe 0x26e45f58ac28e17 0xc0a561c95f12fe 0x11241ea8beb0f8a))))) (q (q (q (q (w 0x2b0c274853d0922 0x4b4093804f00a2 0x4c3e947c58192 0x4c49347d3802a) (w 0xfd42034ac3802a 0x301e25f89ac980b 0x161a604c45b147d 0xd1449c4c0b8b42)) (q (w 0x287c3434c0d920a 0x7fc2f38303181f 0x2ddc4a64c118cae 0xfd42d085849827) (w 0x4c00587e8982b 0x2c3ee4c17802a 0x122a60cc0150026 0x12fc4a34c1b88f2))) (q (q (w 0xc940ca87c4983b 0x2fba3e2c4b70a4e 0x13c11c4bef8976 0x49c0288ae4983f) (w 0x28fa610c325025a 0x1a1c2f0850908ba 0x14f439e8503102a 0x1eac3e284ed0a72)) (q (w 0x12dc32b86f70f0a 0x13a40ca83251822 0x1440cd812c89db 0x140c2848a3e8f8b) (w 0x94c0a183349847 0x1fc37287210e0a 0x94e48782f48287 0x271219ac00b1585)))) (q (q (q (w 0x2c0c2fc89ad16ee 0x14ac60d4721966e 0x140c2f08c210286 0x1a1c0ed81e50a12) (w 0x205417a87c50d12 0x1d1c4f086ff09da 0x1d044f7873d13b6 0x304425b86570e76)) (q (w 0xb94192837d0cea 0xc943904143819e 0x50a276c37d05ca 0x25bc42e84ed069a) (w 0x272448289cd131e 0x1a9c35986b1136e 0x79c4df414392a2 0x276c295c2f509db))) (q (q (w 0xdf439087478e76 0x1c8606782e5064a 0x2b0e3fd8b1d0915 0x1d1e06783250e8d) (w 0x12a40fc80e50601 0x16841fa84bf0b12 0x2c0c4d68b1d938a 0x1d1e3a38325166e)) (q (w 0x1342c481f90471 0x12fc2d083f50816 0x309e2a88578984b 0x271432d8c298406) (w 0x165c58b83e1184a 0x1b0c3b483f1137e 0x1b3c36689e50f8a 0x1cd439989f10dfe))))))) (q (q (q (q (q (q (w 0x263c42e82f50e5a 0x124c25b80cf064a 0x1b3c5614c2589da 0x1cb439a8afd0dfe) (w 0x2b0e0778475096e 0xde461289ad0a56 0xb94192874706f6 0x1d1e44389a1019e)) (q (w 0x2c761928b031639 0x196c1018593184d 0x26fc34d85f7138a 0xde4361876907e2) (w 0x1f1458e836906f6 0x1cd44f789f10dfe 0x263c42e82f50e5a 0x12dc06782e5064a))) (q (q (w 0x2b0c4d64b1d8926 0x272427682f5163a 0x24e417283250e8e 0x1d1e44389a1019e) (w 0x2c76361876907e5 0xdec1bc820300a2 0x2cdc18384990252 0x1cd44f78afd0dfe)) (q (w 0x197417283250e5a 0x11d4295837981de 0x26dc5f789ad0966 0x33c39089cd0e8e) (w 0xc941728143120a 0x263c4a888871272 0x50e60689a110ba 0x14ae32985e30d0d)))) (q (q (q (w 0x1c8625f85a116b9 0x1e723a3c6551569 0x13943bc4ab58bc2 0x286c24a4bef89ba) (w 0x3544ef4c0d8d0a 0xa4c3024c25818a 0x2d72613c5850b12 0x19d42954c2b897e)) (q (w 0x30be33a8746985b 0x122a618c291043d 0x30ce25b80c909d2 0x30d608585230949) (w 0x1bda61bca6b0c39 0x27846194c3995fa 0x30f62d086669877 0x2dc0874c3f897e))) (q (q (w 0xc4418a81811883 0x31160f185669887 0x153a60cc8f71831 0x1dbc3bd4c47898a) (w 0x164c2b34c4988c2 0x2c945094c4b8aa2 0xddc3614b258656 0x1c243994c4d86ea)) (q (w 0xfc417a8575189f 0x1612628c7691172 0x3142629c3ef0bba 0x31562a885e30ca6) (w 0x4a261acc350951 0x2ed262bc03f007a 0x2c3e94bb583c2 0x31662d389368fa7))))) (q (q (q (q (w 0x24d260bc943182d 0x316e2b385a10aa2 0xf4c1e683951665 0x317e0c7812698bb) (w 0x1b3c17a864f1621 0x15a43e187c10e6e 0x318e27f849698c3 0x4b2385c00b0e15)) (q (w 0x28bc30e4c65809a 0x23404182da98cf 0x8d40fc8586811b 0x16542f18a3098d3) (w 0x31ae1c086889463 0x31b62f085bf0c39 0x31be311852f0d15 0x63c374827f0bce))) (q (q (w 0x11dc26e848a98e3 0x31c4072812698e7 0x31b40fc8779062a 0x1cb440785970e36) (w 0x1bfc3e287330eee 0x31c619582f50e6a 0x31d62df85530acd 0x31de29d86150d15)) (q (w 0x1a1263cc0b901bd 0x82a63dc5e30ca6 0x15442aa85e70e1e 0x159c30e83e3164e) (w 0x1ddc6398b1718ea 0x1cd439986cf13ca 0x79c2cb82f50e36 0x13942d98a3e8e1f)))) (q (q (q (w 0x1944342838106fe 0x195461785050916 0xe06639867508ea 0x1cd43678c7318e1) (w 0x79c38782f50b8e 0xcac4c7896f10ba 0x12dc48f82df019e 0x26844df86b3136e)) (q (w 0x1c3e49c8905110e 0x49c638c0e50951 0x1ba44e2818f07ea 0x2c9c3bc84bf18aa) (w 0x31d44d683e307ca 0x27941c08c73162e 0x1cdc40786ff0d9e 0xbd439687350e66))) (q (q (w 0x25bc42e81e70b2e 0xb7c067832b131e 0xf221c0c9b7096e 0xe044df4c5586d2) (w 0x1acc387829f055a 0x24e448288871342 0x1c3e1a289508703 0xe0648289390702)) (q (w 0xe044e686a70e1d 0x239a1c0c9051272 0x217c4c8834d18ba 0x24141c0870f18fb) (w 0x1a1a1c0c91f1272 0x440874c7f86d2 0x2712641c21f1903 0x1ac463e4c858b42)))))) (q (q (q (q (q (w 0xe0448289c90e1e 0x50e0a1891f1272 0x1e721c0c5c7164d 0x31f663a856d07c6) (w 0x19d41bf85e70d0d 0x187422d8ab486ff 0x14246354ab58c4a 0xf6c3f84c6b8cea)) (q (w 0x11343424c8787b2 0x1c1c0d24c89889e 0x5a40b58688834b 0x137428184d09917) (w 0x141407b44d188ee 0x11dc267848a991b 0xf641ea848c991f 0x324e1b4852a9923))) (q (q (w 0x1b1636287a509e5 0x10be245842f0919 0x325622d84e50a6d 0x14ea64bc4310921) (w 0x14ea64cc449089a 0xfa264dc4610f66 0x1b663bf85670db2 0x327621584290921)) (q (w 0x327e224844f0c45 0x4aa650c4610a79 0x14e2651c03f007a 0x7411d4ca589ba) (w 0x10bc3624ca7846a 0x2cba362cc8f0916 0x2ad63128ab508ba 0x2cba654c1dd0acd)))) (q (q (q (w 0x2352655c3850706 0x1a6a656c2a30556 0x3941894caf86d2 0x32ce0fc85769963) (w 0x32d602881930259 0x1c2a59fc0e5167d 0x17745f6470b92f2 0x2c00987f4996f)) (q (w 0x13ca65cc991002a 0x30c24644f38f46 0x158c3bc86c708f2 0x1e723d1c5c70b7e) (w 0x31f663a8c7d0b8e 0x8ea1bdc37b0609 0x8f265dc0510416 0x1b0a65ec04f03d2))) (q (q (w 0x2fac1824cbf8332 0x177c2ba4beb8606 0x315c6488a3e8bbf 0x32a62aa8ca89983) (w 0x330e224844f0c35 0x20c2662c77b08bd 0xf542444b019602 0x113429b4cc787b2)) (q (w 0x172c33c4cc98892 0xc4a666c4ef1997 0x2f4c5994ccf872e 0x17843434cd18792) (w 0x33562f6868699a7 0x1f5a66bc4770911 0x1a1a2e9c5d30826 0xd4447747d786fa))))) (q (q (q (q (w 0x7a458b4cd98696 0x336e53489e107ca 0x1b0266ec2190b0d 0xdea66fcb270aaa) (w 0x2c1a1bdc2e501d6 0x9ec3b84b0785ca 0xa0413d823499c3 0x59c0b7853899c7)) (q (w 0x255e038895699cb 0xc1a673c2cd1411 0x2b542484ce9822e 0x12dc5a54ceb900e) (w 0x33be2d0890099db 0xf32678cb850799 0x15da679c3970d4e 0x178c329861d044e))) (q (q (w 0x125c08a8538844f 0x11d432a85051696 0x108c302411589ce 0x16142c48c350526) (w 0x66c54d4cf587ea 0x2e7a54dc4b708ba 0x33ac33c4cf78966 0x150a675c4b709ce)) (q (w 0x33c4834cf98212 0x2b543d9848b022a 0x2004403880b15fa 0x11d425984e70cf2) (w 0x293e527853699f7 0x311a67ec7990e81 0x872623c6af08da 0x33fe2c485850526)))) (q (q (q (w 0x1a12622c5d11889 0x2bf4407849518a6 0x14143424c538caa 0xb3c1e74d018caa) (w 0x1ddc11385669a07 0x201c40489f114aa 0x17142a886791002 0x163c2d08933126a)) (q (w 0x79c47642278cd2 0x32bc1814d058ace 0x196c10185770bba 0x33cc4844caf864a) (w 0x202433c8649195e 0x1ee44f289ef13e2 0x163c113893b1a0a 0x168449a85510b8a))) (q (q (w 0x28bc30d4d079266 0x1e543fd4d098d0a 0x1d8436b4795896e 0x27fc2a6476187ce) (w 0x1af2685c5fb0a2e 0x27aa686c2e705d2 0x2bda076c0ed01d2 0x2e1418883130436)) (q (w 0x153c28d8bf895ef 0x1c2439f4bf98a92 0x34462d688ca9a1f 0x26b2503ca0707e1) (w 0x1e3429c4d13894e 0x345637f87b3024e 0x15e42ba81fd1699 0x1af40ee8c7c83fb))))))))) (q (q (q (q (q (q (q (q (w 0xf8c0fe83f10ece 0x277a0fec55107ca 0x7a40ee85c70b7e 0x1f040fe85690aca) (w 0x11d44d68d150f9a 0x2174320847708f2 0x154425b898f12de 0x8a4306857683fb)) (q (w 0x2d362a885690aca 0xf8420384a707ed 0x2d3622c804d169a 0x217c5a686591a25) (w 0x1e2c4f2878513e2 0x49c072853d025a 0x14e427f878f0da6 0x7f46198ad50f5e))) (q (q (w 0x65425b84e90192 0x169c4e485a1138a 0x163c4db8663137e 0x80450341fd9a22) (w 0x2412503c5770aea 0x344e4658b4d8656 0x31820fec1fd0b5a 0x1da45934c6183ce)) (q (w 0x2b041e04d1787e2 0xf061c58c5d0796 0xb7c1b0893911ce 0x34664c8885f05ea) (w 0x194c1498a7f1399 0x183c1e8857713fe 0xc440fc871b0532 0x153268dc99110be)))) (q (q (q (w 0x19d43478d1d89fe 0x27fc23785e30ca6 0xe5c1c98b85139a 0x24e416f8d1b06d2) (w 0x159c2e488e70782 0x1ccc4f8880f13ca 0x264442f8d190e5a 0x131448281e70aa2)) (q (w 0xf061ac89508727 0x2d3406489050726 0x79c16e871a8727 0x1cdc5a1890493ff) (w 0x27a268ccb4d0f9e 0x79c4ff8b430c1e 0x80c68c8577120a 0x2d341c9891f0cb6))) (q (q (w 0x7f4064858f0aa2 0xbd20fec5a71392 0x19343258393952a 0x27fe19581e718c2) (w 0x197c4df81fd1909 0x12ec28b84a483fb 0xb741b98304969b 0x7f60fe8d1098c3)) (q (w 0x1fea161c2d70585 0xcf2642cb3719fa 0x2f7c3fa4cfd8292 0x7c1c94d1199fa) (w 0x7b417a4393803a 0x1af43b383f09a33 0x190423a84790af2 0xa44149869a9a37))))) (q (q (q (q (w 0x348666c89229a3f 0x1d5a691c3451209 0x62409e4d258eee 0x1ecc5a5853d017e) (w 0x139c403880b15aa 0x4e40d980e09a4f 0xd2c4764d298276 0x287c2954d2b86b6)) (q (w 0x34be0ca81269a5b 0x178c1838d0f0aed 0x49a698c5950406 0x49a61cc4971872) (w 0x33c4ff4d339646 0x316e2c78c5a9a6b 0x2d0a69bc6cf0e81 0x1e4a69cc0cf1586))) (q (q (w 0x122c24a8d3b93c2 0x34fe2748d3d88ea 0x29061838a410251 0x35060dc82d307a5) (w 0x2e140d48a6d0795 0x38a536cd4119e2 0x22ca06ec0dd000e 0x191c68040e38b5a)) (q (w 0x351652385749a87 0x122a515c19d1455 0x2c8c58c4d4793c2 0x352e2e4861c9a93) (w 0x35361f486c70ec9 0x2a9c43787fb1259 0x35462d38a8e9a9f 0x1d1a24dc3ef0935)))) (q (q (q (w 0x312a6a9c4970c8e 0xa243044c4b83ce 0x15aa6aac63b0c62 0x193c24b456b8c96) (w 0x3bc6abc4b5166e 0x302622e8c089ab3 0xfbc2ba85511265 0x1a126adc9350b1e)) (q (w 0xa641224d5d8ce6 0x3942554d5f809a 0x358e3398a3e9ac3 0x14ac34586711845) (w 0x32a41284d658bc6 0x35a6072813a9acf 0xe026b5c103125d 0xa841df43818b7e))) (q (q (w 0x11d424a4d6d86ea 0x358e3388d629adf 0x35c61df8d250c41 0x1a2a6b9c4bf07ed) (w 0xc541b480e5143a 0x28d429c4a1d8622 0x1e6440a8d529aeb 0x14da6a9c7410e7a)) (q (w 0x28fc55a8c090866 0x67c2f385e10ce6 0xefc34587470322 0x1d543d787e7102a) (w 0x302433886868867 0x19142ba4ab58c2a 0x2dc0864d778a56 0x35e625484a50306)))))) (q (q (q (q (q (w 0xf2a521ca431045 0x1a9c0d48d7b9666 0x4ea679ccf3072e 0x4ea1ffc3ff037e) (w 0x2e140df8d7d80ca 0x20dc6bfc6630626 0x19a45f34d819256 0x318c34e4d838bc6)) (q (w 0x1a9c49684750962 0x1f9c6c1893b072e 0x1ee452a8afd101e 0x248c6c080e51a0a) (w 0x22cc2c788351252 0x24cc2e285510b5a 0x318e17b89390cb2 0x24ba69cc3251a71))) (q (q (w 0x200457e847b15d6 0x19e449a84cb07e6 0x15441f18767164e 0x1af4360863f0c8a) (w 0x21bc2b3856d18ea 0x33c06a81e7018a 0x139c41a89251252 0x23b42e285971952)) (q (w 0x360e25b892c88f7 0x24ca6c2c6b31262 0x36144914d878b8a 0x35aa6c2c9391a56) (w 0x168449a8d8118c6 0x14ac49a4c639246 0x2c4c67a880f06d2 0x12c433c892f1002)))) (q (q (q (w 0x12bc631892d09ce 0x1ac449b8d8510de 0x24ec33486b31262 0x361c49c89230d4e) (w 0x24e449186b1126e 0x1a5634a84a69ad7 0x2fd26c0c1030626 0x178c5964bf58b22)) (q (w 0x35aa596c5910ca6 0x12526b5c9391a56 0x28dc29b46cb8d96 0x351c3d64d858cf2) (w 0x1a4c14a83aa9a8f 0xa4019824a9b13 0x11d40678b4a9b17 0x179c2f08a3e9b1b))) (q (q (w 0x24ec35389229b1f 0x19e43348d919a56 0x17943114d939272 0xddc51f4d958b2a) (w 0x9442da4d9786ea 0x165c0f3823484a3 0x283c22c8d269b33 0x122c067886f00d2)) (q (w 0x201c56a893909ce 0x366e69589389a4f 0xf8423d8d271165 0x19846b584891696) (w 0x201c52a8ad511da 0x1ac449b85c51b26 0x1acc49884e71266 0x24e44968d9b1246))))) (q (q (q (q (w 0x21bc0da8b9a88f7 0x2fc06980cf1126 0xfbc22c84049737 0x24d45968591158e) (w 0x2e6c24883e119ea 0x24ba693c9371276 0x1ddc23d8d2708ea 0x201c40489f115aa)) (q (w 0x17142738d931002 0x1ac435989371262 0x24cc6cd89230d4e 0x198432f892d11da) (w 0x21ba23dc9391ad6 0x318e49c8d8d18c6 0x79c5e48a6d1165 0x318c3c589e518b6))) (q (q (w 0x11ec49588370b8a 0x316449c89231266 0x100c68e868c98b3 0x6d46bf813d01ca) (w 0x24d4449886f0cb2 0x168405f80d3019e 0x1f0457e86cf0916 0x22cc0f38c5b0f72)) (q (w 0x2d2449b85c50b5a 0x199c49c892b106e 0x100e23a847b1266 0x24ac41b846f19e1) (w 0x4f2631c47b0a9e 0x6f46314cf1817e 0x136c49c84f11126 0x199c62c89310806)))) (q (q (q (w 0x32ca201c92308f6 0x29fc1888c598bba 0x89c49d4cb3872e 0x27c463184db1966) (w 0x19640f385670f72 0x24d445985c50aa2 0x169c2d085ad126e 0x12c443789310386)) (q (w 0x163c49c84030966 0x248c23d89330cce 0x1a146ad8bd6844f 0x194c49c86690bc6) (w 0x100e40789f1126a 0x11ec631c5a70ccd 0x1ee468280e29967 0x32cc49b85c50806))) (q (q (w 0x163c49c89350aa2 0x24bc23d89330cce 0x6f462e4403844e 0xd8c27388d31262) (w 0x295440386791792 0x22cc2e281e718b6 0x100c2cd85a3126e 0x24e449588370cd2)) (q (w 0x248c23d89330cce 0x29405684068807 0x22cc4ff8d0707c2 0x24dc499858f1272) (w 0x21bc65984b70b5a 0x40c251809309ce 0xc4c18882931262 0x29fc34e851f157a))))))) (q (q (q (q (q (q (w 0x2e6c201893b072e 0x20dc4918227125e 0x11ec33389391256 0x100e2d68666844f) (w 0x125a113cd9b044d 0x127c18949ff8cb2 0x32ce1cb8b9b8d3a 0x31741e581b91709)) (q (w 0xd8c49188d3059e 0x24ac41b8d2b1792 0x19e223dc47b1272 0x168c5794d078c8a) (w 0x234c679893a9a3b 0x2f241b186691246 0x2b5440386791a56 0x21bc4988d8d09ce))) (q (q (w 0x12fc26584c5125e 0x24e449588370b8a 0x11ec49b8227095e 0x2e146bd42279266) (w 0xc4a23dc1b90352 0x18ac53f4cf382ea 0x356e113892c9a4f 0x2b9e2e281e715cd)) (q (w 0xe5c53f857f0621 0x35ae07283148aff 0x28fa6adcd5b11d9 0x14da280c5070a02) (w 0x6241e446cb8d96 0x178c49b4d7b86d2 0x35fe2d185a9126a 0x24e42d48d87126d)))) (q (q (q (w 0x3676407852a9b27 0x1acc6cfcd2b1245 0x366c4914da19272 0x2b2c0c083ae9b37) (w 0x234c0da895d0276 0x34ac1b18bc91246 0x16b42658d5b1272 0x23b433d886f00d2)) (q (w 0x21bc55389391b22 0x2b2e4078d00875f 0x1941e48c231725 0x4f414c82ad053e) (w 0x31d405f8b1b07c6 0x1c7452a82f50ada 0x201c0da880f0e6e 0x19e44498801101a))) (q (q (w 0xc7416e84e706ca 0x24b42cb81e70b8a 0x24dc498893311da 0x24a454786b10d66) (w 0x132c4958835124a 0x19ec43783af1166 0x242432b89390cd2 0x29a46824b939ab6)) (q (w 0x178c2a885770f8e 0x24cc49a85c50406 0x163c2d385a1126e 0x242449c86571726) (w 0x2e4e1d788b31ab6 0x2044183816d1771 0x316c59087b913de 0x79c2e2865b0406))))) (q (q (q (q (w 0x24dc49a831d05ba 0x24cc2d385a111da 0x2e4c49d86a70cce 0x242449c88351252) (w 0x22cc43784cb1ab6 0x199a1d7cd9b075e 0x2e4e2d3886f8d46 0x7e42ee8c0f1021)) (q (w 0x2ee632b85890b0a 0x303e29585e318cd 0x316e28b84bb0955 0x1af2682cd0d060d) (w 0x199a6c8c0c3019a 0x319c3434d9b8d4a 0x1a24526853898cf 0x1d0c3cc8d56949b))) (q (q (w 0x2eb43a3881b1032 0x3bc32e84931262 0x19ec6ad8909075e 0x2d125d6c9390cd2) (w 0x29c623854d09a6 0x1034016806b014a 0x1314357846d080a 0x355e6868b2e988f)) (q (w 0x14e26cdc4c51b35 0x6746d1c4b709ce 0x369e3ad879a9b4b 0x2daa6d4c6af0ccd) (w 0xfbc2544b6b8b36 0x15e46d6c0e51b57 0x1cb44f789f1060e 0x24b42a880cf1686)))) (q (q (q (w 0x196c1d783251266 0x356c48482dd0406 0x27846c6892c9b5f 0xc1c498873b096a) (w 0x24bc1fb80ef188e 0x24e441b85a71b5e 0xebc19282250226 0xb74101865b0ade)) (q (w 0x2b9a6d7cd5b1212 0x33c4998b4313ce 0x24241d783251272 0x24b46d789371ab6) (w 0x164c49949e791da 0x34dc18349e793ce 0x23b407782dd1b1a 0x12fc498892d125e))) (q (q (w 0x80c4f384af098a 0x242419289390cb6 0x23b24f3c3af1ab6 0x356c4848d3785ba) (w 0x36c60c1810c9b5f 0x150c67f84a50022 0x24bc2d084bf07ea 0xebc6ad82250226)) (q (w 0x1ef26d9c9e7126a 0x27bc57e83071652 0x12cc0678b430e5a 0xc9449688ed1266) (w 0x19746d789e7126a 0x24241d78db301de 0x8a40944daf9ab6 0x7fc0fd89ea8453)))))) (q (q (q (q (q (w 0x24d42d08dae93d7 0x1a9c6a749e793ce 0xe140b889231276 0x27bc57e8b3706e2) (w 0x24241d789e71166 0x12cc4964d4f9ab6 0xebc07581690256 0x199a6d7cd5b1212)) (q (w 0x143439c4db38d66 0x16b433386a51276 0x24e425784b51262 0x205432e89e71166) (w 0x1bdc6d78b370e7a 0x356c48483af1a9e 0x5ac642892c9b6b 0x1bdc6d78db50256))) (q (q (w 0x24241d780eb1a9e 0x356c4848d371ab6 0x22cc6d084029a6f 0x34dc49784bb13ce) (w 0x122c23c86c08807 0x1be415889e10e4e 0x34ac1b181ed03be 0x139c39784b70246)) (q (w 0x24e441a8925019e 0x3ac03c807d13ce 0xebc2018931031e 0x24b44768d5b1212) (w 0x172c4b844039266 0x279c0714971855e 0x34de2d68db281c7 0x363c63fcc7f0791)))) (q (q (q (w 0x1ecc68a8a9b0312 0x19e4400880b101e 0x1ac449d89370b8a 0x12fc2d686670d4e) (w 0x24bc320864707c6 0x36346768c730922 0x20d4492892909ce 0x33c4f388b31272)) (q (w 0x6f41e94d4f875e 0x27dc5db4da18d66 0x1be40ec828d0cd2 0x4b439780931276) (w 0x35040c481a9153e 0x24ac41b83cb07a6 0xd8c46983af019e 0x2f246d0893109ce))) (q (q (w 0x22cc695892311da 0x24e4496829913ce 0x100c6a78932976f 0x2f246d08931125a) (w 0x24e4695892311da 0x183c63f44038532 0x201c09686790312 0x1e3c56a880f0da6)) (q (w 0x19a432b84030f0a 0x1a9c358893b126e 0x33c6ad8909176e 0x368449884e7075e) (w 0x34ac49188ed1792 0x12dc49c892d0532 0x23b45e48da11262 0xa644968d2b1246))))) (q (q (q (q (w 0xeba201c3af1272 0x34dc4984bb79b06 0x279c45984af176e 0x12ec0718db2976f) (w 0x1be44f08cf7125e 0x24b406484f1025a 0x36841e988930312 0x2edc1d789390d66)) (q (w 0x35fc633893698ff 0x22cc2c785a91b26 0x195c49c866913ce 0x199a69bcd5b1212) (w 0x24bc69b8d4f897e 0x35fe1b4893b175a 0xc0c0fc80e30499 0x2784676864f0c82))) (q (q (w 0x4b437b86f913de 0x350405288930192 0xda40c48d7f153e 0x24ac41b83cb07a6) (w 0xebc6ad89091272 0x2edc4f388b30806 0x303a071cc7f1262 0x161c49a8d7f8b22)) (q (w 0xa5414889330b8a 0x24e433486b1126e 0x1a9c49d83691a6e 0x364e256824c9b07) (w 0xb7406782531021 0x2a7456282229b5f 0x6140c08d93095a 0x24bc5e18d830126)))) (q (q (q (w 0x20dc1b48bad1a6e 0x24ec4f388b31256 0x308a5d6cd5b0d4e 0x368c54d82750b82) (w 0x1ebc0498679199a 0x1bec0d481b913ee 0x33c0968bc90df2 0x2eb41e4818911da)) (q (w 0x1ac449d89370cd2 0x24a427380e30d4e 0x24ac41b8835124a 0x2edc20183af1272) (w 0x38e4968c7f1262 0x2a7c1e686ed0d39 0x100e16982c10d4e 0xb1c469836311d9))) (q (q (w 0x279c45980e3106b 0x13146d940e39272 0x367a494c5ad124b 0x23b2071c93901c6) (w 0xf2c54f8d411792 0x34ac49186a70806 0x24e449588371276 0x29625d6c9e71166)) (q (w 0xf4c0d480930522 0x234c6a082c70796 0x20dc47683631792 0x248c071804d1256) (w 0x24e44f388b31a56 0x234e14c824c906f 0x93a52ccd871271 0x22cc6958923106a)))))))) (q (q (q (q (q (q (q (w 0xbd241ac93913ce 0x139c067867913fa 0x76447682dd125a 0x24c449b8a59106a) (w 0x34ac49186b30d62 0x1341d78d5b1212 0x24e45d6866901c6 0x279c45985ad106e)) (q (w 0x38c18f88ec81c7 0x38e6ad8909075e 0xb64578862b0d3d 0x80c3268576875f) (w 0x25c29d462b9606 0x61434d469f8136 0x2bb241ac5f70d32 0xe5c1e683cb19e6))) (q (q (w 0x26404d8624906f 0x167441a8aee93cf 0x29660d4809293fb 0x2962577c2cb1611) (w 0x79c2b64a598372 0x2ede0ef86c0975b 0x31fe13d82770aed 0x14e405081710d85)) (q (w 0x4e269bc2790a7a 0x4ea6c1c13d02ea 0xe6434d4d8781fe 0x1d7c1f34d938bfe) (w 0x3fc18b43e78d72 0xb045c280930d73 0x154c66f475f85a6 0x1e8c23b848c99bf)))) (q (q (q (w 0x192c2b24d9f8ac6 0x30417a4db5891a 0x19e26dbc1e705c6 0x8a41834db9968e) (w 0xa3414881d68453 0x36f632386849b77 0x161a3e9c89b0fa5 0xf0244dc2150b46)) (q (w 0xf0c3b943c186ca 0xc540c080931b12 0xa545ce8af30096 0x85418885a30b0e) (w 0xb240fb4dbf8666 0x92c12680070022 0xc5425083fd1476 0x2ec0a643fd8096))) (q (q (w 0x128621185b90682 0x356c25087750c09 0xff43338b831b7e 0x12c18a81810126) (w 0xc442c38295173a 0x12862d1821515e6 0x356e12380a70495 0x132c53a8b910279)) (q (w 0x128407d8063049a 0xa540c080931ab6 0x161c18a83110096 0x168c10a8b9d15e6) (w 0x22746c6888e8943 0x25425c8c89f10ca 0x33da6dfc9470d7e 0x11bc2074dc189e2))))) (q (q (q (q (w 0x101402d83ec9b87 0x14fc20d8093081a 0x11c22b82930a32 0x2fb42528589184e) (w 0xfb228cc3f50a86 0xc74485453f805a 0xc6c4584dc5864e 0x21c26e3cdc5116a)) (q (w 0x219a6e4c3270656 0x37266e488b50652 0x372e09b80290275 0x178c563852d0d09) (w 0x1ddc400880f0b22 0x108c2914dcd9012 0x150c61384a50202 0x144c34e4dcf87ea))) (q (q (w 0x374e0bd810e9ba3 0x16b46eac067049d 0x16b4034824e9baf 0x376e19188ea9bb3) (w 0x36cc48b84b71225 0x3776257886d1216 0x2e146efc1050625 0x378604789450ff2)) (q (w 0x4143ec84b10fed 0x36cc5c28bd30626 0x2d8a6f1c08f095e 0xc4c4a48947030a) (w 0x21c408284b70966 0x37866f08de30fd2 0x1144229853f0809 0x844049853f882a)))) (q (q (q (w 0x1242d6820d1bc2 0x11ca6f0c4af00c2 0x21c26f1cdb30d62 0x23f26f2c8ef063e) (w 0x379e18f88f9096e 0x17142738dcd0cf1 0x21fc44286570cd2 0x222444188871102)) (q (w 0x36cc3588de710f6 0x24c1098de50d4e 0x377425786670a7e 0x37a62d680491bc2) (w 0x21ec43f84b110f9 0x12dc25989a49bd7 0x266425a89969bdb 0x251a6f5cdeb1bda))) (q (q (w 0x36cc4a288710966 0x12926f7c4af1bd6 0x220c1fa85430306 0x139c2e286791b9a) (w 0x221444086570cd2 0x21ec444888710fe 0x1a9c6d986b11bce 0x199c6f78de91bca)) (q (w 0x16b46f08ddd095e 0x15442c885769bc3 0x19a46808a291bcf 0x21fc44288870bc6) (w 0x220c4408db30d62 0x199c438888910fa 0x375c1dd8de09bd3 0xa642d68247049e)))))) (q (q (q (q (q (w 0x20546a184969bc3 0x379c3e687c90f32 0x379a6a1c5050bc6 0x37c62f1880113e2) (w 0x18225b4c4e916d1 0x18e41498df38b6e 0xc7c4814df58c76 0x6240924df7923a)) (q (w 0xc4c36983d101ca 0x1afc490878f170a 0xca4067831f1b1a 0x268c4dc89af139a) (w 0x1a7235fc995120e 0x24c54f83d102f2 0x115c22a86989bf3 0x2a1c08287dc9bf7))) (q (q (w 0x36fc1948ddb041a 0x347c6fd80931bf2 0x199c26284bf0d7e 0x24a35fc0490b5a) (w 0x2db43ee8dfd9bbe 0xca46ed820d0422 0x4143f44dff8092 0x37fe1068dff150e)) (q (w 0x38063ee83290fd1 0x242a6edc3291bb5 0x24a701cddb1bca 0x380c10880491bfe) (w 0x23dc19489429bff 0x1a9c6ffcdff1c0b 0x93c03082471bae 0x241a703c5ad0532)))) (q (q (q (w 0x1ed2704c9530652 0x8341088b851bfa 0x3824483831f1242 0x375c35f8e07132a) (w 0x18402682470092 0x37842d68299049e 0x2e146fe46bf8c16 0x25f46a189849bfb)) (q (w 0x381e32980e50212 0xe2c705c35101c5 0x23dc70383131c1b 0x8546fe89811312) (w 0x1acc02481f90422 0x23dc18f89109c0f 0x1e143078aca9c1f 0x19a433d8d8d19f6))) (q (q (w 0x24c08385429c23 0x37c2083c0490446 0x246c709c6790ca6 0x41c48c82130b8a) (w 0x139c7088915097e 0x7e418f8913122e 0x19e270ace0f0cd2 0x84c2e289011be2)) (q (w 0x7e425f810711fe 0x37c647586570cd2 0x33ec3078617149d 0x195c6f888fb0a0a) (w 0x23e447e88eb09ce 0x19ec7038e0f1c2a 0x10126f8c6690d66 0x384423987d9097e))))) (q (q (q (q (w 0x1fe43fb83dd082e 0x16b46f887dd07be 0x1acc30580610092 0x379c5b086789be3) (w 0x194c5b0c5e30b8a 0x245c48d891909ce 0x2d8270bc6691226 0x23f448088ff09ce)) (q (w 0x385c18f865711f2 0xc7c47d4b618cd2 0x384448b4e17922a 0x2d8270cc31f1226) (w 0x386e0fc820d041e 0x23ec47f85c519f5 0x37c270ec8f911fa 0x93c1238dd71c36))) (q (q (w 0x37c635985ad0532 0x8341088dfd0fe9 0x2644482831f123e 0x38444be4e1f8092) (w 0xf42710c98112f2 0x8445c2809319e6 0x38543f54e238092 0x387418f8e211c46)) (q (w 0x199c26284bf1c36 0x91c6eb86691be2 0x16b414c824f00c2 0x91c6eb8e1f0cf6) (w 0x16b414c824f00c2 0x23ea35fc6bf1bc2 0x38a3f5c9470652 0x377c1cf8df199b2)))) (q (q (q (w 0x83410880931c02 0x1247018e051bbf 0xca44a84e1580c2 0x1afc70a8e1b920a) (w 0xa6412782471bae 0x1ac44cf46bf8b5a 0x278467b4e15928a 0x1d1c5268813023e)) (q (w 0x1954334850509ce 0x252435889b49c4b 0x8446fe80169c4f 0x240c18f891d041a) (w 0x38a602486b1131a 0x36342ee8acb0f09 0x19ec67d85bd0c6a 0x1ac44e54acb8cd2))) (q (q (w 0x4140494e2b8d4e 0x386c6ef8e029c5b 0x16b43308e290a7e 0x240a29fc0610092) (w 0x8546fa894f0652 0x24726efcdff1c06 0x24826ffc98d1c46 0x245c4898df91596)) (q (w 0x18e471182931c2e 0x12418f8dff13ba 0x241c3348cfa93bb 0x18e42de82931bf2) (w 0x23dc47d88fd0c76 0x387c4ee890311f2 0x131425f84011bbe 0x375c35f853f0cce))))))) (q (q (q (q (q (w 0x93c03082470092 0x14fe6f085ad0532 0x1afe33c8c531001 0x37d444486690a0a) (w 0x1fca4eec63b0b7a 0x21b41068a87020a 0x37e4438831b150f 0x21ac44384e713ba)) (q (w 0x18e4149809308ea 0x21ec43e88790092 0x16b433384bf0802 0x27765a4887f00c2) (w 0x1ac46efc3bb10e1 0x91c6eb89dd1beb 0x37842d68299049e 0x41c3f949dd8a7e))) (q (q (w 0x21e410a820f0426 0x37fe3298bf4820f 0x384e2e286691c25 0x222443f8e2389ce) (w 0xeec43886a70d66 0x21ec44381071106 0x7e46eb84bf1102 0xa641278061048e)) (q (w 0x14fc4ee88850b5a 0x19542d68de8820f 0x19e26f4c87d1112 0x139c35f4e2f9002) (w 0x220443d85c508ea 0x21fc33485051bd2 0x1a9c3598889110e 0x377c43e85ad0762)))) (q (q (q (w 0xa642d6824703f2 0x41c4ee88851bc2 0x14da083c6610a7e 0x27dc3d986790c2e) (w 0x361230bc8131032 0x185c68086150c1e 0x2a1a307c6690a0a 0x24c6fc88710646)) (q (w 0x185643c80491a3e 0x183a30bc32310d9 0x222444386bf89ce 0x21ec43f887d0c2a) (w 0x41c33384c5097e 0x378429f89dd110a 0x375c123824f00c2 0x1fc2083c2990b5a))) (q (q (w 0x14fe32a8c5314c6 0x18ea178c2f11695 0x14dc33c84590b7a 0x1d1a4eec7ab1002) (w 0x2bf4407868d05f6 0x88a531c6550a0a 0x351c29c4a87953a 0x93420086389a8f)) (q (w 0x5dc0498291052a 0x5de1e583d31786 0x10064ee82eb0a7d 0x139c334860f110a) (w 0x14144358881110e 0x21ec43f887d08ea 0x199c25784c5097e 0x221229fc2990b5a))))) (q (q (q (q (w 0x21f4273860f1bea 0x12bc26284bf10fe 0xfc4596888293bb 0x37bc2588bc399ea) (w 0x221443d867b0b5a 0x2f0c43e4d858a4e 0x1d143b58d850c1e 0xec4400833113e2)) (q (w 0x149c2738b5d0cf2 0x19a417b867b044a 0x16b429f887b13ba 0x377a198c8850b8a) (w 0x37d4198887f1b66 0x21ec29f85ad13ba 0x159a198c881110e 0x1a224eec5510b22))) (q (q (w 0x32ac5978bc38a12 0xd8c4354d858cae 0xd944324de1910e 0xda41be80e319fa) (w 0x1a1c65b887c9bd3 0x27744418de90e8e 0x2004403880f14aa 0x21ac3f985c50cf2)) (q (w 0x21a40f981f11102 0x1acc43f84e71bc2 0x195c0ec832310e2 0xcc443688870cd2) (w 0x32de2d6853f020e 0x2214358832310e1 0x14fc198886d196e 0x14fe2e289dc8663)))) (q (q (q (w 0xbc2198c33110f5 0x11d465bc7c10d9e 0x220443f887d0a7e 0x12bc26284bf10d6) (w 0xeec43886a70cce 0x222443d81d90b5a 0x21926f0c1070662 0x37a66fc83651a82)) (q (w 0x16b4353886b0f22 0x37be43c881f0532 0x9340338b6d0621 0x21c4191886d042a) (w 0x16b46f088831bde 0x222443c881f0532 0x13fc5c54de18662 0x37be1cb869d0626))) (q (q (w 0x37e40338a870ee9 0x37d62fd869a950f 0x19646f74e318732 0x38c44fe8a871106) (w 0x21f423a83bb10e2 0x1a8c33384af097e 0x16b43c98de1110a 0x21ec43c881f0532)) (q (w 0x2962543c3311112 0xe5c18883d10422 0x21f423a82f09bc3 0x131425f886b10fe) (w 0x16b43538667095e 0x2784198888910f6 0x2f1950e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,1080952980809744496),(19,130868728892618215167950853),(41,1188963496839159812),(42,1188972292932182020),(53,756688309946753156),(63,14942214005766452543494),(70,1080969475564830879),(81,130869171668525777130979336),(107,1703885825068828578298268649308164),(110,10470228117),(113,1523770),(118,14456936645532034035208933836733857796),(122,10256777031044749778962),(123,10256777044239291965458),(131,761198507180105777),(134,819742003801809042),(135,963857191877664914),(136,963870386419851410),(138,58492969240458362000006767995570003993),(161,8117405149934025408553),(187,2854841152344410864972332437111859161177858182),(208,1582186419313723367543556622385158),(210,1947304459941199242945950717706246),(213,8301962670360853979270),(215,8301962670360853946502),(228,9482567811772752035991),(232,124825206662251983023669283),(247,11419197076555677939049360733958707010131013451780),(250,4888600518604387772435273155412108),(254,1049406888602738713),(260,10847144907794660253730),(261,10847144912193109418018),(270,819750800968704162),(271,1035923583082487970),(272,1035927981531660455),(273,1035927981531652258),(275,837770141709582389),(276,3456996641631095966555654758990648349246537748),(296,562195986370959680856852267883732960378914),(297,11474127044566887727124),(351,8892258482369632387206),(353,8892258482369363951750),(376,58336906480518638170677272),(391,12752183431),(401,83567246254135),(410,8634058124478226317370),(412,510089633756239082487679156358),(444,420603628787006256175701531918310716899334),(445,93696104717478324525588505),(447,14093884494345543311407),(448,119687825596956837415600194),(452,2555776748051376657561661292544006),(457,1785062519713071088108513899126789),(471,5192928280801241000413630119157894),(480,12885336093),(494,887298196832829572),(495,109412279795844),(499,207996898736464502577602543620),(500,1459221259950268420),(502,13691822212),(504,21878194247),(505,21878325319),(507,126458200121478),(510,574469769796758934174005657745),(511,70427898882314430940627089),(512,862817446649778887583338889962538942594104279785690070100853526011928),(513,9408767325229861380230),(521,14942340130748496445506),(523,923326993851793540),(528,986377388634980484),(530,113810326306948),(535,12544182333624451440660),(537,2574687551660174171118380313574032810442844736482347188230),(545,995408229403304106),(559,1513262256791060496),(560,1513271052884082704),(569,1080987069898653840),(573,633887566915092320453106311302),(589,103370499912668569821437974),(592,127005875314844),(598,122060220317833),(616,124826276897697671475273754),(630,68173278027813),(633,117270379727546007473979420),(638,15772393628),(640,17614238573116594006839822204813836294),(647,12913288357382577635358),(648,1013430327178879174),(652,636377955837713107753572696279),(656,1008928926708973726),(657,1144037465621479582),(658,1144036915530088606),(661,14093884496544566927422),(671,13134644792563942072356),(673,127008090284182),(684,255045572327589054522597621764),(693,13134568224771864559652),(703,9445881511752878268599),(718,9445881516150924902576),(719,132506654728361),(730,124826092376219787239112746),(745,2271899778577775274351287710793772),(751,886400735609457011388431745094),(760,13503521126143666995246),(761,13503584176538450182190),(764,11437553315291949621270),(768,1144046262788374758),(769,1080995317913796782),(770,1144046262788374702),(771,1144046262788341934),(772,1144045712696983726),(775,314474553079750607391741894705),(778,42540468315372216215109654261218615320),(779,819738699427684376),(788,141303285129407),(789,59489240650539215899052608955766726697),(795,4259959604657253287365828269790380347353694270),(808,15938536383717355175986),(837,1720444884026638398),(838,103367511432038939215175702),(842,9482774990553374777494),(847,12986944728738331500553),(860,855784545655709849),(861,237708971168674583382570696710),(862,14499438098204019703812),(863,314474553079750605192651513905),(864,14647012050793696116740),(865,14610172612439680614406),(866,3791295481418417010246242785061254756015767572),(867,15089733908562725355524),(868,10293760624173689438274),(869,2393564522011669832017055712936006),(870,3481897),(871,3514709),(872,14351918195407746891782),(873,3547417),(874,23575750763100529028571140),(876,7221372223131307510987372326322180),(877,3350793),(879,126035018123768025208995866),(880,8117346601489669456017),(881,129661795582611912733114394),(882,14794640053176776130566),(883,15385134061506068627506),(884,15089787958356128956422),(885,15532708014095745040434),(886,1004400035360940166),(888,3252503),(890,3350807),(893,3449113),(895,3514649),(896,3121509),(897,3219739),(899,10662569380665836568582),(900,3481959),(901,128657491853396),(903,105561438249013),(905,3350823),(908,3449129),(909,2109509264084285687177835008262164),(910,3547433),(911,3219755),(912,9372026980363648295104),(917,3350833),(919,2535541386515820107624435880763400),(920,3449141),(923,3547445),(924,14093884498194169839678),(926,3449143),(929,3547447),(931,14093884496543493054526),(932,3219773),(933,3187007),(934,1582186424452580546205703156662278),(935,89070240825351),(941,3547457),(942,3187055),(943,510089633608678640147733094534),(944,1193500085842386948),(945,1891580571160510556),(948,3252551),(949,3285319),(951,14352044320389790793794),(952,277332120402588647808542720046),(953,1044931881915957393),(954,132502493905041),(955,3481969),(956,15053020595190753755202),(960,3285329),(963,842268249215500451),(964,6899875012220888047756),(966,118761684983831),(968,1148545463831879849),(970,240188780772717486579109855257),(972,3514711),(974,14499618272979467206722),(975,3252585),(976,126456052408487),(977,254428528097405331854512304655125540310407590812106756),(979,756693807639068712),(985,3514721),(986,1144003375592931454),(989,129207650459852),(990,103367511405016791560798230),(991,1607853794636169308),(994,693275741697817789794676277265),(996,3449191),(997,89070240825444),(1001,1053962173263609884),(1002,1035916984536039526),(1003,115457101795695841518247991),(1004,963859390498111574),(1006,89070240825396),(1012,864780198695960640),(1013,963875879145381913),(1016,15237560108916392214578),(1017,729666712316706840),(1018,89070240825468),(1019,1008895386771816544),(1020,89070240825428),(1021,12617996332616766644249),(1022,102815143026832),(1023,631422265417103577517823074438),(1025,13134617768217465888804),(1026,65893984305373307922112576),(1031,3383679),(1032,93696104730989123407880230),(1041,93696104730989123407880214),(1050,1153061708514517151),(1051,9445881515048862933126),(1054,756690502862282780),(1058,510089633756252594936701231238),(1060,62870636635070970534658181),(1079,140203907678424),(1082,140200283398314),(1099,842273747042033821),(1101,130857387352233),(1116,14647012061241271173124),(1129,1044928033423687729),(1145,986394433817075869),(1159,2548021),(1170,15571099841),(1171,837758600931737658),(1172,15101075625),(1183,8301827554674377588872),(1195,68009198575746049966743688),(1197,65894058146394448495747219),(1198,869299193298362528),(1200,510089633756279616533794332806),(1202,62266690297157462326059166),(1204,77077323026176458423263392),(1206,1148547663124029610),(1208,20771479616322655426023469252228661254),(1210,6494033130150792765585),(1255,6937351636592926365221033232228383),(1256,108203030288100962167349295),(1257,103366736637259346346434585),(1258,886458764565334368698143006761),(1259,71333670855769177309012108),(1260,11252865191024542220294),(1261,3416373),(1262,13134590746619634556964),(1263,2150158270771006118228631549427716),(1264,3416405),(1265,11843224074871466770452),(1266,3481957),(1267,13577312604388730216457),(1268,11400574283493642354724),(1269,12961311734122568021084135179107221508),(1270,2629913),(1271,3383607),(1272,3383655),(1273,2941285),(1274,33249445000048514215288873),(1275,3416445),(1276,7674638256168252833801),(1277,9445746397715199369361),(1278,633902378027486221661675831430),(1279,103366958029716727928602646),(1280,633902376736042983223358365830),(1281,117659959255191),(1282,72844274664906060540878993),(1283,3991994022093162792976291258330381132134219782),(1284,8707655931444088512657),(1285,7261870194180952373614738944606230),(1286,104466155298973),(1287,114362364010649),(1288,2793781),(1289,732894659137843769623208861704),(1290,2531609),(1291,999920078253711519),(1292,3449175),(1293,3137879),(1294,3712091991949047133647127209238610),(1295,3137847),(1296,14094388955229109305462),(1297,106390158035981836896362528),(1298,111225861386506744800010288),(1299,100065961246871),(1300,3137895),(1301,96717644530288697490612249),(1302,3137893),(1303,3137905),(1304,2576168112700828905865986225602601),(1305,3121521),(1306,2892117),(1307,3121505),(1308,11843246595068828188704),(1309,7896030713549163741318),(1310,1153061705091375255),(1311,2150158270771006118235229424582662),(1312,19607897928538539447156311339269521416),(1313,19607897943394122334570776875350802452),(1314,115457101795695840444506167),(1315,3023207),(1316,2548009),(1317,89767095790219430734381078),(1318,2576168112700238546999185020272672),(1319,2576168112700718175857000131002448),(1320,1157517470727667752),(1321,1013416029299327112),(1322,3449189),(1323,95668115996756),(1324,7600927848764735201414),(1325,2629941),(1326,797230050293841964),(1327,87971199107208),(1328,127558852731046),(1329,8376949639953934934641130309361719),(1330,1044953874094424196),(1331,8560081978304991658116),(1332,3416421),(1333,3023205),(1334,77378853383189980255592582),(1335,127557846032520),(1336,6896781864114308599321605406228500),(1337,7600882805620897611910),(1338,927846538478362758),(1339,869295345141883030),(1340,7600927858112328761478),(1341,3407558715987607596069618431606788),(1342,70125667260751747770007684),(1343,1153061708312879287),(1344,15975132598552018321428),(1345,100616656674966),(1346,106389051208817216625811481),(1348,8892375573760652378248),(1349,8892402627796626964589),(1350,7600900820019675529350),(1351,17181769881),(1352,11543257141),(1353,83567246221336),(1354,11400484201054459166740),(1355,62266690297153062937165958),(1356,106115422937238),(1357,106390084321065884673318929),(1358,1044931881915932808),(1359,9408767325230800699526),(1360,3137917),(1361,102266124640309),(1362,9445746396616225038496),(1363,17181253785),(1364,842273747377660054),(1365,62266727208663305782689926),(1366,7969961814378463568008),(1367,140200283398294),(1368,62266210636771150550663302),(1369,1144046262788399291),(1370,285857938220871420857732831932730469282040426294132742),(1371,102816619421846),(1372,12550619199),(1373,102815948365978),(1374,1153061707440644286),(1375,9408767324131020636294),(1376,102816619552941),(1377,765076263939606970228950638612),(1378,127008492937366),(1379,111225861386506744800010320),(1380,8560149534498828394632),(1381,2687555613022940628421755942397684413295403033),(1382,102816619421853),(1383,62266579616690819971547270),(1384,792728653582663789),(1385,15503909014),(1386,3449173),(1387,3121493),(1388,1076487866035806344),(1389,725165861937872960),(1390,62266579616690819971522694),(1391,1720444882952634419),(1392,139653010940059),(1393,11806208975238510813193),(1394,1582191373794443236556237485244420),(1395,881451091072486304541118472233),(1396,115457101755155197662519358),(1397,1040450275608289433),(1398,1076457628526428294),(1399,72846488418317241393905821),(1400,8892258491165993844870),(1401,1044962120432017577),(1402,3121463),(1403,69823067010598546839830662),(1404,121506639339669),(1405,106115422937242),(1406,3383639),(1407,732891636823294734149783724068),(1408,11437801045707047976967),(1409,93695551328666912121307177),(1410,118209782268057),(1411,93696104717478324525719593),(1412,8707786537483153735837),(1413,104465886945443),(1414,8707854109071897698437),(1415,9445818463005818880169),(1416,102761941677051505598177305),(1417,118210252169369),(1418,12282282047),(1419,7221379649562506678158901750562836),(1420,693275741587177865995402526740),(1421,6004128081140543686442366439596053),(1422,30830486412029406969200646),(1423,972895730301067417),(1424,267426182051991750787713015844),(1425,2793753),(1426,18777394181725372475888011872353550344),(1427,14610298737421724516418),(1428,127558851551271),(1429,127006345191593),(1430,13208440776058035019846),(1431,14462598659850004201478),(1432,1582186420220897410657437207363590),(1433,7600927850414807957638),(1434,869297543829512349),(1435,93694961032856553415655449),(1436,64684283618911595967692934),(1437,89466672332408328712167432),(1438,14899929238),(1439,12281241623),(1440,11363446581224343371796),(1441,93091014604861155041419284),(1442,633898146455031147736273125552),(1443,12544339963460102823956),(1444,1974497),(1445,102763306790159455309414420),(1446,140202833797318),(1447,70126220906306276112539801),(1448,108864805871769),(1449,15495701921663319408672),(1450,2535605757282980691381772666060804),(1451,93696104703966975753502742),(1452,6004063715209713412812215819730952),(1453,1144019866925113397),(1454,9372026980913404117184),(1455,2941225),(1456,4665508860988294876343451932475417),(1457,123709958054038),(1458,1144031965311123575),(1459,1144040761404145783),(1460,19608080564318390301161610422845153305),(1461,140203907670214),(1462,9408767324130752200838),(1463,104465886863513),(1464,103370499912668569821438034),(1465,3252489),(1466,7600927850414539522182),(1467,15503908887),(1468,15385471817183799189586),(1469,1044931881915957401),(1470,92362533871653),(1471,8560329701024448512169),(1472,1044953874766020677),(1473,9482774999350541476009),(1474,7600927858112060326022),(1475,767558489956262898957153607727),(1476,1044956624082018502),(1477,103368729025237493704482898),(1478,972870438983245974),(1479,995415928669397190),(1480,841863910001476736458978689052),(1481,17114734808),(1482,104465886994601),(1483,7600927853712872964230),(1484,1044953874764980293),(1485,9445881502955711479991),(1486,127558852665510),(1487,12544200349672563974164),(1488,107598235323379625314517013),(1489,972864941223780499),(1490,127008492945623),(1491,10957874945921974403120),(1492,8560262142083644588164),(1493,6383294111765882896529),(1494,107598382910851808959569961),(1495,121510733267131),(1496,93695551328666912121331753),(1497,130307162087642),(1498,94561557094437),(1499,982954919004746136508650536964),(1500,4706091016191851477434875226021941),(1501,7969714099905477402633),(1502,972865490711117847),(1503,1040453574210543766),(1504,1153045214162182304),(1505,115457101795695840645857311),(1506,2941211863021529687805143822876678),(1507,21103644603738431038246131263311314950),(1508,102265051390005),(1509,1080925486777180197),(1510,129205368479917),(1511,7600914342914527838352),(1512,1153061707172241598),(1513,118210252169375),(1514,111225344855152482161369129),(1515,118761685827679),(1516,945851479941281454246868205678),(1517,57733107761610763644657804),(1518,8818471513770368827526),(1519,104466155413667),(1520,115708966064848249896384116220079342927876),(1521,118210252169363),(1522,6494015113553259929733),(1523,2341928568337607267378997567676395118787252963673144369158),(1524,10293634499191645536262),(1525,3456776132010745021351053678364112711363723268),(1526,130857454854359),(1527,123314344747336099095494722),(1528,9408852893623184130208),(1529,108203214782563847118823462),(1530,108203546859990918712041510),(1531,9408924951217222058144),(1532,5192928275965058066076799050449030),(1533,1148548761762881719),(1534,68459947836782418670318325364685013012),(1535,140754602672223),(1536,56830785000684657929700614416927965209),(1537,11474879164398705238041),(1538,8523368657784785109128),(1539,14563639382),(1540,18777495616067495222860172620810403846),(1541,15973802150),(1542,2576168112700718162342902378414150),(1543,314473646385435442613838135344),(1544,2576168111187789829238609527824425),(1545,968379479846551575),(1546,15973802199),(1547,1053962173263904832),(1548,128657491853364),(1549,12544200349672429223955),(1550,119309897220160),(1551,732891937394475107832152924165),(1552,3122224120148755144278218918196238449356472324),(1553,21103644608692609047026881621257224198),(1554,17614096571487847502513096721686503430),(1555,9372026982013452738758),(1556,886400735277397602011667947561),(1557,9372026980913404108992),(1558,14093884491596093177915),(1559,14093884482798926413883),(1560,1035932928931324066),(1561,12544222866021097381913),(1562,76775054668777454925562039),(1563,13171484235866900856880),(1564,19608019702233996458672799008914849812),(1565,15385021453372368330777),(1566,17181761752),(1567,17181761751),(1568,963857191877664917),(1569,963870936712544405),(1570,107599010100150317097525289),(1571,8892375602349900890264),(1572,277330608654923736974124138512),(1573,13134568225872584024105),(1574,119688341966159519812812806),(1575,2941237),(1576,297081448611686526674397264015734929848123157362294788),(1577,8377209640306520406768162532155474),(1578,106114684551231),(1579,10330573028832560971783),(1580,108207679151342560238952546),(1581,1148541614467629206),(1582,77378853383189980524052614),(1583,693275741697817784297118154772),(1584,767561212105432901075004203030),(1585,17181843672),(1586,84629862177247794328444948),(1587,2576168112700828914875934930616368),(1588,6004182572265814688314935103266852),(1589,14093884494344469569567),(1590,111225861386506195044180016),(1591,63478101039934802937515626723245686817),(1592,118761685827607),(1593,12544222869320035377172),(1594,13134590746069945851940),(1595,63477776521381144031128456706700746784),(1596,85222352920708),(1597,14093884496544566927454),(1598,65305546110558776927524043133746167844),(1599,108203214755541699262816303),(1600,963859941059395735),(1601,569517102022847943322591494295),(1602,232759024658453856363122933785),(1603,1860053724232704050),(1604,1720444884832141391),(1605,14093884496544901898271),(1606,688333048816540419273290604562),(1607,12544213862120780636180),(1608,1531272257522393108),(1609,14094172729670101770343),(1610,106389641527148872540528717),(1611,102762716471831098466869268),(1612,1585320401054588960),(1613,8701985649526468428364768142950416),(1614,12544182333624384331796),(1615,1657386792259280944),(1616,7140240110045289796713630539186192),(1617,10330573028833030774791),(1618,106389051217826065685323808),(1619,89464347826477860678582277),(1620,13134568226422339739683),(1621,118479416146543790589607942),(1622,864785694038827049),(1623,487335862208548784560362413479118942576665),(1624,12752183319),(1625,9445881502955711504567),(1626,693273020434064475570141560849),(1627,883926970560689187241293455413),(1628,128657491853436),(1629,3300910478728064138229404720645039149384146961),(1630,732891939054749633958316810245),(1631,980472087565787576298069237766),(1632,254443782487278882599412736104065745586019662980874256),(1633,1657386792527921231),(1634,1747449437414326288),(1635,1531274456747122755),(1636,1585320401323098191),(1637,14020088513050473889869),(1638,14020088513050473832525),(1639,140200686051478),(1640,532376483693722668607133188230),(1641,115457101795695841719967806),(1642,115457101795695841316945967),(1643,12544200351321898524740),(1644,12885925947),(1645,1032473428561955796012945801221),(1646,1071984270166646947),(1647,2048768509300306193827614299308036),(1648,277332120402588647808542720049),(1649,89464606297072073175277604),(1650,12986944727638819987479),(1651,8707732492637753811089),(1652,6287839147908280022822314355892233),(1653,309521886043776930733535469588),(1654,102763306790157805840179220),(1655,15637200948),(1656,972865490711019541),(1657,104465886879903),(1658,628946084066479762274191597751),(1659,12544200349122673451028),(1660,1040450275608289427),(1661,628911323390328132887504396313),(1662,104466155282579),(1663,8560329690579020873890),(1664,14093884496544365551703),(1665,9445818439365110898848),(1666,65304613132084922887887386868919091204),(1667,1711436585126092892),(1668,2576168112700828914875934930878544),(1669,348491517758059148608822705953882949296262),(1670,14499438109751106387972),(1671,2941239),(1672,7010605016258240872572),(1673,92367298699289),(1674,71284232806784039183714656296160665620),(1675,32039855021073394857205826),(1676,93091014604860055328292869),(1677,487301631484059934702458299120096991297540),(1678,127006882062505),(1679,140754602549415),(1680,105565599539264),(1681,8322031675),(1682,3023169),(1683,77380661380309475306954929),(1684,65287639638496748743229572),(1685,12483272769),(1686,11474446838077810597950),(1687,693275741697817783197606526996),(1688,21103888037224352713623051952183386134),(1689,103064173001323283021479956),(1690,257522056795314166893839196185),(1691,65803925439721997258920861099498930182),(1692,250093207596888775321025060889),(1693,2810197),(1694,292182262422707962826025648148),(1695,2393564522011522253559766091800596),(1696,1153027618821611665),(1697,21103888037224352824488182123587747862),(1698,111527760786504077349240902),(1699,240188780772721990180549165076),(1700,844304426379994259533095682068),(1701,111225344864159682825420845),(1702,247610979993596671374374518788),(1703,17181769943),(1704,17181843609),(1705,6308143859172538758806029157777430),(1706,633902075796053851399440351440),(1707,1582191373794627758042918418432004),(1708,56830784658965454775324308222159282201),(1709,1044928033423917201),(1710,14093884494345342271579),(1711,761199607496974345),(1712,999917878962077719),(1713,2576170576490284032236265043787782),(1714,4259615215139179625607818890244983145778774022),(1715,59156690237917128825461407159549255721),(1716,972865490711019543),(1717,12282282007),(1718,96718751551107551981854752),(1719,103367511432038939215175750),(1720,2292184664665230442981362846007328),(1721,126458401448070),(1722,12581116359116990382112),(1723,63477898215840277688793395428265082942),(1724,7969961822626277163157),(1725,106114683756577),(1726,972865490711134353),(1727,314473646385435442063948103728),(1728,9482774990553374711961),(1729,972864940955304072),(1730,65139919988403118505392991128179048454),(1731,7969817686545936883848),(1732,9482702919763586662558),(1733,1044928033423794309),(1734,841837009224986258994436153369),(1735,21103786620220644551435978661649580038),(1736,118780098020886115820675078),(1737,1153061707843117231),(1738,111225344832621287737516073),(1739,21103644591356310488466182758950109190),(1740,732894659137843769623208861734),(1741,17114661089),(1742,15237582629114559127614),(1743,254428528097405331522144441145297219694344225702330372),(1744,123708011577501),(1745,106390084249006641368006681),(1746,106390084249006641368277017),(1747,2810177),(1748,132506722246872),(1749,118761685434439),(1750,118761684787223),(1751,2393534801777992111762635294539801),(1752,1004402782663532690),(1753,127558450086081),(1754,7221379650771543236786418746949652),(1755,93091014604860054724354067),(1756,940937193163728710173769506836),(1757,105015105847459),(1758,14093884494345342271571),(1759,1080987070234099776),(1760,102763306745121806009704468),(1761,8560302678877800636552),(1762,864791187838902313),(1763,864791195288018997),(1764,864783497632882741),(1765,972865490711134341),(1766,63307059467369319275949677232547176537),(1767,628946084066479762274191597721),(1768,1153061707440677054),(1769,963855542610223250),(1770,1044931881915941009),(1771,96768365985937),(1772,96768365985945),(1773,819738699427684377),(1774,8560108988902270304310),(1775,864774695164452888),(1776,5192928270221664150092049441595526),(1777,77682044172382557875740816),(1778,864774695634280503),(1779,108203214796077944535818278),(1780,2854842507657714951671881417954635164506562584),(1781,123159664853081),(1782,1008923970248548377),(1783,6937217986825127667559378966995026),(1784,12886425725),(1785,1144045712898310318),(1786,1153061708514181295),(1787,1080963973643706393),(1788,633902376736042983223358259334),(1789,17181958351),(1790,62266800977620253570891910),(1791,13208440776058035019814),(1792,7084279387717309505561),(1793,864791194214277145),(1794,113812338843673),(1795,349842344532222483215394007157062245425240),(1796,1144019866924556313),(1797,12483272757),(1798,869299743724904501),(1799,113811667755033),(1800,21104030014089764517791344246313590809),(1801,38388006967746293205270566),(1802,141294761050176),(1803,963870381587243033),(1804,304923243274240508928277121694265676013593),(1805,105561438232601),(1806,628941247698641079461441077273),(1807,477895938441896615735114276889),(1808,37222724830178390169892494251508768793),(1809,314474553079777633937912406054),(1810,2576175533993281633381657048719385),(1811,1157548257053507648),(1812,5213057164076921195570177889476633),(1813,141300197212272),(1814,62266432002193738349805702),(1815,1855551774141546588),(1816,1153061708514205871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x377a198c471159d 0x1022178c88705e2 0x1c056841907da 0x43c0e38d730a42) (w 0xf44250823f0306 0x3784188869d0626 0x217c18f891f072e 0xa6470d89051bf6)) (q (w 0x12fc26282f1020e 0x30ca543c5ad0cce 0x22a40ca84e91aea 0x141423a8667095e) (w 0xc7c48f8a6d139a 0x26b44c889a1136e 0x131470d890510be 0x377e2d68667097e))) (q (q (w 0x377a719cc3b0f25 0x38a543c2f1150e 0xda41c8830b05ca 0x241c12681f90d3a) (w 0x49427f8505009a 0x27bc57e86d30ff6 0x65461987850f1e 0x11d4077865d0192)) (q (w 0x23e447d88fd111e 0xbc414c831f1c06 0x199c25f84c5095e 0xd944754e358b5a) (w 0x38d671a8891150e 0x38c71bc38b0795 0xd7c1b2835511de 0x38ee27f8da49c73)))) (q (q (q (w 0xc4a71cc2991c71 0x22ac1c585051716 0x22541a88def01c6 0x1e14194865915fa) (w 0x2e4444788a5113e 0x2e2e33384af1c72 0x22725c8ce371c15 0x227a6f7c8f9069e)) (q (w 0x37bc23a88fb069e 0x25126f7c667097e 0x11d471cc8f90652 0x37bc0718e370fd6) (w 0x199c25f82991716 0xca45c889489717 0x38d42508b8b11fa 0x199c26282f10532))) (q (q (w 0x23ba5c5ca870b5a 0xd4441788f714da 0xeec5438b8b1723 0x38d657e868c9bdf) (w 0x24046d286590f56 0x1a7410a80e509fe 0x38241d083110626 0xca447c88fd1c4a)) (q (w 0x27fc4a643b98772 0x1a7410a80e509fe 0x27fe1d083110626 0x141456584590a6d) (w 0x2bf43d789ff12a6 0x363423a878515aa 0x36fc4a288ef09ce 0x38dc3f583b91292))))) (q (q (q (q (w 0xbc414c8def01c6 0x199c25f84c5095e 0x9321dcca870b5a 0x26024ffc0450092) (w 0x29e44ca897d1c4a 0x35041e583690722 0xf2c4bc8a789bdf 0x37be7018def1a82)) (q (w 0x389647e831f122d 0x38f6489831f11f1 0xd44483860f1205 0x2a7c0bb8e3d09ce) (w 0x27fc7078e171c4a 0x350414c83cb095e 0xee46f780e31c06 0x131425f8a871716))) (q (q (w 0x27fc1788667095e 0x5a0bbc5ad0532 0x378a1dcc7e90d62 0x16b4205840500ce) (w 0xf2414b8a58950f 0xfd43098bd8852f 0x1904325891b0ace 0x2b5452a8ced0a7e)) (q (w 0x19e44008807101e 0x384448a89190b8a 0xc7c06789210cd2 0x29925c5c4e7096e) (w 0x24041fa8589047e 0x19e44038a550a7e 0x183c70b88ff0b8a 0x139c5c589070cd2)))) (q (q (q (w 0x7642d68e3d096e 0x1acc71286a7020e 0x5dc70186b11bee 0xc7c4904b8b85e2) (w 0x386470b4bd9920e 0x377448f8b8b097e 0x1acc6ed85ad063e 0x1a9c5ec86b11bee)) (q (w 0x378e17881771c06 0x12fc71e86bf1c2d 0x378c4828b8b095e 0x1ac46fb86b31c4a) (w 0x5dc70186a717b2 0x124c70e46bf85e2 0xd8c4684b8b8cd2 0xbc46f1c31f123e))) (q (q (w 0x37be08386bf03e6 0x12fc5b083f50815 0x37bc4828b8b1c2e 0xdc030824d03f2) (w 0x1acc6fb8bd90d7e 0x16b470186a70d62 0x5dc17881070532 0x20044f88b2c8d7f)) (q (w 0x171467a86791202 0x23ec1f884bf11fe 0x1dac25b84e70c1e 0xcbc359874511fa) (w 0xbdc2d6822511de 0x19a433d88f90c16 0xeec477432f8776 0xcbc48386a70e8b)))))) (q (q (q (q (q (w 0x1ac43a2432f920a 0x1b52197c32f1206 0x494248809907ca 0x203440386d315aa) (w 0x235419888948e8b 0xcc635b8d210c6a 0x1c94358896b0f39 0x173c1b282b30662)) (q (w 0x1d1433c85bd0ba2 0x129c25280e508a6 0xa6427f85030a12 0x12dc334867b019e) (w 0xcc625f8e2709ce 0x36e439285cf0f39 0x27844fb82b308ee 0xbac1b187f1190e))) (q (q (w 0xcc46d187ab0f5a 0x33c2ee827b0bd2 0x389c27384b70cd2 0xace2a886530652) (w 0x8fc2be89f117f9 0x129418883ef03f2 0x1a1434384ff06d2 0x27fc1128c890566)) (q (w 0x19a406785ad0532 0x385471384e7096e 0x12fc2a886530652 0x8fc6b581248567) (w 0x203c3698bfd009a 0x16b425f82b31036 0x389c27384b7019e 0x26aa092c3291c2a)))) (q (q (q (w 0x368a159c9470d62 0xacc2828d8d146a 0x385471384b7024a 0x34ec34641258652) (w 0x12dc2828d8d0663 0x18d41e4894e8e8b 0x17741b485bd08b2 0x1a1439c86790a6e)) (q (w 0x2b5440788070f5e 0x1de23b5c6690f0a 0x17a415b8a358e56 0x194c644868504f6) (w 0x14dc2e18c48856f 0x27dc3d986791992 0xf8c15b88131032 0x1dac6638c730922))) (q (q (w 0x194c27386690532 0x170c51a82b8856f 0x204c4fb867906c6 0x1a1c13c83868ed7) (w 0x1c8c3ce874b0bd2 0xd441b182b90e4a 0x331c24883e30ed6 0x139c25b8669019e)) (q (w 0x321c51a43878ca6 0x170c2e782eb0572 0x2b5440386790ba2 0x113428183870f0a) (w 0x6240c7809d056e 0x16b41128653024a 0x12dc33480cf05ee 0xca470a8e2709ce))))) (q (q (q (q (w 0x270c358894c824b 0x252c35889bc856f 0x1abc359894e8573 0xfec56582b2870f) (w 0x389c25b8d1d07ea 0x8541268e15070e 0x2e5c4a743fb8b5a 0x9345ce806707f6)) (q (w 0xfee2d689ff042a 0xfec15b81250571 0xcbc19483870532 0x254c351894e824b) (w 0x1ac44e442b99c56 0xae409283fb92a2 0x38a092c32f0652 0x2054680867515f6))) (q (q (w 0x26b4282868d1432 0x39425b81090176 0x1f1c53489dc8e97 0x26fc4738de70b92) (w 0x74c3a587f503e6 0x764188831303f2 0x26fa3a5c5e30ca6 0x205c0fc87091bce)) (q (w 0x38c0338c2d049a 0x1d2c1b4838b170a 0x16b44ff86530bc6 0x19c5cb476b9322) (w 0x2b2e10a8a35849a 0x26444db876b138a 0x26842d689ff0d66 0xc4c1b48ae88ed7)))) (q (q (q (w 0x350c3e480e5102a 0x2e2e2f186551bce 0x27323b5c76b1c35 0xca43b589510d4e) (w 0x279429f89c08ed7 0x36e25cbc1d90f16 0x27042e2853f0e02 0x12dc06781d9172e)) (q (w 0x2b2c4e34b9789ce 0x268c4ca89b9172e 0x1acc35385ad13fe 0x7cc1b188e2972f) (w 0x8544d481090faa 0xe2c188831303a6 0x12dc708835101c6 0x25e4565899c973b))) (q (q (w 0x26ca5fec5ad13fe 0x2ff45ce89811596 0x2e5c35985ad13fe 0x29641e44acb8532) (w 0x13c470989b0973b 0x7e41088b9d1142 0x26044cc8e0d0622 0x228a643c5ad13fe)) (q (w 0x331e44e84e71c26 0x29bc25784bf1c41 0x8441b28cc7173a 0x27fc18881f9047e) (w 0x383414c8c870b5a 0x1dac3598b971596 0x2b2e1978299024a 0x2b3c5cbc1f90ee5))))))) (q (q (q (q (q (q (w 0x27c444a88d51bce 0x14fc3dc836506c6 0x321e4ff86530bc6 0x28ec14a80671c59) (w 0x161c12683150622 0x321c4a682150a32 0x13144a5835101c6 0x16b44ff867b0d6e)) (q (w 0x201c6dc4c878c16 0x14fc3e08a550d9e 0x25344a58cc78b8a 0x38c1d08311042a) (w 0x252425b84e706a2 0x33c64389530d4a 0x1dac5658e05128a 0xa641978329024a))) (q (q (w 0x5dc178810703b2 0x7e450e41078d7e 0x19642828b8b0bc6 0x10fc1f6412588ea) (w 0x1a3408c8cf682ef 0x1eac3d68afd13c2 0x26c36a41198a72 0x12d4273811885e3)) (q (w 0x46c1988b4a8233 0x46623a8119023e 0x30ba08dca6b0acd 0x11d45b4411f86fa) (w 0xcc62828118865f 0x183468046bf8caa 0x1ebc40a86790a6e 0x139c2828669100e)))) (q (q (q (w 0x17146bf460d8962 0x13a46a34acb8cd2 0xdc0bb4197832e 0x375c1fb84090c76) (w 0x37e44fe806708e2 0x199c25f8e3105aa 0x21aa5b4c5ad0d46 0x2da44388b8b9526)) (q (w 0xc4a617c81f10f2 0xb5c1618b6d147a 0x16b45bf8666947b 0xc8c6f48de496ff) (w 0x207c3c88b7f10da 0x16b4443886b10f2 0x93c03086148647 0x27740ec82471bae))) (q (q (w 0x22042e283231106 0x21c2191c5ad110e 0x32dc191835b0806 0x12fc43e888708ea) (w 0x207c2d68667095e 0x2214435887b10f2 0x2a4c4384323985e 0x21ac19186a70c2b)) (q (w 0x221c3348a628647 0x2224293887b1bd6 0x1a1a3c8c87d0646 0x298e32983750bde) (w 0x21aa617c3f51a39 0x11d42004c8786b6 0x12bc25f887d0a0a 0x21c416a86b10cce))))) (q (q (q (q (w 0x16b433484e7190e 0x21ac44083231112 0x1292200c88710f6 0x28861fa8bed1442) (w 0x288444185911449 0x203c3c88777097e 0x171433c88011012 0x21ec44384e70cd2)) (q (w 0x41c2d6886d0cae 0x221444083231112 0x28cc33c47918802 0x28962e284e70c3a) (w 0x21ec2c885e3110e 0x141423a8a1c9467 0x177443e8deb0caa 0x854579858707ea))) (q (q (w 0x149c2d68a331106 0x287643d88851102 0x1e4450e8669110d 0x41c19188890802) (w 0x13146d986148647 0x16b4435832310fe 0x23fc194894a8647 0x27c40fc8de68803)) (q (w 0x18741b487e30622 0x178c2e285911596 0xca41c347918ca6 0x386c20087911206) (w 0x2d242628db30cce 0x29b44504a1d8b5a 0x1fc43c28cf709e2 0x12fc4d2847505d6)))) (q (q (q (w 0x213c2d68e270cce 0xca44a480cf1302 0x26dc32985510f22 0x24c0bd8afa85d7) (w 0xc441088b9d05a6 0x26c2519c38b0626 0x287447e899905d6 0x380a175c323020e)) (q (w 0xc8c2d68e25124a 0x28761a889b6924b 0x12844a48a3301c6 0x213c4c089b30652) (w 0x6046c4484f91fa 0x8542c38311062a 0x2404194894c996f 0xfb40338dc29a77))) (q (q (w 0x28ec20d8093000e 0x12c1ce86050302 0x32dc2c38311062a 0x34ec28c82151a3a) (w 0x13146d986671c0a 0x16b4175884f1692 0xbae492867b0646 0x223a427c9ff1469)) (q (w 0x2e441aa8a3586a2 0x19ec1d883231bbe 0xd4470e89029723 0x26726a1c5270cf6) (w 0x38e26a3c99b0f22 0x386c3f586550662 0x2ee05d8dd28663 0x2bee1c5831315f6)))))) (q (q (q (q (q (w 0x12fc1988b9101c6 0xc8c2d68667095e 0x1dac6eb4b9185d6 0x1ac448289c91c3e) (w 0x116402684089ad7 0xb4c6eb4d7f87c2 0x27244e280930e96 0x84410a80491322)) (q (w 0x228a3a5c38b0622 0x26145198d8986ca 0xe2c188804911fe 0x374e1b288a49b87) (w 0x12448089891466 0x377e1c58311042a 0x26345198365114d 0x370c6ef87911206))) (q (q (w 0x1d2c1c583110092 0x9045378bce9b87 0x266a120c21105a6 0x2ff470a8bcf8f22) (w 0x2f4c1208dc31342 0xc8c0838afb097e 0x1ac42d683b105d6 0x38c1c583111722)) (q (w 0xc4410a8d468483 0x2f3c5fe4afb9342 0x38544d08afb0786 0xd4c4674afb8762) (w 0xd344734bcf86a2 0x2ff61638bcf120a 0x1dae482876b1391 0x18412781f3179e)))) (q (q (q (w 0x12fc5434d478b5a 0x35ac3b58246950f 0x2f3c3b5c6b10b5a 0x2a1a6b5c6b11a8e) (w 0x1f641ef841707ba 0x375c1068e291c0e 0x1dac2d689ff048e 0x374038815e950f)) (q (w 0x2b8429180bd09a6 0xc4c2538083078a 0x29bc53e81091bfa 0x16b411f8d43097e) (w 0x7c435885270cf6 0x25f40848424847f 0x8fa427c84f062a 0x2a1c0f8884f0422))) (q (q (w 0x351c3b586bf1ad6 0x2bec25b8bfd13fe 0x41c2d686b10482 0x8fe5c882eb0646) (w 0x2ea2120ccd91c35 0x148c03384710832 0x129c189839f0126 0x2aac188476b9552)) (q (w 0x380454e820d00ce 0x38143b581090216 0xe7c5e9476b93fe 0x103c2388093109f) (w 0x93c12680370422 0x1fac25f876b00c2 0x38c70d86bf0d6e 0x149c33d84b70482))))) (q (q (q (q (w 0x9062d689ff1c0a 0x1adc3f5884f0585 0x3814293867b0d7e 0x20ec6908e39096e) (w 0x38e41208e1b0652 0xc8c1758b91047e 0x12dc24983308ed7 0xc8c175823f1c72)) (q (w 0x42c0c284a68663 0x12fc5ae82c317a6 0x1dac41783310fd6 0x8fc7028e390482) (w 0x19ec19185ad1722 0x2b2a11fc2eb0a4e 0x28844808b6105f2 0x171433c8801101e))) (q (q (w 0x241435884e71bee 0x12fc33388ff1c7a 0xbac29381070b5a 0x23ac32b83231c06) (w 0x12d435f4241847e 0x385c47c890505f3 0xc8c11f82eb0482 0x38f417c891e8483)) (q (w 0xbbc6634331863e 0x1904510891b0ed7 0x201c4078ad519da 0x37dc2e286791002) (w 0x247c35880cf09ce 0x12fc33389191c7a 0xc7c6ee8331122a 0x8fc6ed8e030482)))) (q (q (q (w 0x8fe19185ad05d6 0xe2c4db8bd30e95 0x1ac44d0891f1252 0x16b425f86671c36) (w 0x38cc4544241863e 0x39451985050d1a 0xc4c42f8991135a 0xbae2938ded0716)) (q (w 0x386a198c9e11621 0x904323863d05d6 0x8fc334867501c6 0x19a448f42418646) (w 0x24a44db42eb847e 0x2684120874b92a2 0xc8c194831f05d6 0x19a4482823f0cd2))) (q (q (w 0x197408c423f847e 0x2ffa120c90511d6 0x378c4178241153e 0xf2a175ce0f058e) (w 0x383c17589ff153e 0x12fc70b84af124a 0x380c71e86a70cce 0xc8c11f8bd90b5a)) (q (w 0x28041b2889085d7 0x19e23f5c31f123e 0xb94337830b15ea 0x1a741b4839101c6) (w 0x171432e80ef09fe 0x23ac47f824109ce 0x37dc0fc87eb120a 0x19c1698b69049a)))))))) (q (q (q (q (q (q (q (w 0x385c1758081010a 0x199c71e84af097e 0x383c5ec89250d4e 0x8fc19185ad1c06) (w 0x46432c89008483 0x1a7418884ff042a 0xbae25b86a7072e 0xd0a3f5c3a11a55)) (q (w 0x84405d86030b72 0xd0e1888313042a 0x13fc24986a11a56 0x202c3d98da50482) (w 0x249612083230fd6 0x19bc350834301c5 0x27fe2e288fe8687 0x13fc08c4a018cf2))) (q (q (w 0x280431e83430233 0xbac47787eb124a 0x139c11f89070926 0xc8c12088f9096e) (w 0x2de43d642eb9206 0x13fc2518da50816 0x18721a1c4b709ce 0xfbc2ee857d148e)) (q (w 0x191c1a184a50d42 0x38ec35043438c7a 0x289440585dd0f66 0x24c03383430cf2) (w 0xc4418981f90422 0x15442c887eb17a6 0x17145c188ef1a76 0x12fc33388ff0d4e)))) (q (q (q (w 0x16b427382eb11f6 0x23dc4178323020e 0x90447c823f120e 0x196408c41079206) (w 0x2dfc3f58d3b0d3a 0x23bc25f8a3d11f6 0x41c3518b690cce 0x23e46cd88fd096e)) (q (w 0x20bc47b8905120e 0x90411f83230b5a 0x180c2388408820f 0x1c20c842307da) (w 0xfdc087852100ce 0x347c10a81830126 0xc3c18883130d36 0xe8469041199bf6))) (q (q (w 0x1a72175c329072e 0x386a08cc5ad0232 0x4641cb83a11a42 0xc8c08383290482) (w 0xcf21a1c4bf0a4e 0x15f618980bb8176 0x2544175835101c6 0xca412083430d4e)) (q (w 0xbae25f8323020e 0x28cc1a1c3651155 0x218c4ca835101c6 0xbac3f5ce09139a) (w 0x9040838323047e 0x12dc273876a85d7 0x386c2008d3b019e 0x1fac3538b831c72))))) (q (q (q (q (w 0x16b417586670572 0x41c1918329047e 0x1a9c4a442eb8482 0x24a44dc44019b36) (w 0x12fc08c476b9c12 0x10044a48667072e 0xca4175876b1b36 0x8fc19185ad020e)) (q (w 0x7cc12741078482 0x8fe16480590233 0x90610883a70621 0xbae02380490629) (w 0x2962191cd450c35 0x10061e983cb0732 0x15d23b5c3a10d35 0x19a434247eb93e6))) (q (q (w 0x380c30b8870924b 0xc540c08310947b 0x29be0088b38948f 0x231447f831d1231) (w 0xc7c19588b0950f 0x23ac19288ae9553 0xb0452c4aab9552 0x2462160c3cb079a)) (q (w 0x41c5554af58b8a 0x1641274afb8226 0x7ac2e489dc9673 0x2da6089810696c3) (w 0x1ee446582ef0a7d 0x2c5429542ef8656 0x379c0fc88cb0cd2 0xcac17789f1101e)))) (q (q (q (w 0xcac46285e30ca6 0x2de625f8cf485df 0x232c45f82f91182 0xcac17788c70b42) (w 0xbbe293860b0cf6 0x2404709822b0f21 0x19a42738e1d19ea 0x182c33d890511fe)) (q (w 0x2da417788af0a4e 0x8ac7094b7f95f6 0x23fc482879109ce 0xbbc4578b7f19de) (w 0xbbc47c8b6915f6 0x2412115cb6915f6 0x12fc47c88fb0d7e 0x2da4177822b095e))) (q (q (w 0xe74188422b95f6 0x2f4c04942ef8422 0xbac51d46bf970a 0x2d845358ac69477) (w 0x77c6cf4a6b8b92 0x1f2440a8c2c95f7 0x2dfe2e2867896d3 0x345a5c8c9f70cf1)) (q (w 0x2f925d4c5050a06 0xe2c1884be583e6 0xb4e1698dd497fb 0x101a5ffc5051909) (w 0x532663c4a3093e 0xcf4058844502aa 0xdc015825f04ca 0x13f267ac06f000e)))))) (q (q (q (q (q (w 0x11bc2a685450376 0x1d541df44fd8c06 0x34861ad89cc9a2f 0xd0c4e64d3b92a6) (w 0x218c4ca8d3b1466 0x89c1a889cc8687 0x3bc69942278686 0xd0e25b80cf1b1a)) (q (w 0x7643698c65049d 0x1cd46dc82f50f1e 0xae468a85c51016 0x26bc25f89c10cce) (w 0xd8c47482c70686 0x41c2d689cd09ce 0xb7425b80cf0226 0x34ec1d882271242))) (q (q (w 0x171431e87628687 0xbd44e08daf0e62 0xb4c12681d903f2 0xae41b48a7900ce) (w 0x23a416383d30792 0x139c1a8836301c6 0x33c08981070b5a 0x248416e8863132a)) (q (w 0x62469d83b1044e 0x1ed2113c9cd0686 0xd0e4ca80150026 0x34ba632c5a91b51) (w 0x4e2699c0ef096a 0x1a409e840d0392 0x350e12d83408393 0x199a6a2cd830221)))) (q (q (q (w 0x1c7411a4d478b52 0x149626985249ad7 0xeb26c1c2570675 0x89c4dc4d9f851a) (w 0x36be3a186509b53 0x94c1834dc3966e 0x8d2129c2dd019e 0x177a6ebc5950556)) (q (w 0x177e3b6877907e2 0x177a6edc1d5043d 0x177e23b84790d8e 0xd0a49fc071127d) (w 0x1ed21a1c9950016 0x58c0ae80750292 0xfde02583f69bbb 0xcd26b9c04b1ae5))) (q (q (w 0xe1c71343359256 0x1ff604187fc9bbf 0x1342691c34b1a45 0x1aac71844d18ce6) (w 0x2f961648be48d57 0x2d0a4abc1c512ad 0x169c6234b43863a 0x363625b8d8c988f)) (q (w 0x33ca577c5d715dd 0xa7c6ca4cf38752 0x29be0078a6e9b2b 0x2baa6dbc32b1b6d) (w 0xbac5394de38982 0x29ee4128a7a94e7 0xf9a1d7c62d075d 0x165457343e787aa))))) (q (q (q (q (w 0x2ea62268ba895cf 0x308a129c31f04a5 0x19546064c23889a 0x2fe65e08bf8981b) (w 0x28c25e3c44d178d 0x3541c94a318ca6 0x3b601f80ec8727 0x18aa698c6571a61)) (q (w 0x19746ac462b8cb6 0x27ae02089ea9ab3 0x290a280c44d0a01 0x11246044a43863e) (w 0x363e2278d8e9813 0x452197c4b7065d 0x1ad468541158962 0x18b63168d268d6b))) (q (q (w 0x37e2685cc991a6d 0xc945f54d279bf6 0x346e3258d1a97d7 0x1b12114c3250451) (w 0x12e428c46c5889a 0x14666448be68973 0x2ea2219c5050865 0x19741974ba987ae)) (q (w 0x1ad622b86b4865f 0x346a5f3c6531b99 0x32443624d1b87b2 0x49625881248d8b) (w 0x2ad227ec08509f9 0x52c26c4ab58892 0x31962648c649923 0x32e269bc14b02c1)))) (q (q (q (w 0x15e26e6c5d70baa 0x196c1018b43189e 0x195c6304c4f8aa2 0x37963a187c298c3) (w 0x1e1a627c593189d 0x2b7c581478783e2 0x1f243a188151bd3 0x80c2c985790f9e)) (q (w 0x1a726f5c5510cae 0x1c1c0d14ded86d2 0x1c1e0b381ff0347 0xf2a6f7c07104dd) (w 0x52c19e4df98d62 0x380612b826a9bfb 0x380e16786b107a5 0x29c2702c2d507a5))) (q (q (w 0x27dc6dc4e0793c2 0x106c3dd4db993c2 0x1ac416c83d28f77 0x383626486669c13) (w 0x383e0cd80510255 0x384634482830d09 0xf2270bc07504e5 0x386653c814715e2)) (q (w 0xd4e4688353123d 0x242453c8e190679 0x3824419891106a6 0x2bc46fc43539c06) (w 0xd4c41989110352 0x24241a8891e9bf3 0x6e44198df914f2 0xd4e475891106a6))))))) (q (q (q (q (q (q (w 0xcfa484c5e3186d 0xe4419d4df9871a 0x3826386820a9c07 0x3866156829f1845) (w 0x336a70dc0c31835 0x33c2454cdb819a 0x346457d82f49c3b 0x52c55d4afb819e)) (q (w 0x254c35289489577 0x85c4ba83389c3f 0x15b219cc1d303aa 0x21141d64e218b8a) (w 0xb746f28b029c4b 0x23242c888c69bcb 0x165c4e14e27918a 0x16544de4e298b26))) (q (q (w 0x389e7138e291376 0x251a712c2871c49 0x14ac4804e2986b6 0x175c0fa4e2d9206) (w 0x38a447d41f584de 0x5f40494e31935a 0x7c44ba83411b76 0x16ea719c259001e)) (q (w 0xeb46dd829504d2 0x2afc1a0817d159e 0x1dc038801514f2 0x38e612c800f1576) (w 0x2cda5c5c19d1715 0x38f64858e3b85ba 0x23f471fc35b1291 0xefa721c9b71c83)))) (q (q (q (w 0x19a43a34b8b9716 0xafc71981f49c8b 0x5f471c800f1576 0x38ce12c833b0682) (w 0x247c4df8b211389 0x2c844804e479196 0xd6c47f88eb115e 0xaac4574e499c8e)) (q (w 0xaac4e44e4b9206 0x3924725835b1196 0x3936334852a9c93 0x103c20385a107ed) (w 0x233456588c69c9f 0x240a728c8c51192 0x2d0c48d4e5386b6 0x391a72ac9bb1202))) (q (q (w 0x391e4a889c90556 0x252c4858de515cd 0x39664a68e5791de 0x27145748a2d1895) (w 0x26dc48289c9137e 0x396e1ad88b4945b 0x252a72ec8af1196 0x204c1558a690a7e)) (q (w 0x397e334852b181e 0x397c4a9835b120d 0x23245e589029cbf 0x16f40ec85669797) (w 0x2ac2730c26f04d6 0x2ac600787890592 0x2f7a3c3c20f0f0d 0x136c0b14e399c72))))) (q (q (q (q (w 0x398e5a18679017e 0x1b1a732c9db13ee 0x1dbc6624e67818a 0x8f422c89f8998b) (w 0x9ac2de81d90c4a 0x7e40eb49f984de 0x29245d84e69846a 0x31bc1df4e6b95fe)) (q (w 0x3012637c7550fce 0xa243024c05897e 0x1e363c686889cdb 0xfb420784cb1475) (w 0x447128e6d0836 0x96419d800f0012 0x221c69c89b69cdf 0x39c648f88cb1b36))) (q (q (w 0x39ce2468a111685 0x26dc05f83e10962 0x132c4fd81351c9e 0x1a5c48f8a031ce2) (w 0xd0473788750d26 0x29c05784750676 0xb6c4d680830156 0x161c2c4828907ea)) (q (w 0x9bc42281d30b42 0x241400789bf1342 0x96413881f11196 0xda473549fb9c72) (w 0x39d643a833b123e 0x271414c82890c0e 0xc9c1b98e6a9cef 0x12ec27c85469cf3)))) (q (q (q (w 0x2f1c61189ad136e 0x2540578015084e 0xcec56785bb14ea 0x1a2c100867109fe) (w 0x27c44078de70a56 0x194c2f1896f10ba 0x39d44e68e79123e 0x232c4228951064e)) (q (w 0x2aec4df890503e2 0x7641378299001e 0x151e71c825904e2 0x14d42658b1b14e1) (w 0x136c27c89b71716 0xc9c1df8189088a 0x5258dc459120a 0xf8458d4e7b8b76))) (q (q (w 0x1ee43f185690c46 0x1c5439687510f0a 0x15442cb89a10a8e 0xc9c73a89cd0bc6) (w 0x7c4465884512a2 0x9bc14c89bf120a 0x38e41388e7b03b2 0x151e0078abb04b2)) (q (w 0x2cb463d83ef17ad 0x151a58dc9f1101e 0x273473c891f162a 0x27ec4e28e771cea) (w 0x24144658951064e 0xa6442289bf1392 0x9bc0ec81d303e2 0x3c12c8e3904e2)))))) (q (q (q (q (q (w 0x27ee1b48bde8a8f 0x7e410c8811123d 0x159c4e2863f03ae 0x1c5c4f78a691896) (w 0x27ec73481e70e2a 0x165c12c81e7064e 0x193431f830297af 0x11d407784989cd3)) (q (w 0x27245eb89049cef 0x2f5e4a88299137e 0xd0273cc44102bd 0x2f5c4658ab1028e) (w 0x151c2de884504ce 0x2f5e00782591c72 0x1632723cc0b1c8d 0x14142198a1916e2))) (q (q (w 0x11d432a8a2d0962 0x165c4b7898f10ba 0xc9c4e482ab137e 0x391a516c9b7120a) (w 0x2acc51689ad160a 0x254419385bd139a 0x27e2516c8cb120a 0x2d0c39986cd0eee)) (q (w 0x28b443a8abf123e 0x26fc2cb826b03b2 0x254419389c90556 0xcec1b488cb120a) (w 0xe8c3528bf8945b 0x25441938e4696e3 0x24fa73dc8cb120a 0x39ec5678315025e)))) (q (q (q (w 0x28b42648b711566 0x440b180bf01be 0x242a389a10b7a 0x74c0ec8789001e) (w 0xcec71c8bd704d6 0x24246254a2d84b2 0x302c4e24b718b2e 0xaac4df89cd16e2)) (q (w 0x232c48289511392 0x39f443a8e469cfb 0x28b422180150b6e 0xc9c0e981d90b7a) (w 0x232c135890512a2 0x151c71c8bd70f12 0x26b2516c2591576 0x26dc4438d39180a))) (q (q (w 0x6ac21d81b3014a 0x2acc2ff8015157e 0x16f448f8e7b0b6e 0x232c0bb89bf1342) (w 0x24140e981d90f12 0x151c71c8bd704d6 0xcec00780091576 0x302a516c259145a)) (q (w 0x28b4559c8751566 0x38e45eb826b03a6 0x2732516c54704b2 0x28b44e28e7516e2) (w 0x16f44a882ab064e 0x1e2446589c9137e 0x2f5c135890503b2 0x28b62a382591c72))))) (q (q (q (q (w 0xfbc723c4b31ced 0x16845698589135a 0x2bf44f28c4b138a 0x33c5a1872d0e66) (w 0x43648f8887021a 0x302c4e28de51895 0xf241e983690c52 0xc742de810d036a)) (q (w 0x2ff448f8657123e 0x28b47018b35139a 0x9ac46581d3120a 0x26844df8bd70f12) (w 0x96471c80110a8e 0xc84475410d9c66 0x2f7a516cdc511de 0x7c4719808d1c4a))) (q (q (w 0x3c71c826f108a 0x13145524bd784b2 0x1a4c5128e4309f2 0x23e42d085870bba) (w 0x18740ff85f28d27 0x1f6c4f787e70606 0x159c3ce87b914aa 0x18f4322866d0cd6)) (q (w 0x29d421386930c92 0x25b419d801506d2 0x23d44758bd70cf6 0x15bc55d81d911e2) (w 0x9bc4228a2d0532 0x171412c800f1c72 0x2d0a349c597021a 0x250449e890b184a)))) (q (q (q (w 0xd6c39b89451072 0x19b433585670f86 0x1f6e2cb85c50c8a 0x295439b88071cc5) (w 0x36fa552c5c50f86 0xf842228c0509f2 0x29c0578aa51c42 0xa1c1ad82db1216)) (q (w 0x165c0f8833b14ea 0x9bc42284270fb6 0x4340ec800f1c72 0x1a4c71981cb04b2) (w 0x2f7c4b68e248d27 0x9bc0078abb002a 0x253a3edc2591c72 0x1a4c4b6c90306b6))) (q (q (w 0x38cc046810d0fb6 0x38e4137800f108a 0x3372349c1f104b2 0x29a44014aa58b42) (w 0x187433487e518ce 0x16ec1b485dd16b6 0x21d42cb85c5179a 0x200c7368aa49007)) (q (w 0x764137896d0532 0x23ea401c25910ea 0xfd46338aa58caa 0x16842c385890bba) (w 0x241c334831106d2 0x25b42e285971006 0x2114719869310ea 0x38e4086826f0532))))))))) (q (q (q (q (q (q (q (q (w 0x3982349c00f04b2 0x1f945128a690c8a 0xd6c721861d11f2 0x200e2cb8dbf0556) (w 0x200c0d584c512d1 0x7d408682950c0a 0x110c2ee81f11c72 0x9640078abb002a)) (q (w 0xfd400a843b17be 0x16842c385890b6e 0x2aec34982670b7a 0x1cdc56a8a7084cf) (w 0x12dc33c880d100e 0x2f7a401c0cf09ce 0x2d6e0078a59071a 0xf4c1e486291815))) (q (q (w 0x38e4422826f0672 0xce65ad800f04b2 0xf8c0b786e30ef1 0x2d406b86c713d6) (w 0x192c7348b01060a 0x39841ea80230c7e 0x1f9452a8cc31c42 0x3994403880b0e76)) (q (w 0x16f40a781130cf2 0x136c13581d904de 0x2fc0ad813f02c6 0x35e16e831d0b2e) (w 0x2d4344816f13d5 0x39a45f583051112 0x39841ea80230c7e 0x204c52a8cc31c42)))) (q (q (q (w 0x3994403873b0fca 0x76413785bd0cf2 0x2fc0b184db04d6 0x35c16e831d0b2e) (w 0x35e032893e8047 0x38e40fa8ab304dd 0x2aec12c82190f0e 0x1b8e1f68e4e827f)) (q (w 0xfd405380af1cdd 0x1684144858905b6 0x86409f82bf1816 0x3c12c8875112e) (w 0x43209fc3390f0e 0x24fe19c87871cb6 0x99e0e9833904cd 0x2ace26285a1081d))) (q (q (w 0x2bc0b1844109f6 0xb6c05f80ab014e 0x5dc0fc82850e36 0x99c135827103ae) (w 0x242c16e87871b8e 0x38cc4a78597027e 0x38e419c894b127e 0x2c060048abb04b2)) (q (w 0x2c0414c826704d5 0x96471c894b129e 0x2c06719893f0672 0x96413881d30d25) (w 0xd6c58046939c72 0xd6c4a54b01821a 0x43449f8b0103ce 0x2c0647f893f8672))))) (q (q (q (q (w 0x21404183ad17bd 0xb6a5adc13f0672 0x99c13581d7050a 0x1e1c71c825916b6) (w 0xc0216dcb010672 0x3882180c3090c86 0xc262cb81e907ca 0x2be406f84c912d1)) (q (w 0x1a624b4c0090022 0x103c29085830cc2 0x33bc6028ab30812 0x29c00481770ade) (w 0x75c1d2893f015e 0x2c0455d826704d6 0x96419d8abf1c72 0x1754133c00f05b6))) (q (q (w 0x240216dcabb002a 0x28b4724458386b6 0x7642c18e5f10ea 0x2d6e1ad88fe95f3) (w 0x16f45ef836915f1 0xb6c713810d0762 0xd040a38ab10baa 0x38e412c8abb002a)) (q (w 0xec472f858295f3 0x26ec0f389008b07 0x23fc565890697af 0x160c612cbd706b6) (w 0x75c6dd822110ea 0xaac16d8e2715f2 0x51c5588bdf06d2 0x16f471c82590682)))) (q (q (q (w 0x43455d80150baa 0x8861d88e5c83af 0x88216dc9ef0601 0xd040a38ab103ae) (w 0x240a0ebce3904b2 0x394c0864af9864e 0x2aec00a85d503ae 0x159c18e8de483af)) (q (w 0x24740ec85511206 0xe2c1358e271386 0x253c46488450672 0x2ac45ef8369137a) (w 0x38e412c8341028e 0x2aec00a85d50b7a 0x24826ddc1d7001e 0x203c4f78bb11c9a))) (q (q (w 0x395433480229b8b 0x1ee46e2891b138e 0x241a011c7c30e6e 0x203c01189011c9a) (w 0x35c4d940238f72 0x27e434488831c32 0x1c5c3f2881317d6 0xf941f18e650e76)) (q (w 0x271c326863f0c8a 0x24044ce896710aa 0x39842b689871236 0x6e404a802313ba) (w 0x2ec43348d2c8047 0x23fc48c89bb1382 0x36743dc40238046 0x248406bc53f0cd2)))))) (q (q (q (q (q (w 0x388c47e48559236 0x24044838da10406 0x2a1c42a831d11f2 0xce41c58a790046) (w 0x4340e588451c06 0x2ac45ef83690b5e 0x38e412c8341028e 0x3c55d80150b7a)) (q (w 0x28b472b40239b76 0x24fc4a68e5f10ea 0x43412c802311de 0x75c2de8bdf06d2) (w 0x79c47740239b76 0x76413588451296 0x165c19c894a8b5f 0x16bc01148559c4e))) (q (q (w 0x17540eb8dbb10aa 0x541a081471562 0x38e412c800f1576 0x231c0ec80d68047) (w 0x380c19c826b119a 0x8c46288b5108a 0xda408681d71b76 0xd040a38ab117be)) (q (w 0x8e71c8259001e 0x9bc4228ab11cb9 0xd040a38e390046 0x1f6a06bc259001e) (w 0x9641a08147027e 0x1714590413f8046 0xd6c47f890111d6 0xce65248afe83af)))) (q (q (q (w 0x24744de8e6b1205 0x75c72c47db9386 0x181c43a8a2d0fb6 0xafc14380d7027e) (w 0x16ec0ec8299108a 0x51c011827104de 0x545ef834106d2 0x3c55d82591c72)) (q (w 0x28b472c4023821a 0xaac0eb40d793f6 0x35e516810d01ae 0x1f8c1df85350c49) (w 0x1f1c4f8875b1b72 0x101c1f785790f9e 0x25a472184e70996 0x58c05380bf01be))) (q (q (w 0xd041b48a75157e 0x28b471380110676 0x182c135808d0556 0x11040bb85bd044a) (w 0x8c0ec82710876 0x196c10188f90aa2 0x16bc5ad81e711d6 0x38e406b8bd7021a)) (q (w 0x4fe007800904b2 0x4fc48383731595 0xaac5ad81e711d6 0x38e406b85af17ae) (w 0x35e086800f04b2 0x7645168e330fb5 0x4fe14c836901ae 0x247457c8bcb1641))))) (q (q (q (q (w 0x175c4de894f1386 0xa6409f82710b7a 0x89401182591c72 0x175c4b6413f81ae) (w 0x43412c8e3904de 0x2f7a06bc0d70046 0x394206bc0d7027e 0x397209fc299057e)) (q (w 0xd6c45741d78f12 0x14d606b8e5c850f 0x2ac413881471cf1 0x75c53a853503e2) (w 0x96471c80d717be 0xa5a06bc023001e 0x3c422826b03a6 0x37a0ebc2591c72))) (q (q (w 0x6e4058816300ca 0x10ec30081d714f2 0x380c13784430bae 0x38e400880d7108a) (w 0x106c007800904b2 0x397c4a740d78046 0xe2c0eb4297929a 0xa5c2c18e5283af)) (q (w 0x16ba14bce271cba 0x9ac14c813f184a 0x2d6a09fc1d91796 0x253a29ace530b8a) (w 0x252c4a689531596 0x16f413782990a6a 0x18040eb813f052e 0x8c20d810d001e)))) (q (q (q (w 0x35c44b8ab110ea 0x9ba09fce3904b2 0x27720ebc2bf0bae 0x5b409342979212) (w 0x75c4fd813e8a6b 0x38e401180d7112e 0x2c0406bc00f04b2 0x175c1338902827f)) (q (w 0x24fc011813f0d26 0x1e1c49f88af01ae 0xbbc049402381ae 0x29e4160413f948e) (w 0x164461b42679a82 0xa942c1c5c916c2 0x114c22b8584854b 0xba407383068b5f))) (q (q (w 0x18061ad88f68b77 0x12ac4be46079322 0x1f6e2d386388d27 0x176a42ac67b0759) (w 0xc1a2edc41f082a 0x2fec4ca40b5816a 0x115c3378669066a 0x107420f8455082a)) (q (w 0x225e1ad8942866b 0x1f6a484c31d1761 0xd6c4a182cf0d62 0x1f6e47b845108ae) (w 0x24fe0f3831d0471 0x259e01580370811 0x263420e87db1b99 0x25a618e8b208fb7))))))) (q (q (q (q (q (q (w 0x12522edc7db0bb5 0x70c5e047db9b4e 0x1d1c6bd853892db 0x7cc70b49878a0a) (w 0x27ee101830093f3 0x1b0a543c19f0dd1 0xc52558c05316e6 0xf845074abb81f6)) (q (w 0x1ac42d3863095f3 0x11442ed86071286 0x25b22edc98d08ae 0x37ec4ca46078992) (w 0x26242d085ae8c63 0x25b62d08c688b5f 0x26424c6cd250c45 0xfb45594b0186b6))) (q (q (w 0x1c008806b043e 0x2ff41c58313021e 0xb7c16e80e31222 0x23c0438451082a) (w 0xf32043c2250122 0x26441b287d3037a 0x107420f84150716 0x24ac1a889909783)) (q (w 0x2c044a18bc11257 0x31c5a189849783 0x13142a681bd0fa6 0x244459b873b13b6) (w 0x181c43c80871782 0x107c2288455082a 0x25f45808943083a 0xb746428978810f)))) (q (q (q (w 0x39144c84c258a0a 0x1a344bc4c3792fa 0x24ac4be8a9901ca 0x244461b88190f32) (w 0x19545808943184a 0x260425a86310a0a 0x2ba2495c97d010e 0x16844c48909143e)) (q (w 0x2ba631885db151e 0x16844c281251311 0x30964bc85db151e 0x24ac43c8ae91222) (w 0x18c44be80871302 0x115426184a4810f 0x12fc252492b88a6 0x21c574c45308aa))) (q (q (w 0x30de0ea821c810f 0x176c69885511309 0x12944be85af01de 0x244416e845308aa) (w 0x2f044c04d7b8c62 0x25e432a80e50e8a 0x12944be83131322 0x18c422984551af6)) (q (w 0x320a5e0c08706d2 0x198c18983110b0a 0x114c048808f08ae 0x2462aa81d0811f) (w 0xda41128493011d 0x23e5e08113010e 0x23c641c4bf12f9 0x33c520408f9782))))) (q (q (q (q (w 0xb74257820312f2 0x195c64185af01de 0x7841b34a419222 0xcbc56187451682) (w 0x25e40778505019e 0x32ac3a484bf12fa 0x21042238a4100a2 0xcbe488837d0cae)) (q (w 0x23c19784c51301 0x21c3188b011782 0x1c7414c8d98811f 0x80c2bb87cf0796) (w 0x26144c485510bc6 0x2444547858f0b42 0x19542ed808706d2 0x23c43c892b12fa))) (q (q (w 0x30943188b011286 0x181c495898112fa 0x2c044a1808f10f2 0x30944be40878c62) (w 0x2444303892b1302 0x21c195831d10f2 0x21e58089430c62 0x23da047cad70cf1)) (q (w 0xd944c84087810e 0x107420f84150fa6 0x17c09e436791ee 0x109420ec0db082b) (w 0x26143c889890432 0x2ff41e480fb0532 0x38c0da838b1532 0x176c1ad83511286)))) (q (q (q (w 0x107e4c8836711ee 0x1a9c5fd8df11321 0x115c20f8995084b 0x107e265808708aa) (w 0x21c22a84570849 0x26142e28990884b 0x1c744b644478bb6 0x19e4518880d1312)) (q (w 0x79c4c883350c1e 0xcac2ed84570b2e 0x141425a844711ee 0x107c43c8425132a) (w 0x225c4c84335930a 0x10964c0841f8d66 0xcd647b8087066a 0x109647b8425010d))) (q (q (w 0xcd44bc84e71321 0xcd6574897d084a 0x107e47b841f010d 0x12ac261832f10f1) (w 0xc1c68080e512fa 0x11544f7880f1b8a 0x23dc16e831d08a6 0x80c32d841f1302)) (q (w 0x178c33483351222 0x18044a186a7132a 0x297a212c5db010e 0xf2414c823b009a) (w 0x244418e8367036a 0x1a4a1b3c8f7066a 0xd9c43c832f01de 0xc74229845501ca)))))) (q (q (q (q (q (w 0x260447b83351222 0x250c3538995083e 0x3862197c369010e 0x302456386230b96) (w 0x155c40a8c7b0a06 0xcbc1838d310e7a 0x25544208383070a 0x165420f898105ba)) (q (w 0x178c33482030cb6 0x244418e86a7132a 0x176c04388f7066a 0x1f8c38a86011286) (w 0x34b4484432f884a 0x2654334832f06cf 0x176c30089430d4e 0xcd448888f7010e))) (q (q (w 0xf22043c9910b5e 0x80c5fa432f836a 0x21e04388bc866b 0x2a9a20fc3ed141d) (w 0x1a9c34c44258d4e 0x111e4ca845708aa 0x4542448af910f1 0x114423a84b109ce)) (q (w 0x1e6440989e1010e 0x25f468088190f66 0x176c2d785e315d2 0x250a08ac9790cd2) (w 0x2602223c601088e 0x21c22381151252 0x2572043c6011286 0x1b1c3b64115836a)))) (q (q (q (w 0x21e0438990888f 0x2d82228c5c71845 0x26341df445394d2 0x115e2828d5288ab) (w 0x234a2d7c5a91385 0xda409583bf009a 0x1d6c18a831101ca 0x33c4d045db8da6)) (q (w 0x17c43ae877a8c03 0x181e29d868b08c2 0x4307c6f101ed 0x181c2848c230d86) (w 0x13d465040019932 0x1b9436887a50ef6 0x1e043d246079932 0x339429d84f508c2))) (q (q (w 0x1b6227ac6070a12 0x14ec34584610b62 0x2b144e246078c7e 0x2c4430384ff135a) (w 0x8c4000841109ea 0x328c093812d01ca 0x1bfc36787b313ca 0x1cb439a8733101e)) (q (w 0xd641da860105ea 0x194c320864306b6 0x67419586550cae 0x615482ab053a) (w 0x8c629c842b0a75 0x1cd4367842f1341 0x1904321860105ea 0x6000832b06b6))))) (q (q (q (q (w 0x32c0968a1505e9 0x10461958643009e 0x182c4d687211389 0x8c429d877b08c2) (w 0xdd41bb86810da2 0x328c3e28c99077e 0x1cc437f87b30eaa 0x190c17a835b0e6a)) (q (w 0xcac32a86530cf6 0x104400085270762 0x16845304001833a 0x10ae1ad89a08823) (w 0xd6c2768001019e 0x425b842a8003 0x272227ac9b70003 0x1abc631460198c6))) (q (q (w 0x1c6c0fc84108c0f 0xcac32181e70b2e 0x26844df8411819e 0x271430389c90556) (w 0x195432984f5135a 0x26dc25d89ac89eb 0x432a84f50c0f 0x13d61fa8c468003)) (q (w 0x18c633385a10971 0x13d4340c5a10976 0x61ad80008d27 0x49a36cc5970acd) (w 0x3940a187218312 0x44c61a854311e6 0x284417a414387ea 0x33c0f38ced0e8b)))) (q (q (q (w 0x26b44cb89a7134a 0x190432184bf1692 0x1ac42cd86670656 0x39454c47498caa) (w 0x33b44da475d81c6 0xbd439a86930d9e 0x26ac4cf80cf1796 0x190432187491392)) (q (w 0xcac112867b0226 0x12fc63147498caa 0x1d2415b89a91386 0x1d2600086550ca6) (w 0x13d43678ced1291 0x190c0f382f50e6a 0xcac11281130c82 0x253c4a8894b019e))) (q (q (w 0x1d244a68947128a 0x13d600086550ca6 0x168425f869316b9 0x19ec089894d128e) (w 0x411286550ca6 0x22a2000c4f50c16 0x26b425f891f0286 0x33b46198e1d09b6)) (q (w 0x190439a86ff0d9e 0xcac32a86570cf6 0x12dc29380cf0002 0x50e2d08b788003) (w 0xbd40f389a71232 0x19ec32185270002 0x182c19586550cae 0x26b2000c0cf09ea)))))))) (q (q (q (q (q (q (w 0xbd23a4c9b70d26 0x79c2cb85c513d2 0x26c23c0c63f0c86 0x1d243c089a70d26) (w 0x195433d81130002 0x33c27a832b044a 0x19ec29381428003 0x19544cb84f50c16)) (q (w 0x1d2632b80011226 0x265c3a486931331 0x195433d81130002 0x1e044e24001844a) (w 0x26744dd80cf0656 0x632984f50002 0x93227ac3c50625 0x356c03381f70592))) (q (q (w 0x1c14a80930d27 0x28ec6058311148e 0x168c10a8a6f0096 0x1d2604388c11a3a) (w 0x43a4867b0285 0x1a0430581130caa 0x43a4867b0c16 0x199a3d2c1130caa)) (q (w 0x232c2cd835b14a2 0x30bc00087a51192 0x44c32a80010e92 0x23e0478cec8e93) (w 0x27143d2c4e70b8a 0x33c4dd86410c7a 0x194c3a489b3133a 0x27141ad82b68fa7)))) (q (q (q (w 0x231c3e985af0cce 0xade32980010e92 0x194c2d7c35b1299 0x231c15b89c51252) (w 0xade00086530e92 0x19e41a98af51239 0xd94403890b1122 0x139c6768ad506b6)) (q (w 0x190431e8917123e 0x195c15b8913019e 0x1f4e1ad891e8e93 0x1d246d988419216) (w 0xadc48d88b10b46 0xade00086570ca6 0xbac10d8a5919a1 0x22cc4568bfd0716))) (q (q (w 0xd441b188b51116 0x2304465835b06ca 0x604380010caa 0xc4452383fd17b9) (w 0x854579858705d6 0xadc08980010b46 0x12fc4d44001810e 0x194c00082b70caa)) (q (w 0x195425f89148003 0x60008657056e 0xade06783291631 0x22543a4c34f01c5) (w 0x22a41ad889490f3 0x119c20748978782 0x1c3a459c05b07d6 0x2352387c0e31be2))))) (q (q (q (q (w 0x22f6548895106c6 0x234e48f865d1359 0x23de448865d113d 0x110c488c03302c5) (w 0x1e02495c07704d6 0x17142b34943819e 0xd8c4e6495583ce 0x19744a3496d91d2)) (q (w 0x196c4a649799216 0xd6c4bc497d9216 0x16bc4e2498191a6 0x6ae04381aa8b5f) (w 0x29e2049c0870125 0x21c5674985810e 0x26360438a8c9313 0x2b720d7c087035d))) (q (q (w 0x21c5784991810e 0x27a60438a72932b 0x2a5a15fc087057d 0x21c3ff4a15810e) (w 0x28c60438a9e8fff 0x2db2520c087157d 0x21c53a4a51810e 0x29860438b8494bf)) (q (w 0x524b0c08712c1 0x21c4224015810e 0x25960438964908b 0x256a539c0871665) (w 0x21c009495b810e 0x2e043800a8027 0xb0a53ac08719a1 0x21c57b42c3810e)))) (q (q (q (w 0x2a360438c5c94f3 0xeba52cc08714b1 0x21c4fe43af810e 0x100e043840293fb) (w 0x378223dc08708f5 0x21c5364a97810e 0x1afe04386be94db 0xb02519c0871465)) (q (w 0x21c3af42c1810e 0x2a7e0438b9c8ebf 0x151a086c0870219 0x21c2004547810e) (w 0x7d604381f48803 0x75a55fc08716e9 0x21c06b41d7810e 0x8e043802281af))) (q (q (w 0x99a09fc087027d 0x36c42524087810e 0x2df45da88ac84cf 0x2b5e32c89c4959f) (w 0x238a56ec6591229 0x26b2574c8dd0cb2 0x196c4e14ad795ae 0x19744d44af1923a)) (q (w 0x196c56e4af39236 0x269c32c89ba95bb 0x231c32c88c095eb 0x270c32c89aa95ef) (w 0x2c06290869c95f3 0x2cce4a386591299 0x246256ecadd15e5 0x22c2579c9bb0cb6)))))) (q (q (q (q (w 0x13f45284b6d8cb6 0x12c28b8abd0d32 0x244c32d899c96eb 0x271432d891e96f3) (w 0x267432c899696fb 0x74e0e9821c970b 0x2e764d9865b122d 0x26da5dac3a10af9)) (q (w 0x26ba5e0c9cd0d4a 0x1a9c4dc4bcb8cb2 0x8fc4c44bdd8d66 0x1c3c1d08bfb9a22) (w 0x271a612c85f112e 0x16f45044bcb9796 0x411389a2986b 0x311e5ee8e1e844f))) (q (q (w 0x234c62ec83714fd 0x20da641c85f12a2 0x2a3241bca7f05d6 0x347c10f447b88f6) (w 0x25144a1894a9933 0xd6c15c494392a2 0x27044d180cf0f02 0x328600089cd119a)) (q (w 0x2ed64c08bb50e1d 0x44c6508cd18d4e 0x1c34980929a5b 0xc4451d8a47052a) (w 0x248453782150b0e 0x334443189af0cba 0x197c00081131a5a 0x372435388cc8d27)))) (q (w 0x1a4c195810714df 0x1482349c0010226 0xcf434e814b028e 0xd9407188f70722) (w 0x8f786a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69826974752793),(1,14794586003383372529668),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(17,102815948365981),(19,130868728892618215167950853),(41,1188963496839159812),(42,1188972292932182020),(53,756688309946753156),(63,14942214005766452543494),(67,9445602263283052814470),(70,1080969475564830879),(71,2535603290470620648103669632540692),(72,124825317342716425280978979),(73,95668115996806),(81,130869171668525777130979336),(90,767558489734897463723427012627),(93,963874786412527767),(107,1035930730243580061),(110,10470228117),(113,1523770),(118,1764762774112797123438590556241924),(122,10256777031044749778962),(123,10256777044239291965458),(131,11342643257),(134,842268249014116476),(135,963857191877664914),(136,963870386419851410),(138,7121298991500185804953),(140,8560081978854747472005),(141,13614183572338788548644),(143,14093884482798926389303),(146,453124441942650032041201688661),(159,6899906535219054903430),(161,9372026980363648295095),(187,15906414724),(203,240188780625134525141582323732),(208,1582186419313723367543556622385158),(209,1947304454500553425822304321011718),(210,1947304459941199242945950717706246),(213,1013405584475791494),(215,1013405584475758726),(228,5213153737606007750029208848638100),(232,124825206662251983023669283),(233,819750800968704165),(235,72845344576067833320013958),(247,11419197076555677939049360733958707010131013451780),(250,72845824204926198723444876),(254,1049406888602738713),(260,10847144907794660253730),(261,10847144912193109418018),(270,819750800968704162),(271,1035923583082487970),(272,11274821672),(273,1035927981531652258),(275,9371707163208929681433),(276,421996660355358394052522362193109764456468),(277,572019281593049113),(280,12986944728738331992096),(287,1044930232648343685),(288,140200014897321),(296,562195986370959680856852267883732960378914),(297,292179540974397115527594188822),(307,65289927250954462520598674),(323,92367365873704),(331,314470926117855854012699901988),(338,34156213151735781605679149),(345,1157542759495286848),(347,84628386424216047893815318),(348,141295700803648),(351,1085464828586475654),(352,9445602264932320256134),(353,1085464828318040198),(361,1044941227764777105),(365,15237289858851003482134),(373,1499271),(375,102816619552937),(376,24483625746459314582790148),(380,38388006895679902000291865),(384,11437260579666835849238),(388,107599010140682712871411717),(391,12752183431),(401,2393604140929220610521119094079558),(407,869299193499590809),(408,126033763704633117211271193),(410,886403455877045606089044189225),(412,770029838001856142396757450788),(417,1144042962843959422),(425,1085473625283469366),(435,314473646385412901522735800361),(444,420603628787006256175701531918310716899334),(445,93696104717478324525588505),(447,14093884494345543311407),(448,119687825596956837415600194),(451,141302344581184),(452,2555776748051376657561661292544006),(457,217903139613411998060121235461),(471,77077913380538559080308870),(476,9482356117299551666240),(480,12885336093),(494,887298196832829572),(495,109412279795844),(499,25390246427773483714920452),(500,1459221259950268420),(502,13691822212),(504,21878194247),(505,21878325319),(507,15436792007),(509,141295566585920),(510,574469769796758934174005657745),(511,70427898882314430940627089),(512,9445881489758954430598),(513,1148524019731210374),(520,38385819391018116170188334222734073881),(521,14942340130748496445506),(522,972865490711117957),(523,923326993851793540),(526,972865490979594373),(527,936860884021747844),(528,986377388634980484),(530,140200685936793),(533,5637677109),(535,12544182333624451440660),(537,314292914021017354872727462435607662642211153095557126),(545,995408229403304106),(547,12064467880474358890500),(552,172882219952322321991415685176531601195014),(553,15385093520863286173741),(554,2292184663456304623366733671301152),(555,770037092184147794407211909142),(559,1513262256791060496),(560,1513271052884082704),(569,1080987069898653840),(573,9445602261084297994374),(589,103370499912668569821437974),(592,127005875314844),(598,122060220317833),(604,77682855937220838348824791),(616,15237582615369187237914),(630,68173278027813),(633,117270379727546007473979420),(634,1157531219388539030),(638,633897844481871197356252922001),(640,2150175607069896720337866078683142),(647,12913288357382577635358),(648,1013430327178879174),(652,285879952189649324631225289022997450960780896705519622),(656,1008928926708973726),(657,1144037465621479582),(658,1144036915731415198),(661,14093884496544566927422),(666,693273020692386448246155976724),(671,13134644792563942072356),(673,127008090284182),(675,72544256882348790404849788),(684,255045572327589054522597621764),(693,13134568224771864559652),(702,963874786412781720),(703,9445881511752878268599),(705,34156213151735780800331821),(718,9445881516150924902576),(719,132506654728361),(727,126456722931765),(730,124826092376219787239112746),(733,93696104703966974746763283),(745,2271899778577775274351287710793772),(749,71949171244023756427500196572348809241),(751,2194621922925888921612304547791693101470248890391079206916),(760,13503521126143666995246),(761,13503584176538450182190),(764,11437553315291949621270),(768,140751984885872),(769,1080995317913796782),(770,1144046262788374702),(771,119305333899350),(772,1144045712696983726),(774,126941897095542867908812885),(775,14647102133782165250066),(778,105563317248024),(779,819738699427684376),(788,141303285129407),(789,7261870194180952373618037546737705),(790,9408924973208125759665),(792,76775645027646455422845143),(795,4259959604657253287365828269790380347353694270),(808,15938536383717355175986),(832,1144046262251430103),(837,1720444884026638398),(838,103367511432038939215175702),(841,9482666903056362676249),(842,9482774990553374777494),(847,12986944728738331500553),(853,140203907358895),(858,5172611208271731241102043914969222),(860,855784545655709849),(861,237708971168674583382570696710),(862,14499438098204019703812),(863,7932969247040181764230),(864,14647012050793696116740),(865,14610172612439680614406),(866,56494705102122083458993476406652141588),(867,15089733908562725355524),(868,10293760624173689438274),(869,2393564522011669832017055712936006),(870,3481897),(871,3514709),(872,14351918195407746891782),(873,3547417),(874,23575750763100529028571140),(876,107598567396306946577735716),(877,3350793),(879,126035018123768025208995866),(880,8117346601489669456017),(881,7969957324525684195460),(882,14794640053176776130566),(883,15385134061506068627506),(884,15089787958356128956422),(885,15532708014095745040434),(886,1004400035360940166),(888,3252503),(890,3350807),(893,3449113),(895,3514649),(896,3121509),(897,3219739),(899,130681389986233323972004288337761808809990),(900,3481959),(901,128657491853396),(903,12886425653),(905,3350823),(908,3449129),(909,2109509264084285687177835008262164),(910,3547433),(911,3219755),(912,84630747620963331917135892),(917,3350833),(919,2535541386515820107624435880763400),(920,3449141),(923,3547445),(924,14093884498194169839678),(926,3449143),(929,3547447),(930,12580931688989460824084),(931,14093884496543493054526),(932,12482682909),(933,92917054832704),(934,1582186424452580546205703156662278),(935,89070240825351),(941,3547457),(942,106115153477655),(943,58337423101966889293914246),(944,1193500085842386948),(945,1891580571160510556),(948,3252551),(949,1153061708312830135),(951,14352044320389790793794),(952,277332120402588647808542720046),(953,1044931881915957393),(954,132502493905041),(955,3481969),(956,15053020595190753755202),(960,309520979533897658953334333460),(963,1040434329870999715),(964,6899875012220888047756),(966,945851479940961695924276936727),(968,55313042283376089710239792),(970,240188780772717486579109855257),(972,3514711),(974,14499618272979467206722),(975,3252585),(976,126456052408487),(977,254428528097405331854512304655125540310407590812106756),(978,2535603291981925519092543914188820),(979,756693807639068712),(985,3514721),(986,1144003375592931454),(989,15772418269),(990,103367511405016791560798230),(991,1607853794636169308),(994,693275741697817789794676277265),(996,3449191),(997,89070240825444),(1001,100059920646197),(1002,1035916984536039526),(1003,115457101795695841518247991),(1004,963859390498111574),(1005,97020650879062136047943750),(1006,89070240825396),(1012,864780198695960640),(1013,107900983327660189825122374),(1016,15237560108916392214578),(1017,729666712316706840),(1018,89070240825468),(1019,1008895386771816544),(1020,89070240825428),(1021,12617996332616766644249),(1022,12550676639),(1023,77077913200373681049804934),(1025,2535603290470620616562527376277529),(1026,65893984305373307922112576),(1031,3383679),(1032,93696104730989123407880230),(1041,93696104730989123407880214),(1050,1153061708514517151),(1051,140754602696887),(1054,756690502862282780),(1056,105565330522165),(1058,58337570675921678262050950),(1060,62870636635070970534658181),(1063,118210050842783),(1066,7084410011900531949695),(1079,140203907678424),(1082,140200283398314),(1084,864793393506025525),(1099,12886179893),(1101,130857387352233),(1113,1044953874564259973),(1116,14647012061241271173124),(1118,12886310965),(1129,117659959001207),(1145,986394433817075869),(1147,5192928275662605146648268384428085),(1156,11437445230550093045801),(1159,2548021),(1160,8117310574342186303621),(1170,14093884498194169970782),(1171,837758600931737658),(1172,15101075625),(1173,61963942288379895728021637),(1183,732891939054745133107468615688),(1185,475404944797971982603604271129),(1194,881451091072486303441405517865),(1195,8301904123015673815176),(1197,8043699254927503499411),(1198,869299193298362528),(1200,58337570702943275355152518),(1202,7010587004059828691102),(1203,1044949476048150661),(1204,267426182051987246088574017572),(1206,139649520484405),(1208,20771479616322655426023469252228661254),(1210,6494033130150792765585),(1212,963875885588340800),(1214,1035933479626268736),(1216,963875885588340789),(1218,869299743993495686),(1219,63477776684808270905388333564842147927),(1220,6899906537417474179206),(1222,842261651340263558),(1224,6899906537417474154630),(1226,1085473624947933318),(1255,6937351636592926365221033232228383),(1256,108203030288100962167349295),(1257,103366736637259346346434585),(1258,886458764565334368698143006761),(1259,71333670855769177309012108),(1260,11252865191024542220294),(1261,3416373),(1262,13134590746619634556964),(1263,2150158270771006118228631549427716),(1264,3416405),(1265,11843224074871466770452),(1266,3481957),(1267,13577312604388730216457),(1268,100616119697552),(1269,1582191373794258791636246970105860),(1270,2629913),(1271,3383607),(1272,3383655),(1273,2941285),(1274,33249445000048514215288873),(1275,3416445),(1276,8707655931444424056965),(1277,93695551328666912121233430),(1278,77380661380308374654402694),(1279,68727060930612),(1280,14020088513050473889844),(1281,117659959255191),(1282,72844274664906060540878993),(1283,3991994022093162792976291258330381132134219782),(1284,8707655931444088512657),(1285,7261870194180952373614738944606230),(1286,104466155298973),(1287,114362364010649),(1288,2793781),(1289,732894659137843769623208861704),(1290,7010586999660439797894),(1291,999920078253711519),(1292,3449175),(1293,3137879),(1294,123151745245237),(1295,3137847),(1296,945856316234936836294412550262),(1297,106390158035981836896362528),(1298,2535603291982257592019865177858096),(1299,100065961246871),(1300,3137895),(1301,96717644530288697490612249),(1302,105565330546729),(1303,3137905),(1304,1148524020670529670),(1305,7121285486198861832326),(1306,85770296057884),(1307,3121505),(1308,11843246595068828188704),(1309,963870936712544402),(1310,105565331324985),(1311,2150158270771006118235229424582662),(1312,1148522920890466438),(1313,2393542229418190921537392270819348),(1314,115457101795695840444506167),(1315,12282282143),(1316,2548009),(1317,89767095790219430734381078),(1318,2576168112700238546999185020272672),(1319,2576168112700718175857000131002448),(1320,1148522920622030982),(1321,1013416029299327112),(1322,3449189),(1323,95668115996756),(1324,869290396399935622),(1325,2629941),(1326,797230050293841964),(1327,105015240040582),(1328,869299743725060230),(1329,14093884496543895527471),(1330,1044953874094424196),(1331,8560081978304991658116),(1332,3416421),(1333,314470925970277396722475245613),(1334,9445602261084029558918),(1335,77679682700865107302719528),(1336,6896781864114308599321605406228500),(1337,869292046472691846),(1338,64986884103283316152860806),(1339,869295345141883030),(1340,8523265057397478129798),(1341,415961757322706005379592093700),(1342,70125667260751747770007684),(1343,1153061708312879287),(1344,15975132598552018321428),(1345,100616656674966),(1346,106389051208817216625811481),(1347,1012664271464551554390421651462),(1348,8892375573760652378248),(1349,8892402627796626964589),(1350,9445602261084298018950),(1351,17181769881),(1352,11543257141),(1353,83567246221336),(1354,11400484201054459166740),(1355,633902376256382601310300774534),(1356,106115422937238),(1357,106390084321065884673318929),(1358,1044931881915932808),(1359,7121298993149788790918),(1360,3137917),(1361,102266124640309),(1362,117656267972660),(1363,17181253785),(1364,819747494983802905),(1365,100066832883737),(1366,7969961814378463568008),(1367,140200283398294),(1368,193132549882357630730099539972),(1369,1040455222940958856),(1370,34894767849227468366422464835095647484215759716358),(1371,102816619421846),(1372,12550619199),(1373,100616455266451),(1374,1153061707440644286),(1375,869292046204256390),(1376,102816619552941),(1377,765076263939606970228950638612),(1378,127008492937366),(1379,111225861386506744800010320),(1380,8560149534498828394632),(1381,38388006967746293205024816),(1382,102816619421853),(1383,94569274712101),(1384,792728653582663789),(1385,15503909014),(1386,3449173),(1387,126458199507063),(1388,1076487866035806344),(1389,725165861937872960),(1390,126458199982199),(1391,1720444882952634419),(1392,139653010940059),(1393,11806208975238510813193),(1394,1582191373794443236556237485244420),(1395,107599010140683813456879657),(1396,1035945573583085612),(1397,1040450275608289433),(1398,1076457628526428294),(1399,8892253976570713374877),(1400,1080990366620901488),(1401,126456051982436),(1402,126458199466084),(1403,1035945573314650152),(1404,1080990368768385136),(1405,254446340193222683494319122582185859870757734928556038),(1406,3383639),(1407,732891636823294734149783724068),(1408,77380661303740036713791646),(1409,93695551328666912121307177),(1410,118209782268057),(1411,93696104717478324525719593),(1412,8707786537483153735837),(1413,104465886945443),(1414,8707854109071897698437),(1415,9445818463005818880169),(1416,102761941677051505598177305),(1417,118210252169369),(1418,12282282047),(1419,7221379649562506678158901750562836),(1420,693275741587177865995402526740),(1421,1022603762376655272967687430245),(1422,30830486412029406969200646),(1423,972895730301067417),(1424,267426182051991750787713015844),(1425,2793753),(1426,18777394181725372475888011872353550344),(1427,14610298737421724516418),(1428,127558851551271),(1429,127006345191593),(1430,13208440776058035019846),(1431,14462598659850004201478),(1432,1582186420220897410657437207363590),(1433,1035945574925262912),(1434,869297543829512349),(1435,93694961032856553415655449),(1436,8560081976655388745861),(1437,89466672332408328712167432),(1438,14899929238),(1439,12281241623),(1440,11363446581224343371796),(1441,11363649243207575085076),(1442,633898146455031147736273125552),(1443,12544339963460102823956),(1444,1974497),(1445,102763306790159455309414420),(1446,140202833797318),(1447,70126220906306276112539801),(1448,108864805871769),(1449,15495701921663319408672),(1450,2535605757282980691381772666060804),(1451,93696104703966975753502742),(1452,6004063715209713412812215819730952),(1453,8389427265),(1454,9372026980913404117184),(1455,2941225),(1456,13134590743870720876589),(1457,123709958054038),(1458,1144031965311123575),(1459,1144040761404145783),(1460,13245334264205453803579),(1461,140203907670214),(1462,819747499144962088),(1463,104465886863513),(1464,314470926117851349310339678249),(1465,3252489),(1466,5192928280498898865051029602885815),(1467,15503908887),(1468,126456051982420),(1469,1044931881915957401),(1470,126456052023415),(1471,14020088513050473963612),(1472,1044953874766020677),(1473,9482774999350541476009),(1474,126458199466068),(1475,767558489956262898957153607727),(1476,1044956624082018502),(1477,96719673816253643824234544),(1478,972870438983245974),(1479,995415928669397190),(1480,1878069772278399068),(1481,17114734808),(1482,104465886994601),(1483,1044931881915785255),(1484,1044953874764980293),(1485,9445881502955711479991),(1486,1035951071812313184),(1487,12544200349672563974164),(1488,107598235323379625314517013),(1489,972864941223780499),(1490,127008492945623),(1491,10957874945921974403120),(1492,4685950429615417294919),(1493,6383294111765882896529),(1494,107598382910851808959569961),(1495,121510733267131),(1496,93695551328666912121331753),(1497,130307162087642),(1498,9408803353475446399029),(1499,982954919004746136508650536964),(1500,4706091016191851477434875226021941),(1501,7969714099905477402633),(1502,972865490711117847),(1503,1040453574210543766),(1504,141295700901984),(1505,115457101795695840645857311),(1506,2941211863021529687805143822876678),(1507,2576128491667288936085706539925510),(1508,102265051390005),(1509,1144040763551629431),(1510,129205368479917),(1511,11543748667),(1512,1153061707172241598),(1513,118210252169375),(1514,111225344855152482161369129),(1515,126450682634277),(1516,1144014369366417433),(1517,57733107761610763644657804),(1518,141300197212256),(1519,104466155413667),(1520,115708966064848249896384116220079342927876),(1521,118210252169363),(1522,779215655408902277),(1523,7727912532637671866965966688362585),(1524,10293634499191645536262),(1525,421969742677092898114105378711087295365124),(1526,130857454854359),(1527,123314344747336099095494722),(1528,9408852893623184130208),(1529,108203214782563847118823462),(1530,108203546859990918712041510),(1531,9408924951217222058144),(1532,633902377437140877204492910726),(1533,4705989501786150337390770383798396),(1534,106115422937254),(1535,2576106206328656309979313431003161),(1536,56830785000684657929700614416927965209),(1537,11474879164398705238041),(1538,1040449725382819976),(1539,14563639382),(1540,2292174757820739162940200003551238),(1541,15973802150),(1542,314473646274691918979631038534),(1543,314473646385435442613838135344),(1544,2576168111187789829238609527824425),(1545,968379479846551575),(1546,15973802199),(1547,1053962173263904832),(1548,128657491853364),(1549,12544200349672429223955),(1550,119309897220160),(1551,732891937394475107832152924165),(1552,3122224120148755144278218918196238449356472324),(1553,2576128492272046993798200480104454),(1554,631419544817455566846061150261),(1555,9372026982013452738758),(1556,886400735277397602011667947561),(1557,9372026980913404108992),(1558,14093884491596093177915),(1559,127008022913193),(1560,1035932928931324066),(1561,12544222866021097381913),(1562,6494033126851788021869),(1563,819750801170038951),(1564,19608019702233996458672799008914849812),(1565,15385021453372368330777),(1566,17181761752),(1567,17181761751),(1568,963857191877664917),(1569,963870936712544405),(1570,107599010100150317097525289),(1571,141295700672576),(1572,277330608654923736974124138512),(1573,13134568225872584024105),(1574,119688341966159519812812806),(1575,31133566412661804620914708),(1576,297081448611686526674397264015734929848123157362294788),(1577,8377209640306520406768162532155474),(1578,106114684551231),(1579,10330573028832560971783),(1580,108207679151342560238952546),(1581,1148541614467629206),(1582,1153061705292898438),(1583,693275741697817784297118154772),(1584,93696436785893249061920790),(1585,17181843672),(1586,132506252026009),(1587,2576168112700828914875934930616368),(1588,6004182572265814688314935103266852),(1589,14093884494344469569567),(1590,111225861386506195044180016),(1591,571737849640121175713338536110463132303408),(1592,118761685827607),(1593,12544222869320035377172),(1594,13134590746069945851940),(1595,63477776521381144031128456706700746784),(1596,85222352920708),(1597,14093884496544566927454),(1598,65305546110558776927524043133746167844),(1599,108203214755541699262816303),(1600,963859941059395735),(1601,9445881501300336549952),(1602,232759024658453856363122933785),(1603,83571272851480),(1604,1720444884832141391),(1605,14093884496544901898271),(1606,688333048816540419273290604562),(1607,12544213862120780636180),(1608,999920078253678749),(1609,14094172729670101770343),(1610,106389641527148872540528717),(1611,102762716471831098466869268),(1612,9445881510099382755490),(1613,8701985649526468428364768142950416),(1614,12544182333624384331796),(1615,1657386792259280944),(1616,77682855612899531025719321),(1617,10330573028833030774791),(1618,106389051217826065685323808),(1619,89464347826477860678582277),(1620,13134568226422339739683),(1621,118479416146543790589607942),(1622,864785694038827049),(1623,487335862208548784560362413479118942576665),(1624,12752183319),(1625,9445881502955711504567),(1626,693273020434064475570141560849),(1627,77682044239927205229420713),(1628,128657491853436),(1629,3300910478728064138229404720645039149384146961),(1630,732891939054749633958316810245),(1631,980472087565787576298069237766),(1632,254443782487278882599412736104065745586019662980874256),(1633,1657386792527921231),(1634,262472305868950137102397882384),(1635,8228216245156708540552),(1636,1585320401323098191),(1637,14020088513050473889869),(1638,14020088513050473832525),(1639,140200686051478),(1641,115457101795695841719967806),(1642,115457101795695841316945967),(1643,12544200351321898524740),(1644,12885925947),(1645,1032473428561955796012945842181),(1646,1071984270166646947),(1647,2048768509300306193827614299308036),(1648,277332120402588647808542720049),(1649,89464606297072073175277604),(1650,12986944727638819987479),(1651,8707732492637753811089),(1652,6287839147908280022822314355892233),(1653,309521886043776930733535469588),(1654,102763306790157805840179220),(1655,15637200948),(1656,972865490711019541),(1657,140200014782623),(1658,296760788041313190439944448717391366594693),(1659,12544200349122673451028),(1660,1040450275608289427),(1661,628911323390328132887504396313),(1662,104466155282579),(1663,8560329690579020873890),(1664,14093884496544365551703),(1665,9445818439365110898848),(1666,65304613132084922887887386868919091204),(1667,1711436585126092892),(1668,2576168112700828914875934930878544),(1669,8032705742153564118512365650313222),(1670,14499438109751106387972),(1671,2941239),(1672,7010605016258240872572),(1673,92367298699289),(1674,71284232806784039183714656296160665620),(1675,15495557789980421390368),(1676,93091014604860055328292869),(1677,7261360160768445546259188925120516),(1678,127006882062505),(1679,140754602549415),(1680,139646432976949),(1681,532539),(1682,3023169),(1683,77380661164105355836391558),(1684,65287639638496748743229572),(1685,12483272769),(1687,693275741697817783197606526996),(1689,693275741660924309344107044884),(1690,257522056795314166893839196185),(1691,8117553783565471350924),(1692,250093207596888775321025060889),(1693,139650862661685),(1694,292182262422707962826025648148),(1695,2393564522011522253559766091800596),(1696,1153027618821611665),(1697,129205167038618),(1698,534854781217937638013594124424),(1699,140753663361193),(1700,844304426379994259533095682068),(1701,111225344864159682825420845),(1702,247610979993596671374374518788),(1703,17181769943),(1704,17181843609),(1706,633902075796053851399440351440),(1707,1582191373794627758042918418432004),(1708,6937351636593147726148268479406105),(1710,14093884494345342271579),(1711,761199607496974345),(1712,999917878962077719),(1713,2576170576490284032236265043787782),(1714,4259615215139179625607818890244983145778774022),(1715,59156690237917128825461407159549255721),(1716,972865490711019543),(1717,130870057148278909912268836),(1718,96718751551107551981854752),(1719,103367511432038939215175750),(1720,2292184664665230442981362846007328),(1721,15436816583),(1722,12581116359116990382112),(1723,63477898215840277688793395428265082942),(1724,7969961822626277163157),(1726,972865490711134353),(1727,1044943970637488137),(1728,9482774990553374711961),(1729,104466155430061),(1730,65139919988403118505392991128179048454),(1731,7969817686545936883848),(1732,85770296393781),(1733,1044928033423794309),(1734,102763306790158905553362969),(1735,2576145827663652890332513010057222),(1736,118780098020886115820675078),(1737,1153061707843117231),(1738,13577312601638340780073),(1739,21103644591356310488466182758950109190),(1740,732894659137843769623208861734),(1741,17114661089),(1743,9371810785588483023006),(1744,123708011577501),(1745,106390084249006641368006681),(1746,106390084249006641368277017),(1748,76775054448051586435817497),(1749,118761685434439),(1750,118761684787223),(1751,11474424317879643684914),(1754,7221379650771543236786418746949652),(1755,11363649242107258019859),(1756,126035128867282862048190484),(1758,14093884494345342271571),(1759,1080987070234099776),(1760,102763306745121806009704468),(1761,20273120502715742820949517564985622553),(1763,864791195288018997),(1764,864783497632882741),(1765,972865490711134341),(1766,1085497816955330684),(1767,628946084066479762274191597721),(1768,1153061707440677054),(1769,1035913684591624245),(1770,1044931881915941009),(1771,732894659211671279963491057700),(1772,96768365985945),(1773,1035923583283822759),(1774,5152276789468475225108085965226110),(1775,141294761148480),(1777,127008022913177),(1779,108203214796077944535818278),(1780,7748648029806490263134401504665641),(1781,2576121065840700180619236724891689),(1782,140754602934335),(1783,8707655931444491165841),(1784,12886425725),(1785,1144045712898310318),(1786,1153061708514181295),(1787,1080963973643706393),(1788,869297544165146778),(1790,120409275457693),(1791,13208440776058035019814),(1792,6899875013320668119180),(1793,140200686084266),(1794,1153054008711389344),(1795,8458527403595487221965543755251732),(1796,14462706750640181534754),(1797,12483272757),(1798,140753059455129),(1799,693275741697817789794676293649),(1800,14093884496544902397999),(1801,38388006967746293205270566),(1802,141294761050176),(1805,12544200349672429264915),(1806,102762089264516544363667481),(1807,1157530665806987328),(1809,314474553079777633937912406054),(1811,131956831748201),(1812,963875881762865205),(1813,141300197212272),(1814,115461271246250208240582708),(1815,1855551774141546588),(1816,14362869846),(1818,124825944730198607066210326),(1819,1153027620029784240),(1821,93694961032856553415680025),(1822,6288022401116438231648126844182553),(1823,1008911878036652085),(1824,123158188236896),(1825,15033958496),(1826,14093884498192760496190),(1827,103367511400512091415044121),(1829,1080956273908154417),(1831,972895181216448648),(1833,131949784858689),(1843,1012660644244316802940464578564),(1846,1144046262788374705),(1848,42373848335333195429018140590027218997),(1849,2048741273108432178861027742785556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe24a1c943129d 0x36344dc4bf98356 0x272c39a8b490d9e 0x79c067878105ea) (w 0x26bc46689c11346 0x33460008643139a 0x22d2696c5a11b35 0x2ed466849439286)) (q (w 0x20dc47b4d318226 0x34b447bc3b11906 0x320e3498cd11a62 0x2ed4668c0011a75) (w 0x29b42504bb58226 0x23da6a9c86316ca 0x168c3338d5b898a 0x46418bb51aa6))) (q (q (w 0x20dc4664c838d26 0x40898aa91b92 0x41c641832b0d26 0x1042349c1131906) (w 0x26fc4a889a10556 0x104634988cb1392 0x320e3498ca1187d 0x1a8c208835b1285)) (q (w 0x30fc34944119906 0x1a9c61e44118822 0x1a4c25f84111906 0x15fc65986668823) (w 0x2aa46e48a6f119a 0x408984110656 0x12e435b44118d26 0xfd460a84a50d22)))) (q (q (q (w 0x168c33386930973 0x348415c457f8822 0x15fc348c60b0d46 0x10442d180010cce) (w 0x2f722bfc693097e 0x15fc00086a7044e 0x10442d18d4f0822 0x2c545c542278d26)) (q (w 0x2dd45a644119782 0xc441b48b8b136e 0x1cc40fc87550822 0x33c15582f50e36) (w 0x2df44d089c903ce 0x190c46589bf15ae 0x89c71380010226 0xa5427e80928823))) (q (q (w 0x15fe5b186990302 0x1042349c35b15ad 0xd6c1138693097e 0x24a208ccd11286) (w 0x1a6c28f89438bf6 0x12a256bca510d3a 0x334258ac0470096 0x12fc20885a710de)) (q (w 0x1a4c59944119a62 0x25446128a908d27 0x10442d6822716fa 0x139c0474b3399a2) (w 0x253c06787a4811f 0xd6c4a2894b1292 0x1e9659986410c7a 0x1a9455e85170afd))))) (q (q (q (q (w 0x334458a82270f4a 0x33444378bb5097e 0x10442d68bb5097e 0x15fe0838dc88823) (w 0x272a208c1130822 0x32843c084bf18c6 0x27045e589cd119a 0x411389a3019e)) (q (w 0x1e944948da88f4b 0x1e9620880011346 0x89c42f8c5d16f9 0x2cce20887a50d4e) (w 0x10443d286a711ed 0x1a9c62e8b7891ef 0x29643ff860296c7 0x2b3c34d85b904ae))) (q (q (w 0xbd41c88e03107a 0xd941a8873701c6 0x2d8c0678ced0f1e 0x1a9c11386410c86) (w 0x190e59984110f4a 0x33c3c08c631369 0x190c4cc89b11186 0x1e9435388f7162a)) (q (w 0x2be2321cb330822 0x2bdc5a480cf0f02 0x2ccc1138b8515ea 0x11bc35a84fc8f03) (w 0x2af428b8a310d32 0x89c3218781162a 0x89e20887a50d4e 0x1a9c11384bf1ab5)))) (q (q (q (w 0x231a113c4110f4a 0x12fc47b44fd96da 0x1a9c2d689290cce 0x89e20882270f4a) (w 0x2aa44668a6f106d 0x4113832b0822 0x44c11381070226 0x89e388820a8003)) (q (w 0x1f52208c63f12a9 0x190e00980150016 0x1fda35ac4610a6d 0x1e06009800b002a) (w 0x2c00980150fb1 0x560a587808017 0x1e06519804917f9 0x1fa23d2c42b1289))) (q (q (w 0x14007885f06b6 0xd4449647ff801a 0xd1444948f79342 0x21e643c892d86b2) (w 0x220a4aac4691971 0x26a2519c8890ca6 0x26a65e586530caa 0xaca537c2eb1311)) (q (w 0x57a159c9ad06b6 0x6cc570852309a6 0x2adc4c88989094e 0x185415984c30206) (w 0x225c45e865505d6 0x182c0008d3b0e1e 0x1946944aa98d6e 0x24c55bc0110012)))))) (q (q (q (q (q (w 0x129c1488185043e 0x12a40258b050626 0x430a41858206 0x199c2c084a895c3) (w 0x2bd62618103160a 0x16bc57a8e291359 0x2b8469d86530caa 0x195443e4aa99552)) (q (w 0x166c3334af59112 0x3643fa4af78d5e 0x26b408181371b96 0xd6c32a81b70046) (w 0x34ec3878897117a 0x2be65548ae10992 0x251a599c0d90fd1 0x194c32a894d0d02))) (q (q (w 0x2aa43578af912a6 0x2c142c08b1e8d03 0x194c32a894d128e 0x1a043338af912a6) (w 0x16065548ae10992 0x12c52387750125 0x168c68e8b5d0b3e 0x106c20f4681842a)) (q (w 0x8440d78b8c883f 0x222432b886c8d5f 0x195c32a89148eeb 0x195c3e94aa996ca) (w 0x195c48547d39a76 0x195c48d4af992a6 0x2be25b1cb670ca6 0x4f22c0c5810fa6)))) (q (q (q (w 0x36c02f87d38366 0xe84688898915f3 0x1c3c44b88bd06b6 0x1940494b658996) (w 0x1f4e03287d296cf 0xc4c10d80ff0125 0x2db61758a510622 0x2d9657082eb16c9)) (q (w 0x2dd606d80570279 0x2a3a5b2cb650b01 0x21c46df8b858d46 0x2d962c0800116ca) (w 0xe846888af916d9 0x1c3c44b88bd06b6 0x2d962d08b6495f3 0x430a84c315f1))) (q (q (w 0x21c257cc58116ca 0x45b28af91bc6 0x21f432c888295f3 0x294455b821e96cb) (w 0x2c141758313074e 0x1a4c57081030986 0x34b455bc58115f2 0x129a349c6930b02)) (q (w 0x2be625d85170206 0x160455b869315c2 0x2a9c2d18b828d27 0x1f4c2394ab795c2) (w 0x299401a83eb0392 0xfdc0348b51081a 0x1a8c0008b650b5a 0x294450a4b6d956e))))) (q (q (q (q (w 0x132c5b64a5185d6 0x2a9c55b800116ca 0x2db60008ab716ca 0x2d945b686a5154d) (w 0x93a55bc001156e 0x36025b2c0670592 0x2db655b8ae10986 0x2adc5b685ad1a9d)) (q (w 0x2812349c5810d26 0x33fa502c2d10366 0x22f4387835b021a 0x130c3334ab7912e) (w 0x168455b4b6d8b42 0x2ade349898107ea 0x1e9452a84e70ec5 0x387c2cb85c50822))) (q (q (w 0x22d44a58951129e 0xfd45b58ab716da 0x2b844c0867b0c7a 0x2df255bc5810d26) (w 0x2adc4bec97d06b6 0x2ebc6484ab78d26 0x1a8c35289b495c3 0x8fc5b584729707)) (q (w 0x366c206843714ca 0x221c45e806916a2 0x168c00084bf07ea 0x1a4c2c0835b1302) (w 0x197443e4981956e 0x6cc0494b8d90da 0x199c35184b8976b 0x260443889790986)))) (q (q (q (w 0x1a4c2c080010b46 0x196c4414581956e 0x16044be497990da 0x3f409c45818d26) (w 0x25f62658af48d27 0x26064e686551359 0x25844b6865511b9 0x2ff40248a79037e)) (q (w 0x2aa41a8836301c6 0x1a9c4c0800115ea 0x2ade032813c9553 0x10462e287bf0821) (w 0x373c0a1c1430ee9 0x1a9c35886b30cbe 0x1dd62c08aa90002 0x1dd44be84c30285))) (q (q (w 0x160435386b10d66 0x35f453041438002 0x12a4025831309ea 0x26a45b184c30206) (w 0x435381431466 0x132c61e41438b02 0x13d661f800115ea 0x427a88371719)) (q (w 0x13d62d08a8f187e 0xc4c58f83ff14c1 0x130c081866705d6 0xffe51989a916c6) (w 0x427a8979106e 0x180c31683d08eeb 0x14840498423037e 0x1a7408180ff0526))))))) (q (q (q (q (q (q (w 0xbac1898a7f0622 0x1044578462d872e 0x18f455385a709fa 0x2e745be84e70b1e) (w 0x199c3168af316f2 0x1dd400084f507fe 0x16040a187750996 0x2403286e28823)) (q (w 0x87c049846f0836 0xebc14480ff0c06 0xc4c53f83110486 0xe5c57c8bf105d6) (w 0x90e26481c31c1a 0x145c5a683f90a99 0x38340e1824315ba 0xffc3ba84110992))) (q (q (w 0x1604000814309ea 0x6fc0d680928003 0x90e25186a08287 0xebe10a875f0499) (w 0x26221fcc4710b39 0x34c0cb43ff940a 0x10460a480bc832f 0x128e0008aa5120d)) (q (w 0x103456a845916a5 0x19041f0802d0912 0x65e23a819689eb 0x13f606c80db0ff1) (w 0x160606c80db0fb1 0x1fd22cec0e51c69 0x65a316c0d901b6 0x26b44d088a90a0a)))) (q (q (q (w 0x1b8e50d868c832f 0x1d7e695870f1209 0x233a3bac1910a71 0x1efe55188ed068e) (w 0x25e6482835d119d 0x1d43fc497d9522 0x313414e83be9353 0x112c58e4a338d86)) (q (w 0x2a962828d6e9547 0x1f72554c0530465 0x34c5cf4add81b6 0x14144d64af189d2) (w 0xcec145821e95e7 0x75419d4af58632 0x2eac04941d58632 0x24a57cc00d0292))) (q (q (w 0x1145b34b1d940a 0x14ec1548c48969b 0x2bd25a9c3bf0462 0x69c0ad41d583aa) (w 0x68604f81a096c7 0x384429c85371916 0x2de61458dda96cf 0xc4a5bec33b0622)) (q (w 0x15da5c6c3151862 0x308a33ec6450cfa 0x298e3438a630bd2 0x4ca5cec1a71769) (w 0x24a5cfc0630366 0x2e7c0998bab834e 0x1fda5dac05d01b6 0x2e7c5d54bcb81b2))))) (q (q (q (q (w 0x2f2e06d8bca9757 0xaec0f982110489 0x2ed6002805d176a 0x2fc647d8359113d) (w 0xd261a48345111d 0x2852612c0d31a7d 0x93c186896708e2 0x3fc03482c3049a)) (q (w 0xaec1648092861b 0x32924b3c1f1048a 0x116429e4a158a06 0x30f6050853a9863) (w 0x4e409b80a513d1 0x164c6224c3f8206 0x51c5b14c458aa2 0x317604a898896c7))) (q (q (w 0x26fa641c16d092d 0x4944e44c9186b6 0x324471885af06b6 0x268415587909943) (w 0x32964ce899f1336 0x240c47f812511f5 0x169c6528ca11202 0x1032650c4cb030a)) (q (w 0xe745a6809308e2 0x1c3c0cb8acd16fa 0xfdc159835b0962 0xace175860b0cce) (w 0x2b04447839f1639 0x37c44be835f16fa 0xace17582b3120a 0xacc58ec7a511f1)))) (q (q (q (w 0x132c0c28ca116ba 0x132c57582b38442 0xd5c1ff88e695d7 0x26b407184b1032e) (w 0x223a0cbc35b068a 0x37c44be835f07fe 0x2d741758197120a 0x2bac26582b30b42)) (q (w 0x20545b34197963a 0x1a3457e8a190f56 0xf0406b8b8d01ca 0x12c46f88897117a) (w 0x44c0c289470a0a 0x23bc41c89410996 0x25444a284e70cd2 0xffc45e4185832e))) (q (q (w 0x16845ae8df1112e 0x23bc41d84cb030a 0x23f20c2c19712a2 0x390a0cbc9b706b6) (w 0x36409c4185830a 0x36c1ef42b381f6 0x40c61f8b1f1506 0x2bae022813887ff)) (q (w 0xffa152c5e30549 0x29921ffcc3f01b2 0xf745a8430d861a 0xfdc09c8a8301b6) (w 0xc345ae42b38566 0xfdc17582b30b5a 0x1a4265818507fe 0xdc1f642b3830a)))))) (q (q (q (q (q (w 0x148c1278a0f0832 0x129c04180ab015a 0x40c09d85ad13d2 0x72401a8a64861b) (w 0xfdc55385ad16a2 0xacc0c284cb061a 0x2a220e4c18500d2 0x1a040e442b38b52)) (q (w 0x31ea0c2c4cb030a 0x27c440785770c8a 0xc3605f8bbc8393 0x241a1eec4591c9d) (w 0x6160c283ff9a76 0x1a064f7880f1bd1 0x27aa544c3e50ad1 0x2c7e181830501e2))) (q (q (w 0x12225b3c09d1879 0x358c5f785370852 0x363a5dec19f0dd2 0x1dc261ec669199a) (w 0x111c1f94c3f8ce2 0x328607e8410888f 0x14da599c0db1665 0xc020d0c5390342)) (q (w 0x2a1a652c03f0082 0x6445de4a878322 0x19cc2f785e316a6 0x1a2434586470ce2) (w 0x328606c8ca0977b 0x1632659c09b0a79 0x7e432486870bba 0x2ea22c6c301060a)))) (q (q (q (w 0x15dc5de85b107c6 0x205462585690af2 0x29a438487b30ea2 0x1d044f7873d13c2) (w 0x2ec42a8873b0e7e 0x33461b982030b26 0x29a45a184850ad1 0x2ec42a8873b13b6)) (q (w 0x3942c645698b26 0x14a2c6c3f5177e 0x1632029c23b194e 0x2a222c6c80f13de) (w 0xdc2054a8983d2 0x27cc5444ca794ca 0x1bbc1f78d0d0af2 0xba407280f50956))) (q (q (w 0x80c2498b0313f6 0x355a255c5510b26 0x17bc57f8a890552 0x164c2a88b030c56) (w 0x1ca415a4d2986e6 0x1ca6050807f156a 0x358255ac20317e5 0x6445974d2d87de)) (q (w 0x19cc2f3819f18fa 0x29a4344868b077e 0x1edc3d6880f0eb6 0x302431141918f56) (w 0x34fe42088ea9a63 0x20543454d4f830a 0x354e5d885e30e7a 0x4e0a48d430025))))) (q (q (q (q (w 0x7ec1c9869f17c1 0x284c5a189cf03fe 0x1cc439e8a191b32 0x165c0c884330e32) (w 0xb7419083730556 0x1c244ea419188ea 0x1a2c40d88170e86 0x1b9a1c9c3730bc6)) (q (w 0x1c245a1867d1742 0x1cec39f89db14d2 0x80c5d885930aa2 0x14aa219c1e705ba) (w 0x1c2410185950cfa 0x19f639e88150e7e 0x273e1c98b6d0b5d 0x263c4d684b10321))) (q (q (w 0x79c1ad896f10ba 0x28020c8c9cf1922 0x139c39c881313ee 0x1adc0c889050cd2) (w 0x33420c8c3730c16 0x79c19083730ad2 0x166c1fa8cfe8ad3 0x26fc2b489c5139f)) (q (w 0x8c0c889c9030a 0x21744b7834501c6 0xd6c1ab88e7131e 0x1eac40a8bbc8ad3) (w 0x1a0439e87510f0a 0x12c419083731762 0xefc1f987da93ab 0x1af4154819f0ece)))) (q (q (q (w 0x39ca3edc321163e 0x1f6a58fc0d507ca 0x204407880f303f6 0xb74190837318c2) (w 0xef40fc8aa881e7 0x2d4c2c586db033e 0x19c433985dd0eda 0x1a2434583ef07e6)) (q (w 0x1ecc3a88815154a 0x27bc39e86cd0f32 0x2c7c079873f0e82 0x27142cd89bf03ce) (w 0x26b4258847513aa 0x21744c789c90ad2 0xdcc089835b12de 0x27ea079c1910642))) (q (q (w 0x206c1f7874318e2 0x241447f87391bd6 0x9ca2b4c32106e6 0x17c653840d0c5e) (w 0x1f7403a83f516da 0x240c467859b0046 0x16f40718ca11202 0x27dc1ae86790696)) (q (w 0x19a427387391026 0xdcc2658569120a 0x15a66a780f30322 0x12242d384591701) (w 0x139c25884750a6e 0x1eac482890311f6 0x15bc34083f70f0a 0x2e62317c32106e6)))))))) (q (q (q (q (q (q (q (w 0x14dc2448aa508b2 0x166c25884750a6f 0x1ecc480890311f6 0x204c40c89e10f32) (w 0x18bc48284e70e72 0x132c0c880f30ad2 0x26fa079cd4f06e6 0x64619083730866)) (q (w 0x132c0c88ba51389 0xd6c4d6835b09fe 0x28a431541918a0a 0x178c2ca852b0cfa) (w 0x170c2e78ba88ad3 0x27dc38486791852 0x164c255873b0e7e 0x139c41688f111fe))) (q (q (w 0xdcc08989050cd2 0x12ae28484ff0642 0x12ac27f8ba51201 0x64447d84cb0322) (w 0x2c746a780f30a0a 0x223c1ad88a881e7 0x192458140f381e6 0x298a0c8c67d0ad2)) (q (w 0x27c44078a070c8a 0x11543a8845d08b6 0xaac2828509077e 0x5f40a644ab8bc6) (w 0xd641af8904829b 0x208a079c0f302fb 0x306a2b4c81b0e86 0x31dc1df462b818a)))) (q (q (q (w 0x19f65bb8c608c5f 0x2772079c0f30441 0x115c411468183b2 0x27560c88d528fb7) (w 0x28b44ea8b6d1299 0x275645a890b11de 0x19e4514c5c51295 0x251c722881313ee)) (q (w 0x61430586b713aa 0x25144a884e70cd2 0x2ec460949d581e6 0x1ce440d87431046) (w 0x2534219894a94c7 0x2aa607284a68867 0x298c27f8ba50865 0x254445a890b1b8e))) (q (q (w 0x2514265818511de 0x169c29b443381e6 0x20644f087990f66 0x12c423a8e451026) (w 0x253c21989470a0a 0x132c4a884e713aa 0x722219c0f3128a 0x2e845a141c98bc6)) (q (w 0x15b424281a08a6f 0x1cdc52a87b31686 0x19e440688071016 0x252c0f385970b8a) (w 0x139c33488391282 0x32ac52a8c7c93ab 0x289433c82ad100e 0x252c0f385970b8a))))) (q (q (q (q (w 0x25044ea85030d06 0xe0c1c28839127a 0x22d4334836509ce 0x251408988ef1216) (w 0x3cc4a881850866 0x29a429b86e693ab 0x15440f382dd13b6 0x36b461445378b26)) (q (w 0x14dc39d87c7060e 0x14de16e82030b26 0x252c29b89cf1299 0x8c4ea894f0996) (w 0xdf449188b5117a 0x371c1b288950866 0x242c4a289510cd2 0x314a29bc0f3030a))) (q (q (w 0x24942b9894d0b36 0x2bf440787f1154a 0x12c423a81a10f56 0xd9429b89470a0a) (w 0x20e44a0811305ba 0x242c2198383070a 0x25442738669030a 0x3cc4ea894f128a)) (q (w 0xd02079c0f311de 0x208a0a6c33b029a 0x6164f7880f0f1a 0x165c33c87011759) (w 0x6046cf41a18b8a 0x6441c944338682 0x26da0c8c32106e6 0x3cc72143939c7e)))) (q (q (q (w 0x14de15d8e0081e7 0x1a2a380c5e30b05 0x34623c6c44f089a 0x28429e49cf81aa) (w 0x18ba0cfc19f077e 0x1e345f78771150e 0xad2317c4e50d16 0x2a1c2f183bf16ce)) (q (w 0x1e345f7862f0e56 0x2844248462f8d16 0x1cae06a83e5139e 0xefc29e827b0e51) (w 0x1dc628487748e53 0x3541f28a95139d 0x1f4284862e81ab 0x168c5ae462f89ba))) (q (q (w 0x2b542b584888eeb 0x364349456b94aa 0x18b43498a7c93ab 0x25f415981f303e2) (w 0x2a9c03485ad0d6e 0x22a442f80f30996 0x95c0a483409423 0x1745d587f514c7)) (q (w 0x4343168139026e 0x1f6c072897d10be 0x28441a289ad01c6 0x353c18d83731152) (w 0xd641ad80f30996 0x7cc4ea87dc8fb7 0x1adc16582b3153a 0x25e455380690b5a)))))) (q (q (q (q (q (w 0x1f6c44784cb12f3 0x1a46784a1181e6 0x204c0c489e11696 0x141423a8e45149a) (w 0x353c1b98a1111f6 0x241427386690996 0x24141af80f30fb6 0x1a4c3fa47db8fb6)) (q (w 0xacc0f981f10c5a 0x2a9c03486b7117a 0xd6c1ac88a9135a 0x223a349c4b101e6) (w 0xd7c07988fb12f2 0x1f6c2588693120a 0x27543f446938996 0xb2c1598a9d03e6))) (q (q (w 0x1a42d686b7117a 0x3cc2658895154e 0x24a3edc3c10d26 0x29f41fb8ba30b3e) (w 0xacc50281f3194e 0x2a9c03485ad0d6e 0x225c45e870f0046 0x1a4c265883b0fb6)) (q (w 0x3ce34988ef01e6 0x3ce07988f90f4a 0x7c60f8820f0491 0x178c4f8880f1aed) (w 0x1a4e1ad89b68b3f 0x3cc47e80f30725 0xe4e3b383f281e7 0x1ef219cc3391605)))) (q (q (q (w 0x3cc69d43938726 0x1f6e22c8a0e8f7b 0x3ce07987bd120d 0x1b4c6db80f7056d) (w 0x1bfc15b47bd8e6e 0x386c53880f70e6a 0x141437887bd0f1e 0x6743b885391466)) (q (w 0x21ca3dec4b7019e 0xf641ea89591622 0x19cc281868887b3 0x1e4646869e90e7) (w 0x1af436b86ef00aa 0xb841718b1107ca 0x7c6a646d78c9e 0x193c17082e31622))) (q (q (w 0x1bd4646868a8ddf 0x19c46b18bef04f6 0x9ec5f446f589ca 0x1bd43a3868701ee) (w 0x1b5e36b86ee92f3 0x27560968d5f077d 0x281632386710d89 0x3302394c7290d0d)) (q (w 0x1a2c338827b0c5e 0x137427284b70d12 0x1cd43d9872d101e 0x6743988755077e) (w 0x1a1c6c782b48c5f 0x8b43688d630e46 0x4b41df827715c6 0x203c37f87550606))))) (q (q (q (q (w 0x1cb439a873113de 0x2e1c1df422d86e6 0x1a1c40d875b0e86 0x283e33883730bda) (w 0xc0c34385e90411 0x82633889ef101e 0x38743b886470e51 0x33c639819d0652)) (q (w 0x28464ed8e068bd3 0x1a1c53ec5091b1d 0x29c43248adf09ca 0x4b2543cc7305ea) (w 0x35c254acb190dae 0x359434582a10a52 0x116c29e45298bc6 0x2545374b1f89ca))) (q (q (w 0x2d761f1849096a7 0x67a4ecc9d90569 0x1bec10487af17de 0x12dc571812d0dee) (w 0x4b2104c07b033a 0x745724b678dde 0x35b41df812d055e 0x1e3c39b8b4096db)) (q (w 0x12ae2ca84aa96ef 0x1a2c228811b0c35 0x359422d86710c8a 0x46e2f185910a56) (w 0x1bec3e284ed150d 0x1d5440789db13c2 0xaac5c587510ea6 0x21744b784b7019e)))) (q (q (q (w 0x31ba228c32906b6 0xbd4398811b0542 0x14ac32485910bc6 0x14a44f18d6c8237) (w 0x16f42ec84271aca 0x7644ba8a0904b6 0x2d4c4c482c90236 0x33c305852b0c8e)) (q (w 0x21744b7819d096e 0xca41ad89bf131e 0x1dd41fe813e8237 0xff610a85a31a3a) (w 0x1c2458c8b3f0aed 0x46c40d88170da6 0x16bc2f185910aa2 0xd6c06789bf07fa))) (q (q (w 0x88445e83290ffe 0x3cc305861508a2 0x17a4272822c8237 0x1b3c3d9875518e6) (w 0xb7419487350e62 0x67425b8a4301d6 0x1eac29e422d819e 0x2c9c5f7859f08b6)) (q (w 0x14ac338867307e2 0x82459745298b22 0x1dd6386819d1ada 0x1dd43a889ef0cf9) (w 0x1b1c3b38529138a 0x34640ef86bd0d82 0x25bc1168b41137e 0x3ac073898f10ba))))))) (q (q (q (q (q (q (w 0x33c0ce84b71486 0xd6c16e8bff135a 0x73418145298652 0x1b4c3a18b4116da) (w 0x14a440d875b0e6e 0x46c42082dd1486 0x25bc4c7835708a2 0xca41ad84b7033a)) (q (w 0x225c0798615019e 0x3cc549411b8d26 0x27946398c7c88a3 0xbd439a87330d9e) (w 0x14459786c31172 0x26fc2cb8b25009e 0x25bc0ce84b7019e 0xca41ad898f10ba))) (q (q (w 0x14a61ad822109da 0xadc6f387090df9 0x16bc07281f90bc6 0xff44df83130622) (w 0x182c07983b50a52 0x11441ad891f0ffe 0xdcc1b4837706ea 0x46e38786930236)) (q (w 0x2c421fec0f30c29 0x13c1f2812d1646 0x1146067864f1172 0x154c294c4790fe1) (w 0x13945f789791ac6 0x1bfc3d982b70f7a 0xbd43968735101e 0x33c5c589bf08a2)))) (q (q (q (w 0x1b0c4b7819d096e 0xd6c42e898f0dd2 0x114437746158652 0x1bec17a84e5025a) (w 0x1d544ed89e11422 0x33c36186150ea6 0x21744b7819d096e 0x1856194835b131e)) (q (w 0xaa43e289ed1715 0x2fac027812c8ddf 0x1cb439a89ef0dfe 0x67430a82dd1682) (w 0x1bbc1ad898f12de 0x13b419480cf096e 0x139464d461586b6 0x2b7c526877f1032))) (q (q (w 0x1dd625b864908a2 0x31cc5de8231187d 0x1b3c3d986890d16 0xbd43968735101e) (w 0x12dc06789bf0eea 0x263c42e896f033a 0x2d9a118c32906b6 0x204c27286d313c2)) (q (w 0x192456f8a4d1036 0x67425b80cf0652 0x276c56f82f48eeb 0x25e63a88753101e) (w 0x8c24f1c0eb1485 0x13b4067832912f2 0x1bbc1ad86150a12 0x8c619480cf096e))))) (q (q (q (q (w 0x22e434385ed164d 0x284417a84e50c92 0x13b44f08c7313b6 0x203c37d812d009e) (w 0x2e2c3a887530eaa 0x12dc0678231053a 0x263c42e896f033a 0x3da118c32906b6)) (q (w 0x2d0417a82b705c6 0x25e44ed86fb0a0a 0xad45c587530eaa 0x1b0c36886f10e46) (w 0xd6c4c7885d019e 0x203c11645ed8652 0x33c1948b410e5a 0x204c1f28330845b))) (q (q (w 0x193c56f87751172 0x18bc3b84331896e 0x1cd437f86cf0f66 0xad4393833105ea) (w 0x17b428489791716 0x21744c784b7019e 0xad6194835b12de 0xadc096842f0dad)) (q (w 0x206436989e10f66 0x193c343881b1026 0x12dc06783290c92 0x1bd42f44331833a) (w 0x1b3c3d98687056e 0x1cb439a880f0dfe 0x2e2c13d833105ea 0x263c11684b7019e)))) (q (q (q (w 0xca41ad896f10ba 0x139454a407d80fa 0x284437d87b305ea 0x1d543ac89db13c2) (w 0x2cc15a807d0ea6 0x262411f80950fea 0x12dc067822d123e 0x8c4c7885d12de)) (q (w 0x16a40ce834501c6 0x1f6194835b1392 0x22f44c480670565 0x134124422d912e) (w 0x1bec181812d03f2 0x9263a8875513de 0x1af4363870d0411 0xc0c0e689bf03da))) (q (q (w 0x2b8c09686f713de 0x39c4c7885d12de 0xb2c0ec82491486 0x6741ad89c90b52) (w 0x73619480cf096e 0x2fbc36381df137d 0x205409685e9003a 0x1cf44f086ff0f66)) (q (w 0x9dc408873b0e82 0x2e2c0e689d9141e 0x290c4f180e70492 0x764176822d1082) (w 0x8842d482cb00fa 0x12dc06780f30462 0x263c42e896f0ffe 0xd5c194835b1392)))))) (q (q (q (q (q (w 0x6741a280e3117a 0x1f644b811b07fa 0x3942cc856f15e9 0x154c29480f6839b) (w 0x13945f78aa51ac6 0x7342c987bd1546 0x39418c81f9046a 0x1bfc3d986cd056e)) (q (w 0x1cb439a873315fa 0x12dc067832905ea 0x26fa0e6c6e9044a 0x82642e896f08a2) (w 0x82417a8a5b0399 0x33c62686f10f3e 0x263c42e896f096e 0x6741a280e30046))) (q (q (w 0x247c1ba837706d2 0x3174194835b06e6 0xdcc48f834501c6 0x7361ad84ed06b6) (w 0x73411085a917f5 0xda41b983b5123e 0x1ffc44b88bd00fa 0xd14071835b1392)) (q (w 0x282203ec11b07fa 0x1a4a08dc98905a2 0x17144cd407d80fa 0x82634f812a839b) (w 0x253203ec07d0f49 0x14ac25f84ff174a 0x33dc32389470d12 0x29f4344422d8916)))) (q (q (q (w 0x12dc11642318d0e 0x15436d8782845b 0x4b404d8c9d08c2 0x15da124c4b70a7a) (w 0x172c6c742b584fe 0x9e0278026856f 0x1f4467185ef0b31 0x9c45c86bd0d86)) (q (w 0x1cdc17a82e105c6 0x10c421a84910f1e 0x33c50887170ba6 0x30544a640278b62) (w 0x9c2e78c230bde 0x140c2848947056e 0x1a243a385dd0b62 0x20e449e89410d0e))) (q (q (w 0x204c334880306c6 0x139c50886f90f8a 0x2542013c0cf096e 0x5a46d143319452) (w 0x1e0c35a43fd8a12 0x1d12218c6e91846 0x157459384911172 0x8cc11a8503009e)) (q (w 0x10c413c827f1c22 0xff44a585c30b9e 0x25043e280270662 0x19a44018839127a) (w 0x204c3d687170df2 0x15fc4a884e71422 0x21c40678949096e 0x28a4401402781e6))))) (q (q (q (q (w 0x25242bf89510cd2 0x242a027c0f310e2 0xa044a688111136 0x252c2e78c230bde) (w 0x18d422c853d0336 0x1a1c34485dd0b62 0x16f43348839127a 0x2ddc63943318b52)) (q (w 0x1cba21aca3f0e9a 0x28443d6819b1966 0x114606784b709ce 0x424049823f0fd1) (w 0x34044a3831317a6 0x9d41c182831216 0x170c2e78451086a 0xcc41b483fd1296))) (q (q (w 0x13c4a78a5d0b52 0x1eb44098027116a 0x25044018a110e76 0x33c41d8839127a) (w 0x8c1b183510cd2 0x139c44b870f117a 0x15fc43884b712a2 0x8b2013c0f31292)) (q (w 0x36e4403881315aa 0x139c33484b70cf2 0x8b60f3894a809f 0x13e0678a29009d) (w 0x1de459785eb1299 0x129436386bd07ea 0x11e40cd818f09fe 0x1a1c34484bf08ee)))) (q (q (q (w 0x204c3f88ad50492 0x200440386f90f5a 0x36e44a3855b07c6 0x250467d8ceb0cf2) (w 0x19a425b8839127a 0x2cc0f7427589ce 0x201403a84cd0fd2 0x16f42e1826d04e6)) (q (w 0x252c0ef81ed04ea 0x8b445a8a5d15de 0x24f44a0804f129e 0x8c1b180cf1072) (w 0x76444b870f117a 0x30aa027c95105da 0x171467d89470b5a 0x182c11688b51296))) (q (q (w 0x251401389510cd2 0x1f407988711292 0xa0c13e85b48167 0x1af43638b2f0ef2) (w 0xff423b84790336 0x1eb43f88ad50492 0xf8c40088070df2 0x33ac33c8db90ab6)) (q (w 0x7be2738669096e 0x16f41368dfd1009 0x22d452e8aef03de 0x252c0f381df03da) (w 0x13c1b480b3129e 0xd8c01381d905da 0x254444b88bd0e1e 0x25244a280cf0afe))))))))) (q (q (q (q (q (q (q (q (w 0x21c44a0893d1072 0x1012013c0f300fa 0x29941f6806b0152 0xfd45c08488809f) (w 0x24046778647097e 0x1414255823111f6 0x14e422c845b08ba 0x27843d98a150a7a)) (q (w 0x1d443a98759101e 0x23d4478882d1456 0x392c196819d096e 0x2402035c903044a) (w 0x19c466a407d840e 0x1df43bd879d0da2 0x10b42b540a988c2 0x8c405440b38852))) (q (q (w 0x11dc36f87ac83df 0x308c51f8d630a72 0x9266868bea845b 0x7fc11981170601) (w 0x32741ea81ee84db 0x328c3c68491168e 0x203c4f086fb096e 0x28543a887530eaa)) (q (w 0xefa0f7c4b70a7a 0x9d6157845d1472 0x2fac12486491b09 0x1dc439442ed8f1a) (w 0x1a0c3d98da48663 0x165c33c8a251016 0xff627386690b8a 0x2ce2e780b30ec5)))) (q (q (q (w 0x139c334853d08c2 0x28fa214c6e90f06 0x5042e785c309a2 0x27844fb8e1b0cf2) (w 0x1c0c21487ab0f5a 0x139c33484b7165e 0x2c9c307812a88c3 0x10a42e785c30136)) (q (w 0x19e2255ca150a7a 0x171411884cd9542 0x19a4526850304ea 0x203c4fb86368463) (w 0x9d633487510ea6 0x12ae25b84e70955 0xa74268c42911fd 0x23d44168b8b033e))) (q (q (w 0x19e42ee8a8a89db 0x1d4c40789f70d0e 0x13b2294c6690ea2 0x241427388af0c16) (w 0x156e43584b7033a 0x174c255807b0151 0x386c33c85b1085a 0x27844fb86fb0d0e)) (q (w 0x1d443a98755101e 0x23c4416853d0ab6 0x1424281835d11ea 0x139c0ce8a4d0a0a) (w 0x2414334886b096e 0x118447f40a98c16 0x2e2c154829d0957 0x20b405487b70eb6))))) (q (q (q (q (w 0x14241af88f511e2 0x139c0ce8a4d0696 0x2414334886b096e 0x13b2054c8af0c16) (w 0x182c3348a4d0a12 0x12dc0ce890509ce 0x9b40f744ed90d6 0x34a467085f100f6)) (q (w 0x10b420985d30fbe 0x1c6434386790b62 0x27c44078a6913ee 0x1d443a9875513de) (w 0x23c4416853d09da 0x1424281835d11ea 0x12dc273819d149a 0x182c482866910d6))) (q (q (w 0x28fc0668c9680f7 0xaa414e85b105da 0x27dc3438b8b0cf2 0x27bc407875b13c2) (w 0x1ec3d587b70f5a 0x23c441688af0152 0x2934284850311ea 0x21ac25b84e7033a)) (q (w 0x2622054c9050cd2 0x18d4304825b1bde 0x27dc10a86790b7a 0xcc440d88130bb6) (w 0x140c29e84590a52 0x894334819d149a 0x24a0f7c2ef0596 0x9ec4ec8095109e)))) (q (q (q (w 0x203c3ad86871716 0xbbc0f787ab0f6e 0x19a40ce8a4d0a12 0x7be2d482250c16) (w 0x9dc3a18aa90601 0x67c19889d91036 0x14f422c85291716 0x2934284850309fe)) (q (w 0xb2c112860b0cd2 0x10444fc87dc84db 0x4b409580bf01ca 0x9ec2de89d90132) (w 0x27dc3438b8b0cf2 0x1eb4407875b0da6 0x20b413687ab0f6e 0x23ec28488f511e2))) (q (q (w 0x21ac0ce8a4d0a0a 0x182c01189050cd2 0x9b646782cb044a 0x16a40f788eb097e) (w 0x20b441786b70152 0xd7446788f511e2 0x23ec1af888f0ebe 0x139c0ce8a4d0a0a)) (q (w 0x19a4079886b096e 0xaa425540a9920a 0x1d6c3438b8b04f6 0x20b43d587b7101e) (w 0x14241af88f511e2 0xd2c25b819d149a 0x139c035860b0cd2 0x10a2154c86b120a)))))) (q (q (q (q (q (w 0x139c5c5819f053a 0x9d442782be833f 0x20b441788ff033e 0xd74467850911ea) (w 0x19a4526850511f6 0x14f422c806b0c16 0x67448284e70552 0x23aa0cfc86b096e)) (q (w 0x1ac154819f00f6 0x21ac3af84e7115e 0x16a4319407b920a 0xa642de89711206) (w 0x1a1c5c586790bba 0x1eb4407875b13ee 0x23c441687ab0f6e 0x67e482866911ea))) (q (q (w 0x9d42de84cd0661 0x240c2d482cb0c76 0x116447f80b30462 0x1ec112819f0a7a) (w 0x140c28488cf0152 0x23c44168a4d06ba 0x21ac0ce84b711ea 0x2414273866901e6)) (q (w 0x23fc62e842880f7 0x24144be835f111e 0x182c47a882d105e 0x1b9402882328153) (w 0x3dc18c86f303f2 0x383c25540b381ca 0x23c441684930166 0x23ac0ce84b711ea)))) (q (q (q (w 0x45c0728b588467 0x141423a8cf7092e 0x67425b80a884eb 0xdb4071837506ee) (w 0x1342054c37311d6 0x23ec5e98093012a 0x20b44178da50a0a 0x182c0ce84b711ea)) (q (w 0x392c1fe88fe853b 0x12dc13a42a99206 0x8b4382814084eb 0x383c66685c10dca) (w 0x9d447d80b30466 0x386c33c835f076a 0x1b4c38e89e113ee 0x1eac3db87ad15fa))) (q (q (w 0x12dc47a88f1105a 0x24142738669033a 0x23ac1ba837706d2 0xaa2059c36d06e6) (w 0x21ac45780b30152 0x317423040a9920a 0x2c64064897d111e 0x240c14e87b70da6)) (q (w 0x7e410a89011c26 0xc4417788ff01ca 0x23ac07180a90626 0xdcc1b6837706ea) (w 0x20b4417807b06d2 0x21ac0ce88f511e2 0x1ee48284e701e6 0xcb4054c107115d))))) (q (q (q (q (w 0x3cc435807b0167 0x50650d8ade80f7 0x17742de84cd0d0d 0x8b633486390c76) (w 0x19ec1d8802700f5 0x8ce70d86c080f7 0x27846dc85630921 0x28ca13acb190df2)) (q (w 0x201c3ad8ad50466 0x2c7a119c679101a 0x19a41188ccd146e 0x2cc435423189ce) (w 0x12dc27382748167 0x19e42af823a84eb 0x1be437e89f70d9a 0x36445978e0f00a2))) (q (q (w 0x12dc27381dd04ea 0x20b433483b511fe 0xddc1ba88f511e2 0xc4c072831103f2) (w 0x9d61b988eb06d2 0xb0c0498b390fb9 0x2ec4178bd30212 0x23fc7098e530b52)) (q (w 0xbbc58582151202 0xc4c0fc8275115e 0xdcc47688eb0622 0x1ec0ec836906da) (w 0x9c059886b09ce 0x2ee1d8867b01e6 0x16f40f481dd0465 0x262408d88ff012a)))) (q (q (q (w 0x20bc41684e703b2 0x12dc0ce88f511e2 0x25f4695835f111e 0x10cc19e41098cd2) (w 0x42425f84a7144e 0x2cc695807b00d6 0x141447d850909fe 0x67425b80bb149a)) (q (w 0x139c33480f310d6 0x1ae33d83b1004e 0x19840cf8c310459 0xb2c0f788eb04da) (w 0x23fc1188e530b52 0x140c47d806b115e 0x34ac4be85050a12 0xd7c1ae8a4d111e))) (q (q (w 0x139c33480b30176 0x23d4478882f105a 0x9c43584b7033a 0x24141d8867b01e6) (w 0x1ae1d8867b004e 0xe203dc199165d 0x1ac47e40bb887e 0x1ae33d83b1004e)) (q (w 0x4260f185c9052d 0x67e1d8857f10d5 0x15d20eecb491205 0x303a0f7c3d707b6) (w 0x16442e286690776 0x4f407f8b4c845b 0x8c626381af026e 0x8ce48283271195))))))) (q (q (q (q (q (q (w 0x9b647f822d03b9 0x23145a4822d1191 0x8cc1d9826d064e 0xc9c463426d80d6) (w 0x2b72136c26d1202 0x1b84537427581b2 0x9d41af888e853b 0x337410d82310553)) (q (w 0x171463385dd1816 0x240c7258cef0b2e 0x19a4175832711fe 0x132457b856f0466) (w 0xecc136822100d6 0x1abc18a4233833e 0x8c2136c4c90206 0x37641258035050a))) (q (q (w 0x1a45a88ca714ca 0x9b41fb84c90b5a 0x8cc0cf806b05d6 0x4fc057841e84db) (w 0x32dc1268e6d1b16 0x2a3c0348c0b027a 0x319425085a3036e 0x9b417582150992)) (q (w 0x67c035867b0762 0x18c09e413f8466 0x371c51688ae833f 0x41c119c13f0762) (w 0x241418d891e84db 0x23fc18d891885db 0xcc411682ec8663 0x2472116c3b3027e)))) (q (q (q (w 0x246a1ddc9030636 0xeec11689010636 0x8cc09f806b18ca 0xec469f422d84da) (w 0x6bc154813c84db 0x13244178213041e 0x18841f687da841f 0x205c09e87771b16)) (q (w 0x181434381af0836 0x161c14c85dd15b2 0xc6c417820f049a 0x1714334806904da) (w 0x168c19883bb05da 0x19ec2648af70466 0xecc09f822d0c2e 0x3e4049413f80d6))) (q (q (w 0x6bc09e813700c6 0x8b61f68406841f 0xcb419481130151 0x24a09fc13f0467) (w 0x9b62d582c31baa 0x2f608281450179 0x416155879116b5 0x16bc48041459ca6)) (q (w 0x5161d881450553 0xec444b80230c59 0x3662176c2a511ce 0x7e418dcde716be) (w 0xbb4118839d0622 0xaac2f1834501c6 0x24144e489c5137e 0x4fc0358145110e))))) (q (q (q (q (w 0x15320a2c22105d6 0x11bc663840f0cbe 0x2340d580931882 0xcc138827304ae) (w 0x1fd401a8029005e 0x151c5c684c5016e 0x117c0c68454805f 0x124c628877f0d86)) (q (w 0x2543fa8a3b0032 0xe740d5809315f2 0x804523831106d2 0x151c017831b03f2) (w 0x239c2de85c7112e 0xa942a88b7103ce 0xec41758527137e 0x38c2f185950226))) (q (q (w 0x25bc42e82ab1a46 0x41448280cf131e 0xbe0a2813f00d6 0xbc046ce531391) (w 0xbe11083b10552 0xaa41d881911a7d 0x8840178e530762 0x27140c8891e820b)) (q (w 0xbc08288cb1392 0x13dc27c8012805f 0x32245178c9e820b 0x64602886ba828b) (w 0x14a118cdfd1971 0x171433c880d0e3a 0x16d45348d6680a7 0x31b42a987e30fca)))) (q (q (q (w 0xdb41558d971b1e 0xdd41bb8b2f0e3e 0x14c27784e104e3 0x23fc2e288f10b2e) (w 0x24c04a8c4d16e6 0xc4407f81f90436 0x19a443582eb0626 0xd7447583690556)) (q (w 0xdcc017813f06b6 0x36c1af882080a7 0x24c0d78057027a 0x3ec10d82190e9e) (w 0x1324189831101fe 0x14c01d881d1062 0xbc035836906e6 0xf4020823a80a7))) (q (q (w 0x1894645809f0346 0x1d6c38e8777077e 0x20044068809101e 0x19e41558c670bce) (w 0x4140ae42ed8cd2 0x5243ee431b8292 0x8c0b1815d00ea 0xbb42cb88fe865b)) (q (w 0x8c13a832d09b6 0x27fc44781b7119e 0xd741a5835f01c6 0x149c0298c8706b6) (w 0x14e143813f00d6 0x5160a285971305 0x19a402988bb0556 0x47464e819080a7)))))) (q (q (q (q (q (w 0x123a01ec03d0242 0xf8c6c886bd08f2 0x1440c88b2f09de 0x32f411d8ca90c4a) (w 0x1c7456a8a550eee 0x165c40688071012 0x1fc0288122823b 0x39438687111b22)) (q (w 0x7e465483190416 0x201c08e86d314aa 0x9c2090c597101a 0x333433c84e118ba) (w 0x20b44be888f0242 0x149c2cb88f1105e 0xaac2b7813f00d6 0xdcc1b4866906be))) (q (q (w 0xedc1ae837706ea 0x27fc47f836d01c6 0x14c017837311d6 0x1fc113811c8243) (w 0xefc654818d0332 0x2034403875b14aa 0xefa08ec5970556 0x117c0c686251a4a)) (q (w 0x20bc1558c5d147e 0x23c43b7877b105a 0x474666867909c2 0x165c63385e10bce) (w 0x20b44be888f11fe 0x4fc035852711e2 0x19a41af82ab0ade 0x27fc17b834b01c6)))) (q (q (q (w 0x47601780530242 0x6340cc8249165d 0x1d6c38e83bf197a 0x48e400880d13de) (w 0x1b0407382e90609 0x27bc53483091952 0x6462cb87510ea6 0x89e1ea83db0ac9)) (q (w 0x1fc388820b0246 0x66401e823b0082 0xefc6548625031a 0x1c7456a8a550eee) (w 0x203440388090eb6 0xaac09f806b0a4e 0x32ec22f403d8b2e 0x2c9c389877d0322))) (q (q (w 0x1ac29387790f3a 0x138466685e1027e 0x319c2f3803d0cf2 0x32a43aa87190cd2) (w 0x1ddc312875314d2 0x1fe15585970eae 0x89c03f8ca51061 0x1d443a989ef14d2)) (q (w 0x19e203fc597027e 0x66401e8c3d09c2 0x319c1df85e7031a 0x23fc2e2859700fe) (w 0x19a409f88f1105a 0x15bc090811d0556 0x5141ad8053005e 0x394c11086690556))))) (q (q (q (q (w 0x22a2029c905007b 0x15c09e835901b6 0x3ec0d787f50126 0xc4c10d821901fe) (w 0xda41b9891f0622 0x262203fc4c910be 0x4f408287f500ae 0x6dc264885f053a)) (q (w 0x284a08ec10d0c5a 0x165c571809f174e 0x15a204fc2ab077e 0x30440d18c8b02ce) (w 0x1c1c411412185ba 0x159c3dc89ef1022 0xefc04f81210c8a 0x27e0f385970556))) (q (q (w 0x1c644118bbb1425 0x48e3a8875513de 0x337c379850b01e9 0x7ec06287f10006) (w 0x1a245a189cf1742 0x276c53488111046 0x1c5438b89ef101e 0x48403c8ae31426)) (q (w 0xefc0f3859705ba 0x4fc04f85c70556 0x399a001c06b0a4e 0x20445a189cf03f6) (w 0x1c5438b89ef13b6 0x273c733407985ba 0x208c39d89db1686 0x7ec026813501ca)))) (q (q (q (w 0x1de403c8d991426 0x171c2df80030ce6 0x1ac2938123013e 0x26fc16e82ab027e) (w 0x434316811d123e 0x2a4444b875f036e 0x1324029807f06b2 0xbc03583b1110e)) (q (w 0x232c4c7896f10ba 0x34d2001c03d1392 0xfd41f089ad0966 0x13142d0840d1566) (w 0x105c016840480f3 0x12cc4d68cf907ea 0x118c03c804d164a 0xedc0868bcd0462))) (q (q (w 0x16842628a91112e 0x1ac1d889bf0b2e 0xda406782ab10be 0xdb40718373123e) (w 0xf4465802f1392 0x2622016c0530006 0x63465f407f88de 0x2a2436085e71a2e)) (q (w 0x192432682e10d0e 0x276c5348db705ea 0x1c5438b8719101e 0x165c06782ab027e) (w 0x243c5f5409f83ce 0x1fc48f82dd1686 0x32f4026805100f2 0x38c44b809f1426)))))))) (q (q (q (q (q (w 0xec44df8597068a 0x25bc42e813f00d6 0x239c155885f131e 0x14c01680cf06ae) (w 0xf446589c90006 0x2d240354003805e 0x1f72001c003005b 0x4f4196805d020a)) (q (w 0x35c0db802f84ea 0x25f4435888f0992 0xf62b7835b06be 0x4f402e831b0fe9) (w 0x14e06b862d036e 0xdcc1da879111d5 0x7e44ea407986b6 0x2fd40ec84870906))) (q (q (w 0x1c2429f85650cf2 0x1d6c3698a6913ee 0xef440d8813102e 0xd6c03c8acb1c5a) (w 0x4fc2b785910aa2 0x1e62e286690006 0x11642d684c50809 0x2cb430d83e107de)) (q (w 0x29a438487770aca 0xdcc2958813102e 0x16442a8835b11d6 0x19a4001806b0bc6) (w 0x391c47d407f8b8a 0x2a8c04fc4c50b1a 0x35e57e882d11d6 0x4fc035818d0332)))) (q (q (q (w 0x200447583731202 0x163428688fa81eb 0xefc15784c501ae 0x2004406875b01ea) (w 0xdcc480813f00d6 0x35e27f85e711d6 0x27a03dc18d00f5 0xefc3a88afd07e6)) (q (w 0xdcc480813f00d6 0x2f1c5f688fa813f 0x1d9c03d809f055e 0x333433c84e10f3a) (w 0x17842f384ff01ae 0x19a434387390bba 0x23d441688f10b8a 0xc03f89010b46))) (q (q (w 0x1ee1ad88eb06e6 0x13140728dab1359 0x1c241828b37165a 0x14ac40d88170e86) (w 0x2784502407f85ba 0x12cc59b83590e76 0xc1204fc2dd019e 0x35e4f7859f1a5a)) (q (w 0x186c1f182af1989 0x123a07ac5650c3a 0x171c2b1876f09e6 0x1f8c17a80f506b2) (w 0x35c39687850f72 0x13fc04f8607135a 0x25bc09f806b0a4e 0x16442f180cf131e))))) (w 0x19c432382dd0aa2 0xd78ce6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,974901),(1,756674564306149441),(5,1053962173935091798),(9,8043699253277296402579),(10,70730425507637967457575008),(11,1080952980809744496),(17,102815948365981),(19,9371954901322623270965),(22,1085437337104195649),(23,37388918844967014656390869725671006260),(30,68008977196783521864622104),(39,70125667449931521569521796),(41,4665511347146456739320770013110396),(42,1188972292932182020),(53,1008876143438897217),(60,39879416049087817251709840345778364441),(61,63474328511752150799464056198596665369),(62,1035858154355023911),(63,20553783041086256095134142136420614080153835184153),(67,9445602263283052814470),(70,16107044929),(71,309521886043776930734474993684),(72,124825317342716425280978979),(73,95668115996806),(79,11602052059951227999972006194489922445326097489945),(81,130869171668525777130979336),(84,83566709342248),(89,83567246254132),(90,767558489734897463723427012627),(93,71636418715908711663075461),(94,824246153520513171),(106,250090487439994155861417541637),(107,95044010475150407615147266022914411767956579184713753),(110,10470228117),(113,1523770),(118,1764762774112797123438590556241924),(121,1144037463540572278),(122,2256099837304109979495211580503651217617024751577883754561),(123,10256777044239291965458),(130,8302030231502895423635),(131,11342643257),(132,314470925970277396720327696425),(135,963857191877664914),(136,963870386419851410),(138,7121298991500185804953),(140,8560081978854747472005),(141,596758432458817093040629588102),(143,14093884482798926389303),(146,453124441942650032041201688661),(159,572022029566877753),(160,1544804497485185075),(161,869290396399902854),(166,981887534513750162),(187,15906414724),(190,532509),(194,68625776815223275488493907605950226485),(203,15033172033),(207,7969754636150751002769),(208,309521886228262389717431394345),(210,1947304459941199242945950717706246),(213,1013405584475791494),(228,1022576860198437436877838204966),(230,68727060930644),(232,124825206662251983023669283),(233,819750800968704165),(234,8486358060652213633174),(235,72845344576067833320013958),(238,15100411956),(247,13208400242012188368963),(248,70126220726139199461548168),(250,72845824204926198723444876),(254,1049406888602738713),(260,58491711129414101500490109144608718865),(263,557138306092908443790562451590),(270,819750800968704162),(271,1035923583082487970),(272,11274821672),(273,1035927981531652258),(276,421996660355358394052522362193109764456468),(277,572019281593049113),(278,7969930300728494063748),(280,8633995065286209020028),(281,4362543129),(287,1044930232648343685),(288,140200014897321),(289,9408911452514041708695),(296,562195986370959680856852267883732960378914),(297,292179540974397115527594188822),(307,65289927250954462520598674),(310,8892114362782906040454),(314,729669461565677620),(331,314470926117855854012699901988),(334,66497819985342022083092628),(338,38387564200851425974460461),(340,15436611686),(345,1085462629294833800),(346,886400735498763035597200678959),(347,21104030014093996532936746896204103686),(348,141295700803648),(351,1085464828586475654),(352,9445602264932320256134),(353,1085464828318040198),(361,1044941227764777105),(365,15237289858851003482134),(373,1499271),(375,102816619552937),(376,24483625746459314582790148),(380,38388006895679902000291865),(384,11437260579666835849238),(388,107599010140682712871411717),(390,972865490710093845),(391,12752183431),(401,2393604140929220610521119094079558),(406,66497819940298878983766068),(407,869299193499590809),(410,886403455877045606089044189225),(412,2089338271804474187570574700912676),(417,1144042962843959422),(420,10469515323),(425,1085473625283469366),(435,314473646385412901522735800361),(444,420603628787006256175701531918310716899334),(445,93696104717478324525588505),(447,14093884494345543311407),(448,119687825596956837415600194),(451,141302344581184),(452,2555776748051376657561661292544006),(457,970648358311206203257147531286),(471,574474000815766656490729963654),(476,9482356117299551666240),(480,12885336093),(492,1531307442095808565),(494,972895180410650705),(495,109412279795844),(499,25390246427773483714920452),(500,1459221259950268420),(502,13691822212),(504,21878194247),(505,21878325319),(507,15436792007),(508,9445881516150924640401),(509,141295566585920),(511,17047224446),(512,9445881489758954430598),(513,1148524019731210374),(521,14942340130748496445506),(522,972865490711117957),(523,923326993851793540),(526,972865490979594373),(528,986377388634980484),(530,140200685936793),(533,5637677109),(535,12544182333624451440660),(536,263409273004556988532299159350992455082238093855686662),(538,357259201244861745095450125093899750636000385168761055266709266628614),(545,995408229403304106),(547,30830228135087779023470596),(552,309514329408669446731498463249),(553,15385093520863286173741),(555,770037092184147794407211909142),(559,1513262256791060496),(569,1080987069898653840),(573,9445602261084297994374),(589,103370499912668569821437974),(592,127005875314844),(593,17047404663),(598,122060220317833),(604,77682339392357426699886784),(634,315817929674921976922263486432884707467296),(638,729669461565677652),(640,2150175607069896720337866078683142),(647,12913288357382577635358),(648,1013430327178879174),(652,285879952189649324631225289022997450960780896705519622),(656,1008928926708973726),(657,1144037465621479582),(658,1144036915731415198),(661,14093884496544566927422),(666,693273020692386448246155976724),(667,6899870508621260685452),(671,13134644792563942072356),(673,127008090284182),(684,255045572327589054522597621764),(702,963874786412781720),(703,105563317280821),(704,7895936133009253769302),(705,34156213151735780800331821),(718,124827162323397161555517525),(719,1022576860198437436877838008382),(727,126456722931765),(733,93696104703966974746763283),(751,2194621922925888921612304547791693101470248890391079206916),(761,13503584176538450182190),(764,11437553315291949621270),(768,140751984885872),(769,1080995317913796782),(770,1144046262788374702),(774,126941897095542867908812885),(788,141303285129407),(789,12544200349672429494291),(790,729669461565677692),(792,76775645027646455422845143),(801,1053968771273293926),(808,15938536383717355175986),(830,767592647755690459857965998133),(832,13134824936549372452965),(837,1720444884026638398),(838,103367511432038939215175702),(840,141303418437685),(842,9482774990553374777494),(853,140203907358895),(860,855784545655709849),(862,14499438098204019703812),(863,7932969247040181764230),(864,14647012050793696116740),(865,14610172612439680614406),(866,56494705102122083458993476406652141588),(868,10293760624173689438274),(869,2393564522011669832017055712936006),(870,3481897),(871,3514709),(873,3547417),(874,23575750763100529028571140),(876,107598567396306946577735716),(880,8117346601489669456017),(881,115759001083088888255914006),(883,15385134061506068627506),(884,15089787958356128956422),(885,15532708014095745040434),(886,1004400035360940166),(895,3514649),(896,38387564200851425169113133),(900,3481959),(901,128657491853396),(903,12886425653),(909,2109509264084285687177835008262164),(910,3547433),(911,3219755),(912,84630747620963331917135892),(917,250091696476507745731731668997),(920,3449141),(923,3547445),(924,14093884498194169839678),(926,3449143),(929,3547447),(930,12580931688989460824084),(932,12482682909),(933,92917054832704),(934,1582186424452580546205703156662278),(942,106115153477655),(943,12886425665),(944,1193500085842386948),(948,3252551),(949,1153061708312830135),(951,14352044320389790793794),(953,1044931881915957393),(955,3481969),(960,869297544702009501),(963,1040434329870999715),(964,6899875012220888047756),(968,55313042283376089710239792),(970,240188780772717486579109855257),(972,3514711),(974,14499618272979467206722),(976,126456052408487),(977,254428528097405331854512304655125540310407590812106756),(979,756693807639068712),(985,3514721),(986,1144003375592931454),(989,15772418269),(991,12483657793),(994,693275741697817789794676277265),(996,3449191),(997,89070240825444),(1001,972863841443676305),(1002,1035916984536039526),(1003,115457101795695841518247991),(1004,963859390498111574),(1006,89070240825396),(1012,864780198695960640),(1013,107900983327660189825122374),(1016,15237560108916392214578),(1017,729666712316706840),(1018,89070240825468),(1019,1008895386771816544),(1020,89070240825428),(1021,12617996332616766644249),(1022,12550676639),(1025,2535603290470620616562527376277529),(1026,65893984305373307922112576),(1031,3383679),(1032,93696104730989123407880230),(1041,93696104730989123407880214),(1050,1153061708514517151),(1051,140754602696887),(1054,756690502862282780),(1058,58337570675921678262050950),(1060,62870636635070970534658181),(1066,7084410011900531949695),(1079,140203907678424),(1081,14093884494344469831742),(1082,140200283398314),(1084,105565599793205),(1099,12886179893),(1113,1044953874564259973),(1116,14647012061241271173124),(1118,12886310965),(1129,117659959001207),(1145,986394433817075869),(1147,12482936885),(1156,11437445230550093045801),(1160,8117310574342186303621),(1170,14093884498194169970782),(1171,837758600931737658),(1172,15101075625),(1173,61963942288379895728021637),(1174,102265050898485),(1183,732891939054745133107468615688),(1185,9408924976504311513222),(1194,8634089656273022886012),(1195,8301904123015673815176),(1197,8043699254927503499411),(1198,869299193298362528),(1200,58337570702943275355152518),(1202,7010587004059828691102),(1203,52292277445516784579969158),(1204,267426182051987246088574017572),(1206,139649520484405),(1210,6494033130150792765585),(1214,1409089),(1216,139652339040375),(1218,869299743993495686),(1219,63477776684808270905388333564842147927),(1220,6899906537417474179206),(1222,842261651340263558),(1224,6899906537417474154630),(1226,1085473624947933318),(1236,6383303118964600709204),(1255,93091014735466093991051269),(1256,108203030288100962167349295),(1257,103366736637259346346434585),(1259,71333670855769177309012108),(1261,3416373),(1262,13134590746619634556964),(1263,2150158270771006118228631549427716),(1264,3416405),(1266,3481957),(1267,13577312604388730216457),(1268,100616119697552),(1269,1582191373794258791636246970105860),(1271,3383607),(1272,3383655),(1273,2941285),(1274,33249445000048514215288873),(1275,3416445),(1276,8707655931444424056965),(1277,93695551328666912121233430),(1278,77380661380308374654402694),(1280,14020088513050473889844),(1281,117659959255191),(1283,3991994022093162792976291258330381132134219782),(1285,7261870194180952373614738944606230),(1286,104466155298973),(1288,1032469801304868079467978063892),(1289,732894659137843769623208861704),(1291,999920078253711519),(1292,3449175),(1294,123151745245237),(1295,3137847),(1296,945856316234936836294412550262),(1297,106390158035981836896362528),(1298,2535603291982257592019865177858096),(1302,105565330546729),(1304,1148524020670529670),(1306,85770296057884),(1309,963870936712544402),(1310,105565331324985),(1311,2150158270771006118235229424582662),(1312,1148522920890466438),(1313,2393542229418190921537392270819348),(1314,115457101795695840444506167),(1315,12282282143),(1316,2548009),(1317,89767095790219430734381078),(1319,2576168112700718175857000131002448),(1320,1148518521636069520),(1321,1013416029299327112),(1322,3449189),(1323,95668115996756),(1324,869290396399935622),(1326,797230050293841964),(1327,105015240040582),(1328,869299743725060230),(1329,842269349196832915),(1330,1044953874094424196),(1331,8560081978304991658116),(1332,3416421),(1333,314470925970277396722475245613),(1334,9445602261084029558918),(1335,842273747243344016),(1336,6896781864114308599321605406228500),(1337,869292046472691846),(1338,64986884103283316152860806),(1339,869295345141883030),(1340,8523265057397478129798),(1341,415961757322706005379592093700),(1343,1153061708312879287),(1344,15975132598552018321428),(1345,100616656674966),(1346,106389051208817216625811481),(1348,107598235323386772274356229),(1350,9445602261084298018950),(1351,17181769881),(1352,11543257141),(1355,633902376256382601310300774534),(1356,106115422937238),(1357,106390084321065884673318929),(1358,1044931881915932808),(1359,7121298993149788790918),(1361,3763455571901072670726),(1362,846789374619841371450957799494),(1363,17181253785),(1365,100066832883737),(1366,7969961814378463568008),(1367,140200283398294),(1368,193132549882357630730099539972),(1370,886400735498763035597401940009),(1371,972865490711117969),(1372,12550619199),(1373,100616455266451),(1374,1153061707440644286),(1375,869292046204256390),(1376,102816619552941),(1377,765076263939606970228950638612),(1378,127008492937366),(1379,111225861386506744800010320),(1380,8560149534498828394632),(1382,102816619421853),(1383,94569274712101),(1384,792728653582663789),(1385,15503909014),(1386,3449173),(1387,77380661380299579030896774),(1389,725165861937872960),(1392,999919526551707805),(1394,1582191373794443236556237485244420),(1395,107599010140683813456879657),(1396,1035945573583085612),(1397,972861642219094151),(1398,1076457628526428294),(1400,102762273731958381172138013),(1401,963840147567943775),(1404,463042169349179571497212215443),(1405,254446340193222683494319122582185859870757734928556038),(1406,3383639),(1407,732891636823294734149783724068),(1408,77380661303740036713791646),(1409,93695551328666912121307177),(1410,118209782268057),(1411,93696104717478324525719593),(1412,8707786537483153735837),(1414,8707854109071897698437),(1415,9445818463005818880169),(1416,102761941677051505598177305),(1417,118210252169369),(1418,14497276039),(1419,7221379649562506678158901750562836),(1420,693275741587177865995402526740),(1421,1022603762376655272967687430245),(1422,1572948),(1423,106389641527145573804253216),(1424,267426182051991750787713015844),(1427,14610298737421724516418),(1428,127558851551271),(1429,127006345191593),(1430,13208440776058035019846),(1431,14462598659850004201478),(1432,1582186420220897410657437207363590),(1433,7084279393766033498176),(1434,869297543829512349),(1435,93694961032856553415655449),(1437,89466672332408328712167432),(1438,14899929238),(1440,11363446581224343371796),(1441,11363649243207575085076),(1442,633898146455031147736273125552),(1443,12544339963460102823956),(1444,1974497),(1445,102763306790159455309414420),(1446,95668116070537),(1447,70126220906306276112539801),(1450,2535605757282980691381772666060804),(1451,93696104703966975753502742),(1453,8389427265),(1454,102762421323925919114043412),(1456,13134590743870720876589),(1457,6899798442230055862412),(1458,1044930232648499345),(1460,13245334264205453803579),(1461,140203907670214),(1463,104465886863513),(1466,7969714102104837202053),(1468,126455314186407),(1469,1044931881915957401),(1470,1035932380450709672),(1471,14020088513050473963612),(1473,141304357847136),(1474,140203907678361),(1476,1044956624082018502),(1477,96719673816253643824234544),(1479,995415928669397190),(1480,1878069772278399068),(1481,17114734808),(1482,104465886994601),(1483,1044931881915785255),(1485,9445881502955711479991),(1486,783714856385847430),(1487,6235706646178032681105),(1489,972864941223780499),(1492,4685950429615417294919),(1495,121510733267131),(1497,130307162087642),(1498,55314739582013447204946053),(1499,982954919004746136508650536964),(1500,4706091016191851477434875226021941),(1503,1040453574210543766),(1504,141295700901984),(1505,115457101795695840645857311),(1506,2941211863021529687805143822876678),(1508,102265051390005),(1509,8264871014483444801632),(1510,129205368479917),(1511,11543748667),(1512,1153061707172241598),(1513,118210252169375),(1514,111225344855152482161369129),(1515,126450682634277),(1516,1144014369366417433),(1517,57733107761610763644657804),(1518,141300197212256),(1519,104466155413667),(1521,118210252169363),(1522,779215655408902277),(1523,7727912532637671866965966688362585),(1525,421969742677092898114105378711087295365124),(1526,130857454854359),(1528,117658213859393),(1529,108203214782563847118823462),(1530,108203546859990918712041510),(1531,9408924951217222058144),(1532,633902377437140877204492886150),(1534,106115422937254),(1536,56830785000684657929700614416927965209),(1537,11474879164398705238041),(1538,1040449725382819976),(1539,14563639382),(1540,2292174757820739162940200003551238),(1541,15973802150),(1542,314473646274691918979631038534),(1544,2576168111187789829238609527824425),(1546,15973802199),(1547,1053962173263904832),(1548,128657491853364),(1550,119309897220160),(1551,732891937394475107832152924165),(1552,3122224120148755144278218918196238449356472324),(1553,2576128492272046993798200480104454),(1554,2393564522011522253559766091997213),(1555,9372026982013452738758),(1558,14093884491596093177915),(1559,127008022913193),(1561,12544222866021097381913),(1562,6494033126851788021869),(1563,819750801170038951),(1564,19608019702233996458672799008914849812),(1565,15385021453372368330777),(1569,963870936712544405),(1570,13134644787066249257001),(1571,141295700672576),(1572,277330608654923736974124138512),(1573,13134568225872584024105),(1575,31133566412661804620914708),(1576,297081448611686526674397264015734929848123157362294788),(1577,8377209640306520406768162532155474),(1578,106114684551231),(1579,10330573028832560971783),(1580,108207679151342560238952546),(1581,1148541614467629206),(1583,693275741697817784297118154772),(1585,17181843672),(1586,132506252026009),(1588,6004182572265814688314935103266852),(1589,14093884494344469569567),(1590,111225861386506195044180016),(1593,12544222869320035377172),(1594,13134590746069945851940),(1596,85222352920708),(1597,14093884496544566927454),(1598,65305546110558776927524043133746167844),(1599,108203214755541699262816303),(1600,963859941059395735),(1601,846786653651262990050518360095),(1602,232759024658453856363122933785),(1604,1720444884832141391),(1605,14093884496544901898271),(1607,12544213862120780636180),(1608,6711418933),(1609,14094172729670101770343),(1610,106389641527148872540528717),(1612,9445881510099382755490),(1619,1044953874094661768),(1620,13134568226422339739683),(1621,118479416146543790589607942),(1622,864785694038827049),(1623,487335862208548784560362413479118942576665),(1624,12752183319),(1626,693273020434064475570141560849),(1627,77682044239927205229420713),(1628,128657491853436),(1630,732891939054749633958316810245),(1632,254443782487278882599412736104065745586019662980874256),(1633,1657386792527921231),(1636,1585320401323098191),(1637,14020088513050473889869),(1639,140200686051478),(1641,115457101795695841719967806),(1643,12544200351321898524740),(1644,12885925947),(1645,1032473428561955796012945842181),(1646,1071984270166646947),(1647,2048768509300306193827614299308036),(1650,12986944727638819987479),(1651,8707732492637753811089),(1652,6287839147908280022822314355892233),(1653,309521886043776930733535469588),(1654,102763306790157805840179220),(1655,15637200948),(1657,140200014782623),(1658,296760788041313190439944448717391366594693),(1659,12544200349122673451028),(1660,1040450275608289427),(1661,628911323390328132887504396313),(1662,104466155282579),(1663,8560329690579020873890),(1664,14093884496544365551703),(1665,9445818439365110898848),(1666,65304613132084922887887386868919091204),(1667,1711436585126092892),(1668,2576168112700828914875934930878544),(1669,8032705742153564118512365650313222),(1670,14499438109751106387972),(1671,2941239),(1672,7010605016258240872572),(1673,92367298699289),(1674,71284232806784039183714656296160665620),(1676,93091014604860055328292869),(1677,7261360160768445546259188925120516),(1679,140754602549415),(1680,139646432976949),(1683,77380661164105355836391558),(1685,12483272769),(1687,693275741697817783197606526996),(1688,4103490942438518057209485880178092334819557382),(1689,693275741660924309344107044884),(1690,257522056795314166893839196185),(1691,8117553783565471350924),(1692,250093207596888775321025060889),(1693,139650862661685),(1694,292182262422707962826025648148),(1696,1153027618821611665),(1697,129205167038618),(1698,534854781217937638013594124424),(1699,140753663361193),(1700,844304426379994259533095682068),(1701,111225344864159682825420845),(1704,17181843609),(1706,633902075796053851399440351440),(1708,6937351636593147726148268479406105),(1710,14093884494345342271579),(1713,2576170576490284032236265043787782),(1714,4259615215139179625607818890244983145778774022),(1716,972865490711019543),(1717,130870057148278909912268836),(1719,103367511432038939215175750),(1721,15436816583),(1722,12581116359116990382112),(1724,7969961822626277163157),(1727,1044943970637488137),(1729,104466155430061),(1730,65139919988403118505392991128179048454),(1731,7969817686545936883848),(1732,85770296393781),(1734,102763306790158905553362969),(1735,2576145827663652890332513010057222),(1736,118780098020886115820675078),(1737,1153061707843117231),(1738,13577312601638340780073),(1740,732894659137843769623208861734),(1741,17114661089),(1744,123708011577501),(1745,106390084249006641368006681),(1746,106390084249006641368277017),(1750,118761684787223),(1751,11474424317879643684914),(1754,7221379650771543236786418746949652),(1755,11363649242107258019859),(1756,126035128867282862048190484),(1758,14093884494345342271571),(1760,102763306745121806009704468),(1761,20273120502715742820949517564985622553),(1766,1085497816955330684),(1768,1153061707440677054),(1769,1035913684591624245),(1771,732894659211671279963491057700),(1772,96768365985945),(1774,5152276789468475225108085965226110),(1775,141294761148480),(1777,127008022913177),(1779,108203214796077944535818278),(1782,140754602934335),(1784,12886425725),(1785,1144045712898310318),(1786,1153061708514181295),(1787,1080963973643706393),(1788,869297544165146778),(1790,120409275457693),(1791,13208440776058035019814),(1792,6899875013320668119180),(1794,1153054008711389344),(1796,14462706750640181534754),(1797,12483272757),(1798,140753059455129),(1800,14093884496544902397999),(1801,38388006967746293205270566),(1802,141294761050176),(1805,12544200349672429264915),(1809,314474553079777633937912406054),(1811,131956831748201),(1813,141300197212272),(1815,1855551774141546588),(1819,1153027620029784240),(1821,93694961032856553415680025),(1822,6288022401116438231648126844182553),(1824,123158188236896),(1826,14093884498192760496190),(1829,1080956273908154417),(1831,972895181216448648),(1833,131949784858689),(1846,1144046262788374705),(1848,42373848335333195429018140590027218997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296123 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6439d89e10d89 0x26b423a84b3166e 0x1a242ee85e117da 0x4fc03585270d0e) (w 0x26b2086c2dd019e 0x206c3a18b370cfa 0xc2d1813f021a 0xf4695410d85ba)) (q (w 0x225a01ec00300d6 0xa9407188e700a6 0x221c48283450992 0x1ac1d8856f007a) (w 0x1e1c017403d8006 0x25f44478d2b036e 0x21ac48084c906be 0xd6c01e800300d6))) (q (q (w 0x1fd4531820e805f 0x6dc316813d00ba 0x2a4444b875f0f0e 0x221c48289c50992) (w 0xec401e802f10be 0x2122017c00300d6 0x34445e68dfd12aa 0xb2456081ab1322)) (q (w 0x2e5a01ec85f1312 0x205c3848bf50b5a 0x310c57c8a3a80a7 0x2fd41f781f9094a) (w 0x4762c889f10b3e 0xbd40ec8c3501e9 0x47439687b90fc6 0x1924338867309fe)))) (q (q (q (w 0xda4029852b0d16 0x26240d582c9007a 0x225c3af8ac1159a 0xc09f85270762) (w 0x15442c885e30226 0x239c42f898f12de 0x241406784c5054a 0x2cb201ec06b005e)) (q (w 0x1d0c38488231b5a 0x321440d8817135a 0xb7403f80d70d16 0x131401e891f06e6) (w 0x1ac2f18079120a 0x9ba01ec02f027e 0x233c029c9910592 0x24c31485b906ba))) (q (q (w 0xa5433386050756 0xc445238587098a 0x19ec1d884a1042a 0x126203cc5a3105e) (w 0x12cc07783011652 0x18c447d407f88ea 0x1d0c3cc84c500fe 0xdcc03d881b1032)) (q (w 0x24042d1807911d6 0xc09f806b0cf6 0x1e61ad803d005e 0x16dc2dc80531521) (w 0xa5404986050756 0x8541888a470b0e 0x241442f83b10942 0x27c64240538b46))))) (q (q (q (q (w 0x199a03dc2dd06e6 0x1ec4d6809f8972 0x247c1b9810d098a 0x24144e285a300a6) (w 0xec4017803d00f2 0x4fc03585270cf6 0x2d6c4df40038006 0xb40468003005f)) (q (w 0x13bc2e786788007 0xf61d8875e805b 0x117a029cd0d0609 0x1ae30e8623085a) (w 0x30da03cc64b091d 0x4408407b8516 0x3d6000882281af 0x2a8a086c6b11c09))) (q (q (w 0x4129411d8086 0x48e32983348243 0x2d3a09ac1e712d1 0x3c4b3413f8982) (w 0x59e32a8aa4828b 0x290a0c6c5931569 0x164453541918002 0x68e0118ddc8333)) (q (w 0x337a0d7c4b11849 0x194c0e4420b87b6 0x83e1c18c108393 0x42210cc30f14e9) (w 0x164414b41098b26 0x92632e8dc2844f 0x612129c08319e9 0x462841858002)))) (q (q (q (w 0xa1e32085de84e3 0x4fa145ccc90861 0x12c40b3413f8b4a 0xa562588af082cf) (w 0x6ba0c6c65b0319 0xa8c08441af8002 0x94e20c82528213 0x27a143c475050d)) (q (w 0x24041d88cef097e 0x433d84a30ca6 0x25d204fc60b0006 0x52419b80df0066) (w 0x26b40818886852f 0x128c6f18900854b 0x194c33d886b11d6 0x15e2157c0030cae))) (q (q (w 0x2c0a176c0430082 0x3ca187c5511b5e 0xc6626184c90946 0x10aa157c2af11f1) (w 0xabe15780010006 0xa18dc5d70c75 0x9a198c8f90946 0x9c47c43358002)) (q (w 0xdb647c80010cf6 0x3562059c3290165 0x50622b8b370282 0x77647c809f03b9) (w 0x19ec4d089810005 0x9c33d83308653 0x9e33d83b10946 0x9c0ee835b0651)))))) (q (q (q (q (q (w 0x7761ad81dc804f 0x238c01180130fa9 0x102c02d89888653 0x223c01187dd09ea) (w 0xd7c4be83f519f2 0x67427384b71a56 0x20bc47e890111d6 0x432986570b4e)) (q (w 0xdb404f80031ca6 0x77425f82af0762 0xc4d04027804e 0xe01389050002) (w 0x38a013c5050281 0x12d401341418046 0x12d4511402781de 0x81c1028ae483bb))) (q (q (w 0x1fca103c303060a 0x335a157c00d000a 0xfd447d433189c2 0x8c3ea436d9202) (w 0x574038898c86eb 0x19c058416182c2 0x3224334898e86ef 0x223c19688ce8757)) (q (w 0x2421d9c0bf019e 0x13fc3fd409184aa 0xeee3528abc84ab 0x73e31f81cf060d) (w 0x250a1bbc2c306ed 0x1aa434e869b0a36 0x78c6b587c2877b 0xeca0f1c593188a)))) (q (q (q (w 0x17d460c8c3909f2 0x11d425980ef0cba 0x23ec34d8dd109fe 0x1a941de81bb1bda) (w 0x20bc44788eb0776 0xd7c1ae835b1206 0x44c51e8369076e 0x2c3a1d9c0e30762)) (q (w 0x73c37342c38586 0x2b421decd911a1a 0x24c310828f0512 0xef459780950136) (w 0x1b4c3a187770256 0x30e43cd87930f2e 0x13fc28d85dd0d1a 0x11d425980ef0cba))) (q (q (w 0x1a7434d801900ea 0xdbc1b887dd11f6 0x2f7c1dd86a519fa 0x20b4478888f11d6) (w 0xd6c4be882f11ea 0xda41da83b706be 0x38c1d88113147a 0x8bc178409b8766)) (q (w 0x4ac183861d0c42 0x1e5c36987430eee 0x13fc2ee87fb0f36 0x1a6c00c84b301de) (w 0xdc43ee88fb0d3a 0x33f41dd86a506de 0x223c47a88eb17be 0xd7c1ad897d0cee))))) (q (q (q (q (w 0x192431e83b5076e 0x44c51e83690136 0x26e1d980e30762 0x882117c35b11d5) (w 0x11ac47f82c3031a 0x19e460c80930b7a 0x27c44fb851d0a3e 0x24043d587ad11f6)) (q (w 0x17ec2fb8da50f2a 0x1a6c27f85dd0bea 0x139c41786a30d3a 0xdb4202428986b6) (w 0xfa4512858f0b22 0x143c25f833107c2 0x73c37542c391f6 0xb0c23a80ef0cba))) (q (q (w 0x1d9435e8d0d0bba 0x1ba459786a10f52 0x2c7c54d84ff08b2 0x1ecc70d8da30a7a) (w 0x201c40589ef15aa 0x20b447a80031002 0x280427384b711e2 0x44c51e82891ca6)) (q (w 0x23f4273822f0762 0x2f7c67e87dd0032 0x25f41ad835f111e 0x24c2138bc4839f) (w 0x23ec28e851f1832 0x13fc2fa85fb0f2a 0x20bc351869d0d36 0xa26478882d11ea)))) (q (q (q (w 0x17cc051857119d1 0x104c36e87df00da 0x23fa036ca3f0ede 0x1884312806d07c6) (w 0x27846dc87770912 0x1edc3d687b113de 0x394c604853d0f56 0x19ac33686770512)) (q (w 0x73c324863d0c8e 0x12dc27387dd0032 0x20b447888fd19fa 0x25f45ef888f11ea) (w 0xedc1af835d06b6 0x8bc1b78371076a 0xda400180e30136 0x661d88113147a))) (q (q (w 0x641b5834511d5 0x33f40878aae8033 0x26e13180b080db 0xcb401a8029088a) (w 0x30643ee84f908d2 0x1c467e8dfd0356 0x2b044c48bcd0046 0x34ac4be8875111e)) (q (w 0x641b4882f06be 0x5a60b485348147 0x1f72051c35b0145 0x175c08d814904a6) (w 0x21d419e888f0046 0x20bc071835f12fa 0xd2c23583690032 0x2b5c28e85f51832))))))) (q (q (q (q (q (q (w 0xda4351869d0d36 0x2c220e7c82f0032 0x2ee4b281f30176 0xfac117c2530071) (w 0x4ac05f804d08ce 0x2f3460c816d02d2 0x5245ef87dd0296 0x20bc560809300e2)) (q (w 0x38c1b4833d028e 0x1704364426392fa 0x2c646398db901ee 0x12dc27389e11c36) (w 0x1c402c80ba81ef 0xfac02d822e8177 0x98c07b80bf08ce 0xbdc3db87ad0da6))) (q (q (w 0x12dc0ce88f111ea 0x1c40a48bdf0fba 0x52c5e68c19084e 0x20bc4be8ac10126) (w 0x38c1b4833d028e 0x180a07bc35f111e 0x1a841f5805b180a 0x368c29e84ff08b2)) (q (w 0x306404987dd01ee 0x223c0a581470292 0xcf45e68ac117be 0x38c1af897d10ea) (w 0x674417801906d2 0x394c47e84e7096e 0xd2c05188fb039e 0xc6a051c1130166)))) (q (q (q (w 0x2122059c46b05a2 0x1cc4b289f90876 0x28e1ad80a280e7 0xda4089857d11d9) (w 0xd2c05184930032 0xc1d883ff06b6 0x122a051c9050033 0xa3c30140f788ee)) (q (w 0x180c34d41cf8b72 0x11ac1298b08845f 0x24c6fe8dcd057e 0xcf40a3833b04ae) (w 0xa266588c3884c7 0x1ce03981510175 0x101c301824303a9 0x2c3205dc4bf180a))) (q (q (w 0xe40ac81510136 0x16c23383eb04a6 0x51c03a8cb90126 0xcf4688825b04ae) (w 0x1c3c45e8dfd0676 0x28c1b483b1112e 0x57a00cc01910be 0xe84188409b820a)) (q (w 0x41603384088147 0x9320acc4e516b9 0x2c3a052ca5f014a 0x3246e041d588e2) (w 0x37d2121c6f913c2 0x186a147c0931482 0x352467b42c388b2 0xc6e2ee818c85e3))))) (q (q (q (q (w 0x16602c81f30071 0x3343a889eb05b5 0xa8615086d485b7 0x30e28380c305b5) (w 0xb6e33c86450db1 0x21242a5851b0125 0x96c2ec843b09f2 0x14dc0d5826b04e6)) (q (w 0x2e2a196c1f300ea 0x1bdc3a8812b0542 0x32e2150c19d0226 0x2f34688833d00e6) (w 0xe844c48acd1bfa 0x1a54688433190be 0x119c1f580ba86d7 0xdbe68385668177))) (q (q (w 0x51c60c88b30125 0xcf43ee825704b6 0x20bc67e833b1bfa 0x6ac2a643718046) (w 0x12fc352846f0a2e 0xfd4111824c8767 0xb240338b65194e 0x12fc1b883a31482)) (q (w 0x223c011882f0b5a 0xd6c4be803d02fa 0x1f740398c18876b 0x2f3467e8dfd067a) (w 0xed41d08989159a 0xd6c4478023105e 0x1ce4be803d02fa 0x197c2d385a1045d)))) (q (q (q (w 0xcec1b8825704b6 0x19e458f8b54845f 0x336c3d98e1b1952 0x1d644f08a6913ee) (w 0x17142cb8b8b0ea6 0x139c5c989031c96 0xecc47e819d096e 0x12fc11783a31482)) (q (w 0x25f401e80190226 0x23c447a882f105a 0xd6c47f817d111e 0x162039c0730442) (w 0x10ec21f884902a2 0x1d404982c913f2 0x95c12d8c19028e 0xcec6fe833d0fba))) (q (q (w 0x166011882f19fa 0xcb43ee81490135 0x8c41786a50356 0xddc11180a48137) (w 0x16b4351847113fa 0x1fc03e8b2e814b 0x27bc57e830100a6 0xbc428380cd0542)) (q (w 0x23f40ce84e70f2a 0x16b405289030136 0x64475865d01de 0x8c47888f5105a) (w 0x89403988fb0966 0x1c404a83a50746 0x223c02c8a410592 0xf41ad882f02fa)))))) (q (q (q (q (q (w 0xf402c83a112fa 0x5f41ad888f12fa 0x27ec687818c80a7 0x1a642ee85f71202) (w 0x674273879509fe 0x643518b4911fa 0x2c0202cc0ef06b6 0x8bc0a38661098a)) (q (w 0x27ea03ecdfd067a 0x6ac677854d1806 0x1a946cd84c508de 0x1fe47580ef105e) (w 0x1e5417880c31715 0x1fc47e819d09ce 0x1f41d18a41012a 0x23ac07780591c96))) (q (q (w 0x25f401e80190226 0x223c47888f5105e 0xd6c47d88ff02fa 0x2b3403640598442) (w 0x14c02c806d8742 0x44c1ad888f00e6 0x24a029c17d007a 0x7cc12b814716ca)) (q (w 0x217c688833b067a 0xf942c88b1680b3 0x27941b582070c02 0x271407289ef0d9e) (w 0x64439687350e66 0x67425b8b4107ea 0x26dc0ec81f3194e 0xecc04a806716ca)))) (q (q (q (w 0x12fc02c83a31482 0x25bc4c780190b5a 0x33c00089bf10be 0x22a4198891f05ba) (w 0x241401e897d02fa 0x13145fc405980a6 0x33dc34e84db0746 0x6744f089b71782)) (q (w 0x32140c8873b09fe 0x26b425980ef166e 0xcc448f82dd00b2 0x25f401e80190006) (w 0x33c0be88a910be 0x284a02cc053120a 0x1b3465e8beb00a2 0x1ccc155859713de))) (q (q (w 0xb745a189c90e5a 0x25bc4c7891f1726 0x1ce4828001137e 0x8c402d82630175) (w 0x2b044c48bcd1a22 0x6425f80730742 0x22a442f897d007a 0x16411080cf02fa)) (q (w 0x39c202dc053120a 0x6408980730cc6 0x16411080cf137e 0x14c02d89ad120a) (w 0x14c454805b00da 0x66089803d02fa 0x6201eca0d0125 0x348448340198466))))) (q (q (q (q (w 0x2eda00cc0030032 0x6446d405383da 0x16e00c89a080b3 0x34da036c01911f1) (w 0xc40ad407397a2 0x50c07940318066 0xc4a8407d8382 0x1fe1d0838b139a)) (q (w 0x4e204dc04715d5 0x8340a240a59a8a 0x1a2c13c8d628177 0x80c50540c38d0a) (w 0x27c44f785e30b2a 0x5f632686d8828b 0xc4d180191111 0x6760648d328323))) (q (q (w 0x305c14780b31179 0x20ec19e84d702fe 0x1a6c31385f50d3a 0x95c6fc40b38d46) (w 0x211413741ab94b2 0x37f44ad422f84b6 0x98e1c68d828467 0x92c12682cb03ed)) (q (w 0xb2e23886388543 0xbc619d81cf0d35 0xc0633585c30cf1 0xcb6156829f147d) (w 0x1a8c1c3833511dd 0xef215cc94f0572 0x1d0c4f08ced019a 0x66c3cd8793165e)))) (q (q (q (w 0x1e543fd83850706 0x141423a802701de 0xcc627386570cd2 0xdae12e8a5d13f1) (w 0x2aba121c2430339 0x4c607986670262 0x20ec1d080b30235 0x46e19a8d3a8167)) (q (w 0x2ce47780dd0166 0x4c4051859b1931 0xd4449180b301e6 0xa400482b90566) (w 0xcc47780010a4e 0x36c44b40b3929e 0xcd619a89528263 0x22d43338d391839))) (q (q (w 0xae415988711216 0x4c42d3894f1296 0xcc4a788ef0166 0x22f447740b38052) (w 0x2ce4a889450166 0x2cc4a48b49129d 0xda41d08e3c8167 0xd444a841318d3a)) (q (w 0x1e144f781311246 0x36344a841318572 0x25144a481310567 0xacc4a44371866a) (w 0x248a159c8ef128a 0x242c4a88351155e 0xacc3c28afd0ff6 0xcd405b837109fe)))))))) (q (q (q (q (q (q (q (w 0x251c47780df0afe 0x131425f894510e2 0x772059c0b30996 0x2cc33341dd8f5e) (w 0x2ce15c894f0b4e 0x15442c987eb1895 0x5fc19e42b38002 0x5fe520828f0d3a)) (q (w 0x18e2147c2b90ccd 0x4c429080730d2e 0x20c168807108e2 0x22f44a8817f1b1a) (w 0x25244a3870f112e 0x12fc4a2833510e2 0x253c41d84cb098a 0x23bc14780b30572))) (q (q (w 0x2ce2328d5480e7 0x4c63288743060d 0x11d40ce8c3b0df1 0x253c2d3807282ff) (w 0x169c4778a8f0afe 0x4c2039c2b9129e 0x8d2098c5510406 0x40c55741e183c2)) (q (w 0xa3e33a87d6846b 0x15ea15cc2ad0475 0x223a100c5e50402 0x217a168c90506aa) (w 0xcd641d882f06b6 0xd564e28dd31201 0x26121b8c6b11aa1 0xdde1e983cb037e)))) (q (q (q (w 0x1fc21c3c0fd0951 0xece00082df0cea 0x8a400e80970da9 0x4a4093816904fe) (w 0x1b4c71d830705ea 0x1e143c789ef0e6e 0x3bc06782dd0002 0xe4e0748392803b)) (q (w 0x1294288851d01e5 0x5243f443b58002 0x8c0b1815d00ea 0x1c3c45e80231666) (w 0xeee12e88bc876f 0x57a1dec4cb1725 0x1a9c34e43bf8356 0x271c001894c87af))) (q (q (w 0x77656a81dc87b7 0xf2a1f4c4e91509 0x41c46342c5858a 0x3ac0c5812687d7) (w 0xff633a8a448317 0x19e21ffc02b0161 0x220a208c66d09be 0xc4e38019077a)) (q (w 0x54c13743bd933a 0x104e52c81ab04ae 0x1d44c28cfd0fa9 0x37cc0ea441f80e2) (w 0x11c404285ab0c72 0x10ae1c883ca8853 0xf4a216c2d91309 0xf32218c2d90372))))) (q (q (q (q (w 0x215c218898514b2 0xb141de894d06aa 0x215c1aa8431130a 0xf4a1aac3bd129a) (w 0xb12216c3cd085a 0x10b40dc8a59130a 0xd541a88934858b 0xf21aac9c51202)) (q (w 0xd5201ec98504c6 0xd561de894d0d62 0x220c480832b07d5 0x16b4169803c877b) (w 0x200c0ec8bd7118e 0x270c42b89bb0b8a 0x19a400c894d06aa 0x24041b188e3138e))) (q (q (w 0xd4449a80dd06ab 0x25344e286a7077a 0x24044ce88830032 0x36406d837487d7) (w 0xd9449a88e3114a 0xdd6480835106c6 0xfae1f58431938a 0xf4c1e682cd1309)) (q (w 0x5460a881aa8867 0x29cc0198bdb079d 0x2e40a3815701be 0x37a0abc0dd02a2) (w 0x1c403a898519fa 0x24d44718157077e 0x240442b835106c6 0x644a680dd07d6)))) (q (q (q (w 0x27144ce84311106 0x37e2608aac81bb 0xfae6c780c30c39 0x1b0c51f805318e9) (w 0x11160f985368863 0x6d403484c10279 0x115e0318a5088ab 0x26140a38a730791)) (q (w 0x238c0da86e102ba 0xd441b188a5126a 0x1186480885706ca 0x2ff41c58b790675) (w 0xaa406e846088cf 0x644ce4461938a 0x11a62308883129a 0x107e0118857083d))) (q (q (w 0x229449a83551339 0x11a4353836506a2 0x11841de88831202 0x26141e54461938a) (w 0x58c0b981b914e6 0x24d4471841f077e 0xd941a88363114a 0x37448088570b5e)) (q (w 0x6aa06ec461138a 0x24d4471843302aa 0xd941a88363114a 0x37448088570b5e) (w 0x1b3c5a34461938a 0x202c3e082da88d3 0x1174156862485b7 0x120e1c5833a88d7)))))) (q (q (q (q (q (w 0x11844ce86a706a9 0xd4449a8365114a 0xaa61548901138a 0xac21c80b10125) (w 0x9bc13984fb04ae 0x29cc20f80dd0a4e 0x5243ea8bb310ae 0x13542938b630046)) (q (w 0xd8c471841f02b6 0x22940da8351126a 0x27141ba80dd06ca 0x220c06ec9010b5e) (w 0x29dc0a142a98552 0xd56034810301be 0x37615480dd0779 0x26cc35986a507b5))) (q (q (w 0x55c1df42a981ba 0xac4ab415782c6 0x21141e7826b130a 0x13dc321832904b6) (w 0x6f420f815709f2 0x16bc452893511c6 0x215c1b2835106c6 0x271406e89b31202)) (q (w 0xec42d741578552 0x29cc6d042a99202 0x229449a841f16c6 0xd8c1b2835111c6) (w 0x240442b89c506ea 0x25340ab80dd1366 0x1341ee40dd8552 0xbac419415787c2)))) (q (q (q (w 0xbae0658d188553 0x3da104c19b0411 0x11c62d40f789c2 0x169c20643298096) (w 0xa821bac04b008a 0x11400780050b52 0x6415742a18092 0x11941ba87f90996)) (q (w 0x3c002800d0fd2 0x214c0f1885e877b 0xc9414c82cf1056 0x354423282af0c76) (w 0x80c351800f0b4e 0xaa40258b6b01ba 0x78e1de82a1104e 0x15bc20d85a70165))) (q (q (w 0x78c43180030772 0x34305800f000a 0x215c2cd85888167 0x2ce02580490166) (w 0x29a442f8ae7105d 0xaa41018dff0f8e 0xa861c8869a83c7 0x20ba157c4bf1629)) (q (w 0x343fb83b99a72 0xabc425800f000a 0xf8469a43bd8552 0x13142318e4f105e) (w 0xabc42583bd0966 0x2cc42d8597008a 0x22c044808114ae 0x6d407040b390a6))))) (q (q (q (q (w 0x11c006813b0136 0x207c2658045000a 0x382059c3350166 0x207c09d809b036e) (w 0x1fe402280470032 0x26e007800d000a 0x92c007800503ed 0x124022824d058e)) (q (w 0x2cc41385ad0093 0x132c20340b3866a 0x10ec21f804b008a 0x214a070c81f0166) (w 0x1fe442588270772 0x101c20484bf0b5a 0x1400687f701c2 0xaa40258045001e))) (q (q (w 0x386059843b087e 0x12c02284c5080d 0x384059843b087e 0x3862cd80dc8167) (w 0x3720fbc56f07ed 0x161406e42af8bee 0xef62c480dc8773 0x88a1edc58b01b9)) (q (w 0x15bc30142238ade 0x87e2b7821e87bb 0x3721fbc56f0f41 0x169406e44098b42) (w 0x85610a80dc883f 0x37221fc5fd01b9 0xfd406e44618bfe 0x84e10980dc87eb)))) (q (q (q (w 0x37210dc21b01b9 0x150c06e4217842e 0x119656980dc88c7 0x372243cc6901b9) (w 0x29e406e448b99ba 0x126667f80dc891f 0x372255cc5301b9 0x309c06e44b9906a)) (q (w 0x13364fe80dc898f 0x35ca268cbb901b9 0x128406e44e18ade 0x13b66c980dc8943) (w 0x372277ccb701b9 0x2b1406e44f39442 0x142e61780dc89eb 0x372286c56f1c4d))) (q (q (w 0x2efc06e450f9816 0x14762b78b788a23 0x372294cc1501b9 0x4fc06e43af875e) (w 0xfe61fc80dc827f 0x2df229ac56f15d1 0x7c406e45438ade 0x37659580dc83e3)) (q (w 0x73a178c56f05e1 0x15bc21441cf8ade 0x119e2b784668853 0x142e281350fb9) (w 0xaac154800f001a 0x1fa43d387cb0fea 0x151e002800f001a 0x29921bac46d06e9))))))) (q (q (q (q (q (q (w 0xdd400b85470812 0x3c006804b008a 0x80c2044375800a 0x79c52b8a650242) (w 0x1f643ee87cb01de 0x224040804b0652 0x1fcc3d382a90116 0x11c022837514a6)) (q (w 0xca6007800d000a 0x1f2c0f18409009d 0x2cc02583290f6a 0x14007800d0f4e) (w 0xdd4023804514a6 0x11c5a48016808f 0x24a40078005001a 0x11c04d87e8808f))) (q (q (w 0x13140078005001a 0x101c2d38472808f 0x20402580450cce 0x1f72027c0470166) (w 0x11c3fb87cb1a72 0x22452b82a90f4e 0x1400680810116 0x12fc027409b801e)) (q (w 0x1f6400280b307da 0x14007800d0136 0x132c1f6804e8137 0x26c3f980b3000a) (w 0x13e007800d000a 0x1a8c26584730459 0xc00c87b50fe6 0x1140078005001a)))) (q (q (q (w 0x295c02380b30096 0x26e040808b0112 0x12c02280050459 0x2cc023808108e6) (w 0x1fcc1928330808b 0x11425f84cb0fb2 0x1a9c35887b50fea 0x210c01d809b0fd2)) (q (w 0x11c3fb82a9107e 0x295c0078005001a 0x13c040808b0112 0x14007800d0f4e) (w 0x140248334800b 0x12a2002c0050b5a 0x11c4082400d84ce 0x31c697400f8b56))) (q (q (w 0x142464585388077 0x22441a9891c808b 0x94c04940479216 0x24ac13989d704ae) (w 0x1d40a3815514e6 0x12600284390882 0x24a025c1cd133d 0x144c2404f800a)) (q (w 0x226002898c8103 0x2652045c0050dd9 0x145764093800a 0x2ce00282be8137) (w 0x2902082c0051461 0x1453041cd800a 0x8b6002896083c7 0x2112133c005082d))))) (q (q (q (q (w 0x1421042a9800a 0xca60028a72857f 0x2a3219ac005091d 0x1452c4353800a) (w 0x105e00284cc86eb 0x2a5a201c0050805 0x145364421800a 0x13360028d26891f)) (q (w 0xb0229cc0050d7d 0x1454f42c1800a 0x100600284008a8f 0x21a2a5c005157d) (w 0x140eb4087800a 0xebe00283ae83af 0x9b20a1c0050285 0x140b0426d800a))) (q (q (w 0xdde002837682c3 0x6aa2adc0051739 0x1411741ab800a 0x1f6002807c845f) (w 0x104a1dfc005077d 0x142164413800a 0xb1600282c4885b 0x11ea01ec0050079)) (q (w 0x14219447b800a 0x54600281508867 0xf22002c00506a9 0xd56040804f0ffa) (w 0xd8c453802311c9 0x8c0a6455d86ca 0xca20a6c01104b2 0x6b62198377035a)))) (q (q (q (w 0x31fc49f80510dd1 0xfc44f886cd0eda 0x3bc075872d0e66 0x4845a08c4f0e36) (w 0xc7416e8001019e 0x2ac2075c2030aa2 0x2bfc49f82790132 0x4183890902da)) (q (w 0x266101831d05ba 0x15761a8855d126d 0xa140ba80ab009d 0x2ae1c58e37079a) (w 0x12fc58d840909e5 0x29246eb4285901e 0x1f1a2afc2031606 0x1ae42a5445388a6))) (q (q (w 0x315418145638786 0xa8c0f0456983f2 0x15ae082869c83c3 0x2b922b7c0810679) (w 0x64e09681290326 0xe1a2b8c3ef0ae9 0xc4dc438787ea 0x15de16280e28aeb)) (q (w 0x15d66ef8b830ae9 0x51c1df45799aa2 0x15ee154832904c2 0x58c1df8bcb052d) (w 0x20403880230372 0x12bc64742979142 0x269427f82b7094e 0x1ce4343867902de)))))) (q (q (q (q (q (w 0x1b3c4038305166e 0x1cc405b89ef101e 0xbd43fb872d0e6a 0x257c42681d90066) (w 0x2fc4db86690cae 0x17620b7c31f05ba 0x1ac40b78ce70882 0x21fc4cc87bb0aea)) (q (w 0x245c1b48bcb11fa 0x26e404080950716 0x136c45080230722 0x13545d9416f852e) (w 0xa5c0b7815b13ae 0x228404081b900e2 0x26dc1b188de82df 0x107c03483ae852f))) (q (q (w 0xc160df8334856f 0x105a1d7c41f09e5 0x6fc0cf44178126 0x129e0a3804e833f) (w 0x2aba14bc29711f9 0x287447e457f81f6 0x54c22287f68b0b 0x8c1ba81ab0292)) (q (w 0x5bc1e44445852e 0x1614498844507a6 0x65c4a482c7029e 0xd944db4197852e) (w 0x35e20cbc1971142 0xd94450444587ea 0x65e0cb88fc8b0f 0x26dc2c4c36511f9)))) (q (q (q (w 0x16360ec8dd88b17 0xaee16482bb009d 0xa5c11683511261 0x245c4db832b10fe) (w 0x23f41938949063a 0x161a2ccc1971186 0x21fc193859915b6 0x23f40cb88c30656)) (q (w 0x182c2bc4599936e 0x1264008800c8af3 0x8bc00a400d87ea 0x8ca00ac29702b6) (w 0x1d403887f70102 0x24c2119c2970046 0x182c2ba8585058a 0x21fc00c89491142))) (q (q (w 0x15d62bc858b1332 0xdd4194838d0795 0x1aa2bcc4330352 0x2b943c181450fc6) (w 0x1ae2f185950dd2 0x72407284ff030d 0x14411d8715028a 0x2c24119406b80d6)) (q (w 0x24420a2c29704e6 0x5240a587f71766 0x8c1328269067e 0x61e14b85851262) (w 0x5be14b83c302dd 0x2ecc2bd82630a8d 0xa5c2bc816f1bfa 0x27c4a4814f829e))))) (q (q (q (q (w 0x24c44cc8575136a 0x23f44db85870b0a 0x7940ed806a8393 0xb7410782030e36) (w 0x165428e8bfd122e 0x230c4bf895f109a 0x26dc3348599032e 0x59414c816f11fa)) (q (w 0x56c5e5887f017e 0xaa41308329028e 0x27c4a48579078e 0x8c4cc8575136a) (w 0x228414b85851262 0x1c74243406b8b16 0x79c2048679101a 0x1ac4d885c50b2e))) (q (q (w 0x15ec26d87bb1cda 0x65c46181450532 0x26dc334867b0b32 0xa5c45081c911fa) (w 0x26d404f89490b16 0x161449889990aea 0x51612f82a880d7 0x5960a284130791)) (q (w 0x22842bc816f00d6 0x27c4a481c90b16 0x15d44da8999052e 0x52035c5851262) (w 0x104c0b180310092 0xa5c019814500ea 0x3ac35384ec802b 0x2b6c1ba891710fe)))) (q (q (q (w 0x54132818710ea 0x76447e89b10b2e 0x65c461897f109a 0xec42ba89b51332) (w 0xe445ef8cfd0fee 0x24c403589b9052e 0xca470040158b0a 0x9aa018c1a906ea)) (q (w 0x53c498406b8552 0x339c01e409f8b0a 0x24c414b8015013e 0x162445040158b0a) (w 0x26dc72089b7002a 0x27e0b48bc2802b 0x295440787e70a31 0x2e3a0a7c5e30f72))) (q (q (w 0xc4a0416f87ea 0x61e35286b31326 0x262a0cbc08701c5 0x112c15985c51692) (w 0x24a445d41c9889e 0x260c00c89410392 0x72643b898f12ee 0xc8a0edc669149d)) (q (w 0x262c4c185c50aa2 0x112c224858f0b52 0x76c4c94233889e 0x25ec25f86670d4e) (w 0x12dc27380cf1a7a 0x113c22584490002 0x8ee4bb81db889a 0x8ce00a80010466))))))))) (q (q (q (q (q (q (q (q (w 0x262c4c185c50565 0x97e227844b0b4e 0x8cc45d80150476 0x7264c788770392) (w 0x7244a0801912ed 0xd6c4c741c990ee 0x8ee3538a8e8467 0x97c11d82331281)) (q (w 0x260a119c1c9131e 0x29a4358898b15ce 0x3cc4928813151e 0x429382331326) (w 0x97c0e4844d089e 0x61c7064233931e 0x263c12f8233002a 0x11d436542338392))) (q (q (w 0x25dc4bd801509ce 0x112425784c30992 0x46c437844d0896 0x463285a906e2) (w 0x72411988bb131e 0x17142c883228237 0x42a8811b1316 0x263c227844b0892)) (q (w 0xd6c4a0411b9306 0x27dc5bf41c98d4e 0xeac35888131316 0x7244c980f30cd2) (w 0x40c3801509ce 0x3ce4c18aa712ee 0x1eac4c9880f0755 0x139c4a08cc90d4e)))) (q (q (q (w 0x12dc0c380150032 0x61e0c3801512ee 0x72600c81db1281 0x7240edc4c50029) (w 0x61c33389770393 0x107c00080f310ee 0x3422079c98f0236 0x113422784490cd2)) (q (w 0x38c2bc88d88467 0xd941a883631132 0x1a9c2048a8e84bf 0x165c119899304cb) (w 0xd6c4a089830b8a 0x3cc45d811b0002 0x3860708b8481e7 0xc4a086b104bd))) (q (q (w 0x3cc4c580e11326 0x1022070c98f0236 0x7244c740f38236 0x21dc079866712ee) (w 0x61c4c740f381c2 0x4070887701e6 0x102425f800c81c3 0x3ce1fa83bc801b)) (q (w 0x5208dc6a50029 0x12ec00a4187837a 0x7263568014837b 0x52119c6b30029) (w 0x150400a425f8992 0x6ee0dd801484d3 0x520dbc1b70029 0x145c00a429789f2))))) (q (q (q (q (w 0xace28980148553 0x52191c5150029 0x11b400a43ab8a36 0x112623780148827) (w 0x52225c4bd0029 0x13dc00a41c38386 0x6c60d88014889b 0x520e2c1c50029)) (q (w 0x153c00a41c18382 0x11b62a28014889f 0x52237c5490029 0x149c29040158a9a) (w 0x12ee2938522890f 0x13ea239c52708e5 0x149c0e344bd8a4e 0x131629386b6838f))) (q (q (w 0x38ea03ec08500f9 0x195c1fe44c9863e 0xa3e32b828e87fb 0x8021c3c4c1070d) (w 0x197401342018b2a 0xc86190855e804f 0xc3a16dc5c505b5 0x196c098430f8cb6)) (q (w 0x7618f801c8263 0x81a17cc2f90661 0x164c07542078cb6 0xcc666183ea81d7) (w 0x52070c0e111e9 0x23521f5c449038a 0xc52260c8690032 0x4b4072809d1676)))) (q (q (q (w 0x1c7436980510252 0xc560388080813b 0x78a203c449080d 0x78c18944ed838a) (w 0x13e607086d489ef 0x156227dc0e115c9 0x384610451381c2 0x145e07086c28a2b)) (q (w 0xde228dc0e1164d 0x384597437981c2 0x148607086e88a3b 0x3302291c0e10f39) (w 0x38463e452781c2 0x15160708a3e8a83 0x2faa2a4c0e11955 0x3840d2454d81c2))) (q (q (w 0x153e07087a2834b 0x3b22acc0e1140d 0x3841c440ed81c2 0x157e07089ea8713) (w 0x36122bac0e11ac9 0x384598458581c2 0x16260708afa8b0f 0x1d32143c0e1050d)) (q (w 0x384105458b81c2 0x10d607084348417 0x277a103c0e1040d 0x384624459981c2) (w 0x30e07080c28b37 0xe02196c0e10659 0x38400e438181c2 0xbe607082f8803b)))))) (q (q (q (q (q (w 0x3aa218c0e10861 0x38404c40eb81c2 0x38607081928133 0x15204bc0970349) (w 0x63c29340558ec2 0x1940f18b128327 0x40c0e1813b034b 0x58c0a489a88b3f)) (q (w 0x2a620aec02302ba 0x13f40ae45a18156 0xf2c0e2808082bb 0x70c1e645a38866) (w 0x132c204840e8b4b 0x16a6154869c881f 0xb2a2d5cc81043d 0xb1447b42cb8b4e))) (q (q (w 0x1ac44d08365113a 0x292c49f45af91f2 0x4422dac2dd0002 0x9a422583cd0716) (w 0x13a134c133027a 0x17620d8c1b1038a 0x199a0e2c4190846 0x112e2d6841983b6)) (q (w 0xcea16bc2d70851 0x2a9c45f44298102 0x171e0b483888b73 0x11b627f845908d9) (w 0x174e2f18c7b0c36 0x175e3b58c5917f9 0x10de20684370815 0x176606d80d90f69)))) (q (q (q (w 0x3645cf80bd009d 0x1f44f440bd81f6 0x112a07dc0df0206 0x104c5a245db8466) (w 0x78c5ca85388827 0x14602882b88a73 0x307a15cc00116ad 0x11a440141e983d2)) (q (w 0x33c0f385c505b6 0x11a619584b709ce 0x200c3248745168d 0x177e25b84e7019e) (w 0x9cc03a8cfd0f69 0x1243da45e58046 0x52c1a180230292 0x17a62698b3c8093))) (q (q (w 0x10e425d84ad0161 0x26bc2f48343052e 0x2d0439689ef0992 0x36405b888917b2) (w 0x2fc01989070f6a 0xe2c038892102b6 0x5941b48081071e 0x6ac01181d9028a)) (q (w 0x11a44e041458092 0x233416789cb052e 0x339c04085e5058e 0x5946fe834282cb) (w 0x56c48385d91112 0x2042f2833f04c2 0x2734011814519ce 0x51602481ab1346))))) (q (q (q (q (w 0x254508873b0a99 0x23341b4808103ce 0x1cac358810d1a06 0x44b989c1038a) (w 0x2f64479892105ba 0x17644838889096e 0x268c26d8023017e 0x23cc22680490356)) (q (w 0x4360a284410686 0x434570831502b5 0x514220834309a6 0x268a024c0490356) (w 0x270446689cd08d2 0x75c0f989cb120e 0x95c01887b50686 0x54c44481490296))) (q (q (w 0x6ac0c3817306ea 0x12401181a3036a 0x10ec058804e821b 0x24ac014827304ae) (w 0x5240a387b50066 0xa6011807702be 0x52c1df80710add 0x4340a880290686)) (q (w 0x2222014c0490af6 0x268c0da818708d2 0x27344e080330346 0x241c11785d51396) (w 0x1d403581f3119a 0x108c00987b504b6 0x12601180290836 0x74a086c1550355)))) (q (q (q (w 0x2184075850f04c6 0x7642db84831242 0x2334483822f1382 0x96c03a806b03e6) (w 0x106c21180130f6a 0x5164d180230052 0x51444484bd04d1 0xcc0158049021a)) (q (w 0x2cd43da807500d6 0x106c211825b0026 0x1662014c0230052 0x19142b28a8907c6) (w 0xae1808ca90cf2 0x3441f280791511 0x1ae11985a28093 0x1e60f280cb1681))) (q (q (w 0x25b449d80291155 0x2ff2014c35106ca 0x2f3c07140d1842a 0xf340828391059a) (w 0x25c094410d87a6 0xa046114097824e 0x1a1c18180950b62 0x2561b480810e72)) (q (w 0x125432285731a01 0x203c57e85050c96 0xbf424d83da8253 0x1da428d414583f2) (w 0x5720a8c5b307e6 0x4a40a841558046 0x148a094c67f0fe2 0xfcc68087670ce2))))))) (q (q (q (q (q (q (w 0x125a094c80f0252 0x221a078c47d01e2 0xae20a8c86b06a2 0x14440aec1f901ca) (w 0x6cc57c416581e6 0x33f40e683a3074a 0x112400a41a381b2 0x112402741c18382)) (q (w 0x74e21383e6838b 0x75e2b180690489 0x1a46ec8d870a95 0x132c0eb82110286) (w 0x7dc65341d7954e 0x1a400285ad0996 0x462002c1d7056e 0x84405e405d80ba))) (q (q (w 0xc4d740bd960a 0x1f6208cc005128e 0x29445238be50176 0x2ee08c8abb08ae) (w 0x2ec497834711b9 0x144a3820d0146 0xd1447d40a38232 0xa74220800a8177)) (q (w 0x2fc413985811bfa 0x2f344b2806f03e6 0x1f6452883a111ba 0x2abc07f80a30afe) (w 0x144a380bb125e 0xd5c47d400b8232 0x2e00289470016 0x28e4478275173d)))) (q (q (q (w 0x403e83190275 0x2abc54180050146 0xe7c177804f00c6 0x241a03ec1031626) (w 0x2abc03e83590006 0x2ed4493407d8206 0x23b43df892d017a 0x1f60818a8300fa)) (q (w 0x1efc05e8bb50fb9 0x1f419983450692 0x1fa203ec1031506 0x21e446a80bd176a) (w 0x2a0c0028333069a 0x3ea051c07d0206 0xbbc1cf804f00c6 0x28c4918b13155e))) (q (q (w 0x40c00288ef0002 0x9b2005c00b00fa 0x227203ec00f006e 0xd409e40a389fa) (w 0x2ee2118486806b 0x1ccc36789e51b69 0x152c3b940bd8e6a 0x144a08cc39503c6)) (q (w 0x108c1ee4025804a 0xf241c580e283af 0xc46a41e586a2 0x1a8c358820d91d2) (w 0x46c119820c845f 0x9a612f8667041b 0x11d425885050955 0x200414288dd04db))))) (q (q (q (q (w 0x1ac447285c50cf2 0x139c001866911aa 0x23a411d88bc856f 0x2a9c4678001056e) (w 0x107c13488db11ce 0x295434042cd91c2 0x7e403488070496 0x19a42e28e130cf2)) (q (w 0xdc4472424b89ce 0x236c21288e90496 0x239c470897d11aa 0x92e2d68269059a) (w 0x21a42658c6311c9 0x19a441b88e884d3 0x29544038679117a 0x239c2e288cf1896))) (q (q (w 0x32b41bb80e2859b 0x233c09a83510532 0x92c45682cd11a2 0x236c27388e70b8a) (w 0xb36434826911ce 0xb34181c4090ccd 0xf5a166c8690996 0xb344704315872e)) (q (w 0x1f8c40a85d2859b 0x384c4f887c909b6 0x17142cb86690246 0x43447443198406) (w 0xe5c2d2410d8632 0x178c1d985188687 0x1f9c1a188e90cd2 0x2b9c3dc8a55101e)))) (q (q (q (w 0x237429a88cf08ea 0x70c08688d10b3e 0x97c46d88290762 0x92c4568597059a) (w 0x9a447385c510d2 0x235418188e10aa2 0x21a4166825f12fa 0x462582b6821b)) (q (w 0x92c456865f119e 0x19e44038a5510d2 0x19a411788e50b8a 0x25f446a86a711d2) (w 0x236c08688e709ce 0x436086820d11c2 0x43408984c111b5 0x38c2d08bfc841b))) (q (q (w 0x2b3c07588d106a2 0x22b447088cf11b6 0x76c33385ad0812 0x834119810d1052) (w 0x164086420d91ce 0x239c1b288ce80b3 0x41417c88e88497 0x123c1608d4111a2)) (q (w 0x83408688d71052 0x2374125888d11ce 0x16b433384bf11b6 0x233a02cc05911aa) (w 0x22b4106810d08d2 0x238446d88e700b2 0x92e00e8d8c80b3 0xd441b285771119)))))) (q (q (q (q (q (w 0x130402c88e511ce 0x233c08688db0226 0x92e25b824a80b3 0x32a41f3864d05d5) (w 0x165c53486d90ada 0xa642a342699b6e 0x1c5c6ff8d990436 0x2e440fc838b0f8e)) (q (w 0x22b447086690b8a 0x38c446878117fa 0x233c5e7822b06ca 0x130427386a711d2) (w 0x834086811311b6 0x16411788e511ce 0x2b9c4f98dfe856f 0xa1471742c18406))) (q (q (w 0x92c46e88e10b8a 0x239410688db09ce 0x23440868001045e 0x1a9c4748669056e) (w 0x22f446788e700b2 0x2fcc10a4059919e 0x1714134410d83f2 0x2860508586841b)) (q (w 0x146430e861b04f2 0x85420f8118845f 0x704292844e8233 0xe5c1ca81e3015e) (w 0x97c2cf83cd07a6 0x28430d40af8386 0x25467e40a18c3a 0xba405a40958cd2)))) (q (q (q (w 0x6c0108238816b 0x19ac336851a8037 0x1af402980908043 0x5b428e85170e3e) (w 0x27bc16e82b901ae 0x113c1d581c48123 0x4120b6c1b108de 0x6f415485a907d6)) (q (w 0x6c1568090837b 0x2464f78d99016a 0x267a05ac1eb0ad9 0xa0c15a41c18b5e) (w 0x8e6267853a838b 0x14f2134c5031ab9 0xf8c14342398472 0x28d445442b58aa2))) (q (q (w 0x1a9c2018400856f 0xba63588c62859b 0xbae0928b1b11f5 0x42c1a1c4230975) (w 0xdb423184a5098e 0x2004175826d11f6 0x139c2e286690cf2 0x1a9c11988ff120e)) (q (w 0x2414481866711f2 0xb4616888ec8217 0x16414c847b0b46 0x24140848791024a) (w 0x121c5a6840685d7 0x106c211810f07da 0x87c1ee80110012 0xc441498183009e))))) (q (q (q (q (w 0xe5c53f8ccf07ae 0x23ec0fb82eb120e 0x22bc47f865f11f2 0x46481810b0b5a) (w 0x11ec33c84f1111d 0x42458d80591002 0x4441b89070cd2 0x23fc2e2865f11f2)) (q (w 0x42c67785ad115e 0xc62008c903120a 0xbc2085c2031c46 0xc2468d410f8722) (w 0x27c43f88a551952 0xb9433c8801100e 0x139c08788ed0cde 0x17140858907037a))) (q (q (w 0x240c416890511f2 0x22bc101865b0b1e 0x154400888eb0b5a 0x6f63338cef11fe) (w 0xc2c0df80651ad1 0x21ac34d8369020a 0x1f1c6f38caf0bba 0x19bc17286e70e76)) (q (w 0x87e2a882030cb6 0x241c10f810f01c5 0x241447c810b08ea 0x16b4457858f1206) (w 0x6f447d866711fe 0x44475866719de 0x2c6c68088fa8217 0x171433c8801101e)))) (q (q (q (w 0x178c47c88ff09ce 0x241433482331206 0x6f608586a7120e 0x2004142826d11f5) (w 0x23fc27385c50cf2 0x195c0de8cef11f2 0x241411989070cd2 0x23ac481810b0d4e)) (q (w 0x104401540118022 0x278453489f71c36 0x3644047410b89ce 0xfcc32482e70ece) (w 0x1cec3c989d31802 0x165c23a84b30216 0xfac2b5410b8b8a 0x19e4336802a837b))) (q (q (w 0x4617480108057 0xe8c1ae8d8300b1 0x9d420a87dc843f 0x223c2ad81a30046) (w 0xc483897d06be 0x23e400c886b120a 0x38c10f801111de 0x23bc00189070696)) (q (w 0xcea008c9050022 0x2b401a421f8746 0xd62068a650816 0x11b2056c0b303e9) (w 0x19e430d868509b6 0x19a440387e7102a 0x1440f484fa8167 0x64435405185fa)))))))) (q (q (q (q (q (q (w 0x663518d5111f2 0x1a8c35584b9082d 0xc4c4fa88ea83d3 0x1a7434d81830bba) (w 0x16408288af0ba2 0xb3c16c809305aa 0x6447781e911fe 0xf2a0fac9050d46)) (q (w 0x2aac18742758d2e 0x2a412442e7844a 0x23b433782e505ce 0xda41cb839111d6) (w 0x11c431c82750d3a 0x11d435581f5099a 0x23e447d886b120a 0x154425f8d510b4e))) (q (q (w 0x23fc00c88ef03d2 0x23ba00cc0110d46 0x29fc475406d80da 0x75e0eb84868153) (w 0xb94098866f1209 0x23fc054832501de 0x1b435382a111da 0x22bc47d88f908ea)) (q (w 0x4c60c18cce8153 0x108c1ee8d1f0621 0xe5c18a8131090e 0x379c47f41f58d4e) (w 0xb94183873f0e12 0x121a124c0191206 0x2cd419f869d09ae 0x223c12480e30722)))) (q (q (q (w 0x2aac077820302fe 0x17740e781f511d6 0x1a9c00c88af0152 0x23ec32c88f900da) (w 0x90c166888e8153 0x60c05d417f80da 0x29fc18980bb87ba 0x23ac1208397062a)) (q (w 0x2a4083890502fe 0x1b435381130032 0x2a625f88fb11f2 0x60e03686a7106d) (w 0x2aac482810b11fd 0x240c478882d115e 0x23ac03686a70032 0x1b62738d068033))) (q (q (w 0x44c083817f1209 0x60c475801911f2 0x12fc47c88fb0152 0x4200cc01103b6) (w 0x6443580a98996 0x11ec71b82d08033 0x17444818059059e 0xbe467d88eb0b8a)) (q (w 0x12fc0ed866111f6 0x19a4054886b0022 0x20b448288f911fe 0x241c00188ef11e2) (w 0x157c68240118032 0x2a632b83850a92 0x332a085c4e70cf1 0x4a424a417f89d6))))) (q (q (q (q (w 0x9a434586490c8e 0x14144078afd1a02 0x3ec03281e28253 0x60e0818313199e) (w 0x12f20e7c5071905 0x382a0fac267057e 0x261a120c6b1058a 0xa1443e42438962)) (q (w 0xd8c02c82c70486 0x2004405880f0f66 0x90444285c50cf2 0x2224334800109ce) (w 0xd944328881059a 0x9061d8886b10e2 0x91a121ca9d0445 0x158419842498ad2))) (q (q (w 0x31cc0cd8777102a 0xbd4246842f0b12 0xe1461c87971432 0x1fec16e801d1586) (w 0x195425b802701de 0x99e067850508ea 0x9213ac11901b9 0x2c4437382f518e6)) (q (w 0x444f082df019e 0x1a3464a847501d2 0x1cdc3cc87b31342 0x206c4098819020e) (w 0x12d433a850518f6 0xb3411983fb139a 0x38c13a8659091e 0x221c1d8885d0f02)))) (q (q (q (w 0x35d414a4025800a 0x14144d084e901d3 0x1a9c25a8195139a 0x27c42eb42a18466) (w 0x4940718785139a 0x2684225834f052a 0xa844df85510b22 0x221c00884a10cb2)) (q (w 0xa8601288a9000a 0x62427f80e51871 0xe5c5fb83d7199e 0x78c0ca8288857f) (w 0x11d415f82d70896 0x41c33384af1342 0xa841fd89c905aa 0x22a400880c70762))) (q (q (w 0x221c01284a10cb2 0x14140ed4289800a 0x11d415f89cd0512 0xb5408384af1342) (w 0xa841fd89c90cce 0x221c1d88011018e 0x128432c88a9000a 0x22a2012c5ad004a)) (q (w 0x241400e8295059a 0x221c012891f139a 0x199c4d084af154e 0x65c45442898b5a) (w 0x1b4c3a1819d0bf2 0xa24282868d0f36 0x41c25780ef1342 0x16b45538667110e)))))) (q (q (q (q (q (w 0x124c01288d3123e 0x118c0ae83bc804b 0x57625f83f50812 0x65e0e482b30379) (w 0x111a010c6c10041 0x3c632b816701e2 0x113414b80130fd1 0x6dc38783b70046)) (q (w 0x6f6001894a833b 0xd441fd41c99382 0x17041968d308513 0x308c5d48200852b) (w 0x141428485590aae 0x16542f1845d08b6 0x189413d861a8403 0xa860ed82e884f7))) (q (q (w 0x2f520f1c1e30795 0xa8c6a542bf8b92 0xb460a183d0859f 0x1c745a1801b0131) (w 0x79c3e787370e86 0x4f200dc203031a 0x227a05bc13b016e 0x5a0c6c86501de)) (q (w 0x20c2b742038aba 0x34ea088ca030222 0x19c466940298052 0x242c00588b485af) (w 0x9ae13580588017 0xb96140828301ad 0x3a6274850501d1 0x37fa12bc25700b1)))) (q (q (q (w 0x114c6ff42e796d2 0xbc61b289c885d7 0xd8c2de836b00b1 0x92217cc6690cf2) (w 0x1cdc33282f503b2 0x200440689ef030a 0xb741e483690002 0x1cec4098094830b)) (q (w 0x26f40ec802d1422 0x61433c85bd19ce 0x12dc6fb824b1356 0xb7405f80d9110a) (w 0xe3c1c6891d15f2 0x6ac1e481e50102 0x21641a880e30292 0x8cc273800112d6))) (q (q (w 0xb344e583fb0cd2 0xb61d88a5d00b2 0x36426180fd026d 0xd8c0164095836a) (w 0x382a016c3b107f6 0xb601689c9010e 0x36c02e8665033d 0x8c08a80170102)) (q (w 0x21c1d8805914ba 0x22141a880e306c6 0x5e48181c1005a 0xec400b83fb154d) (w 0xc40c24017910a 0x297417c807503e6 0xd8c10189ab00b2 0x1e0448e8df70496))))) (q (q (q (q (w 0xfec71584e70cd2 0x33c1d88087005a 0x176c4e48e0b0382 0x240c4e48365114e) (w 0x229c1788902805b 0x16200bc02d002e 0x2344a7402d8282 0xb2402c4017802e)) (q (w 0x21e0f980588063 0x162046c27300b1 0x9bc02c407780ee 0x5061638058822b) (w 0x1620c2c25900b1 0x96c02c407580ea 0x6ae15e8058833f 0x1620f9c26100b1))) (q (q (w 0x1c402c406f80de 0x92612e8a6680e3 0x16212ccac100b1 0x2f3402c425b8dc2) (w 0x9863c4805884bb 0x162116c22d00b1 0xca402c426f8886 0xaf64ae805884e7)) (q (w 0x162163c80500b1 0x344402c42198432 0xb361a980588593 0x16211fc23f00b1) (w 0x2f7c02c425384a6 0x8e011805885f3 0x16214ec29d00b1 0x2be402c40138026)))) (q (q (w 0xc1e6a1805885fb 0x1620b0c16100b1 0x98c02c43098a6e 0xc2e219805884c7) (w 0x16201ec03d00b1 0xaec02c41f183e2 0x5360a680588577 0x1620d6c1ad00b1)) (q (w 0x29bc02c430f8af2 0xc6623d8058862b 0x162035c06b00b1 0x55402c41a38346) (w 0x17602e805882ab 0x162056c0ad00b1 0x33458b4059833a 0xcd87ca))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,974901),(1,1040449),(2,106115154387097),(5,7084238822330750910504),(6,968373986718318694),(7,1085476375002161297),(8,52),(9,8043699253276222578732),(10,9445732883617782431840),(11,16107511920),(12,2089012),(13,18278994567687548562168106983654359046),(14,103064173140964010541621273),(16,309522187094500574044067250180),(17,102815277228076),(18,9445602253384427774039),(19,38386973832962032150175769),(20,139646433468469),(21,4237626170582692005162320154660061527287152646),(22,89620734230572),(23,819265),(24,97318121644076),(26,8560262136582663970952),(29,693275741697817796392014520342),(30,869297542956974124),(34,7748752016770491319457928920629279),(35,819716709127995420),(36,7221379649562506696173298448048133),(37,131949784834132),(39,11678236816),(40,27039040424299668448327882749943917288008955666455),(41,119989614136321549866778630),(42,25390246427776782115610628),(44,475416431069304114243160154156),(45,8322031641),(46,8560081976654650449964),(53,869297544231649324),(54,14020088505352953012309),(55,79724056453164),(56,86321394720812),(57,12885819456),(58,86321126219820),(59,112710479093804),(60,93089354393389821237338117),(61,100067035119783),(62,72845086326153851257888901),(63,105015911309436),(64,106115691405456),(67,92919806599212),(68,102815142985872),(69,122607426191521),(70,1062946280089681964),(71,309521886043776930734474993684),(72,1391929019955170354164419892554751620249419502187062593104930633064454),(73,132504104607902),(74,968380033294082195),(75,3122235010845991046696866956687952678718963718),(76,3457018417376734261552372058804909469046194180),(77,131403519107230),(78,8782736475870869931911225108758545),(79,519997982211214556927826553360643860406292),(80,500914421684394363039394277599433283846150),(81,729667262273454108),(82,65289890285392777876488328),(84,3456788380182051319373970375968583368340193284),(85,9445602263283992420503),(86,72845824177901851374616620),(87,1153027619761102944),(89,571716916104356684868427363999525666357344),(90,107598382910851808959569965),(91,972865490711109768),(93,594283460402916228907131527265),(94,765079589112872284153543426068),(97,519972560543223766163619605086582148825094),(102,7221379649562506678158899602989061),(104,869297544702009446),(106,250090487439994155861417541637),(107,11437260579666835972134),(110,104465886945382),(111,968374535937269896),(112,3122224118154710326504808333859349507726180356),(113,1523770),(116,314466089676631061455127707677),(117,2089338278755760747854397173866502),(118,215421515808933400127878594564),(120,31241013734119481071129442502880728366821815664644),(121,127557778587750),(122,11437260579666835972118),(123,12544348970109601751060),(125,9371914363979919589494),(130,140200686117008),(131,11342643257),(132,4685981958111746170921),(133,14020088513050138386517),(134,886420382720331309042683936869),(135,9445881515598618779751),(136,7896075761092322844818),(138,1062946280492335148),(140,869299743725264998),(141,17249067104),(142,459406197741830160),(143,14093884482798926389303),(144,25691703047370651400871958),(145,108203546837467422882455593),(146,453124441942650032041201688661),(148,68623971440603044195764716551338033218),(152,1148540513479483551),(154,32644797613767974376046633),(159,968381683366830182),(160,106114751733804),(161,106114550341785),(162,465545827186529631992651023750842288627751),(166,119859318120492),(167,32611171546343281519524714724340545195096576172038),(168,10201030680),(170,66497819881750434291548204),(171,972895172692582409),(172,102762421346443917250895892),(174,11437949655698658222133),(176,8117409651884519751724),(178,6288121448413599198252961551015989),(179,12618144956902162473030),(180,84628054283738580041015316),(182,77380661285724537283264608),(183,995415928669397094),(187,15906414724),(190,107598567396306943423619108),(191,14020088513050473930829),(193,968380035038912630),(194,102815814148140),(195,106113677893728),(197,693273020434127527064704851988),(198,7895909108656132816919),(200,17046896705),(201,254443782487288410838054385887243193307576857169920016),(203,1148538315999813728),(204,38387564200851426981093421),(207,129205167022124),(208,309521886228262389717431394345),(209,9408681737044121247788),(210,968380035038912649),(213,106114751782956),(214,1153027620029538348),(215,29319919505400516405796893),(216,106114550341728),(219,88521223381088),(221,88521223315552),(222,12885942372),(224,12952928340),(225,106113677860960),(226,108203214755541699262930991),(227,5940563246247708852321),(228,17047224420),(230,140200551866512),(231,846786653761943454492775669791),(232,124825206662251983023669283),(233,61960547619021195602608132),(234,9445818463003671339153),(235,594283460402916228907601289313),(237,1777760),(238,103065612032041606598361113),(240,732894659248524234065264844838),(241,1153027619761291408),(242,7121267467951457411125),(244,140203907358822),(247,13208400242012188368963),(248,70124191552760394246045740),(249,97318255829036),(250,995384587889705057),(251,14362927207),(254,1049406888602738713),(256,487305453318821104032229343060777035440134),(257,8855094753502337826869),(259,51509674088281491799233474916081860612),(260,7140101456227307312071546056654865),(261,30529029805961730265759748),(262,38093820907857191876288392988749687470453105565702),(263,314473646385201228491623096361),(265,96218610196582),(266,100616656707686),(267,96218475946086),(268,7932969250889076572204),(269,100617059360870),(270,819750800968704162),(271,140200283332778),(272,11274821672),(273,819750800901554279),(275,38387564223370526038818852),(276,421996660355358394052522362193109764456468),(277,572019281593049113),(278,7121285486198257819692),(279,19185078831821678734368748074405028808873899016271049343090694),(280,8633995065286209020028),(281,17248559200),(282,1148536115030319257),(284,12986944727089064575008),(285,140203303379097),(287,1044928032014377004),(288,58336906480518640855326744),(289,574459190847246546381508247655),(292,8560081976653509591085),(293,37782510923167361879416857),(296,562195986370959680856852267883732960378914),(297,4219248810406530738278445800792108),(298,12618577296968697438233),(299,102816082649132),(300,102816619552812),(301,8117274541696272703532),(302,129205368479788),(303,14563876960),(304,6899875010021461950508),(305,106115422871596),(306,140200685805670),(307,1416251144520013889616379607622845385605849094),(308,14093884494345342296155),(309,792727003912568876),(310,1022608594833284245517178167381),(311,995408229403279404),(312,36264736058833528279646932762868325934935270539268),(313,106114751643692),(314,106115154387046),(317,13577312604388730732591),(322,124829523547186388200726629),(323,3991987215448883082575401922032945063151058948),(324,1157486681180823605),(325,32154452271064085514196674725389114153743715270662),(327,1720444884026351671),(330,275381711741022897986580421505348543170411919183167494),(331,121509793472608),(334,66497819985333225721593900),(336,16174817376),(338,824241753258901528),(340,140202699579488),(343,140203907735654),(345,140202699612256),(346,3991987215448883090003042157713701515154210820),(347,10469466140),(348,11437233557519181594646),(349,97318121750572),(350,869299193029853228),(351,111225344837136434384445481),(352,314474553079777633935093571625),(353,13577744952702140252264),(354,1153054008711536797),(355,65893984305373307787018284),(356,7010605007460470063148),(357,1153054011731345553),(358,1153027619761160236),(359,111225344864159682825396265),(360,9445602264932790157465),(361,1044941227764777105),(363,14093884494345543704638),(365,129359674893746038485884964),(370,11437481256048577126447),(371,38387564200851425773183014),(372,16175005889),(373,38387564200851425169088550),(374,13208400238713586335751),(375,102816619552937),(376,131948911960093),(380,104466155331628),(382,463042168869555217831149330476),(384,1711436585059000412),(385,17181638758),(386,869295344202227814),(387,129205166882860),(388,6899870506421901688876),(389,1153027620029595692),(390,972865490710093845),(391,1153027620029571116),(394,842273746169495596),(396,1153027619761135660),(397,13208945173718607781929),(400,279805581116707001827514982436),(401,122610244640864),(406,2292174755704602402217194485432326),(407,869299193499590809),(410,869295343665283174),(412,2089338271804474187570574700912676),(417,1144043512934940769),(426,869297544232288400),(435,314473646385412901522735800361),(439,940942028867007175288410570788),(440,16174817433),(442,106114550341789),(444,51343216404663848929828644010869293062),(445,93696104717478324525588505),(447,14093884494345543311407),(448,14610330273066020192322),(451,118207768846438),(452,311980235037580650697946431494),(457,7951551351285401217082552576319507),(469,140202699120736),(471,945851479941150849857674461286),(474,66196658585723574263423029),(476,130857454583910),(477,12885336109),(478,127556637737062),(480,12885336093),(492,1531307442095808565),(495,109412279795844),(500,106389051190801168848887833),(504,21878194247),(506,14430036070),(507,100067035111527),(508,9445881516147233398886),(510,1720444882952609847),(511,62870636617056572025176197),(516,1908838),(519,936856484901355622),(520,1711436585126076507),(521,633898146455031147736272863328),(524,17181769824),(526,972865490979594373),(527,15637749862),(528,77380661164109204261511325),(532,106115422830736),(533,1153061705292931248),(534,1153054008711536800),(536,32519671564290554878401720823532250727829821587462),(538,43610742339460662060297727983595726228658850527504764517887377414),(539,1044953874564694152),(543,140203773485158),(546,7969961813828170850406),(548,14026940512),(549,17181253728),(550,121510732996704),(552,309514329408669446731498463249),(554,7932969239342459592852),(559,1513262256791060496),(560,140203772993638),(561,118761685434470),(562,14429634662),(563,869297544702001255),(564,309519165702428380784952156185),(565,111225344855152483302187025),(567,9445732885817342558304),(569,1080978823225409633),(581,1071984266945257574),(588,8560181062994285052006),(592,100616656617574),(593,17047404663),(595,842268798367260816),(606,121510666272865),(610,1157564758318645345),(611,9372026982013452468326),(612,11437373172956055117849),(614,9445881489758954569872),(616,4706009290690640786664334389862453),(624,14564253799),(630,869299743725199456),(631,77682044064283521025646694),(633,945856315681529962104651432038),(634,122060220317798),(635,106115154231440),(636,1697280615260121800708),(637,163424709612943488351884935172),(640,2150175607069896720337866078683142),(645,118209782292582),(646,131952670482535),(647,15973269606),(648,999917878961684582),(650,381130873798179934303072853734261856043012),(651,1783450743219552262),(652,285879952189649324631225289022997450960780896705519622),(653,1783483732595408962),(656,1841997538375368710),(657,1769972933713297474),(659,31060032041904160473561124407502513469175244161040),(660,15973671014),(661,14093884496544566927422),(668,968380035039043728),(671,13134644792563942072356),(672,7971868421699069449160649796501540),(673,855786745819889767),(674,262470491963644309505084358662),(676,14462819345579271913478),(677,106114751733918),(678,51509978324425546537373823031492870148),(679,31058169933765299298646521563903526968614707052548),(685,95668317429913),(695,106115422699664),(696,108206203191135883687157858),(698,519972560441794387891505622361117085007878),(702,963874786412781720),(704,7895936133009253769302),(705,34156213151735780800331821),(706,7951650389209365051915210374381574),(707,158471136067117589551607054342),(708,31060344261868003356240127267890467952089834397702),(709,158475367750253137817556353030),(710,96768365895717),(716,262470491963644302907209203716),(717,33853834064321745101799440),(718,124827162323397161555517525),(725,529890931286154190801725481063),(727,16174817364),(730,2109620679594700226072283042725896),(732,140747756699688),(733,93696104703966974746763283),(739,3122275844730021576647270848406768853071298566),(749,12953395296),(751,309517654397525850770360270873),(761,13503584176538450182190),(764,11437553315291949621270),(774,126941897095542867908812885),(789,12544200349672429494291),(790,729669461565677692),(837,1720444884026638398),(838,103367511432038939215175702),(840,141303418437685),(853,140203907358895),(862,14499438098204019703812),(864,14647012050793696116740),(870,3481897),(871,3514709),(873,3547417),(876,107598567396306946577735716),(881,115759001083088888255914006),(883,15385134061506068627506),(895,3514649),(896,38387564200851425169113133),(900,3481959),(901,128657491853396),(903,12886425653),(909,2109509264084285687177835008262164),(910,3547433),(911,3219755),(912,84630747620963331917135892),(917,250091696476507745731731668997),(920,3449141),(923,3547445),(926,3449143),(929,3547447),(932,12482682909),(933,92917054832704),(942,106115153477655),(953,1044931881915957393),(955,3481969),(972,3514711),(985,3514721),(994,693275741697817789794676277265),(997,89070240825444),(1001,972863841443676305),(1012,864780198695960640),(1016,15237560108916392214578),(1018,89070240825468),(1025,2535603290470620616562527376277529),(1031,3383679),(1051,140754602696887),(1054,756690502862282780),(1066,7084410011900531949695),(1081,14093884494344469831742),(1082,140200283398314),(1099,12886179893),(1116,14647012061241271173124),(1147,12482936885),(1170,14093884498194169970782),(1183,732891939054745133107468615688),(1255,93091014735466093991051269),(1256,108203030288100962167349295),(1261,3416373),(1262,13134590746619634556964),(1264,3416405),(1266,3481957),(1267,13577312604388730216457),(1271,3383607),(1272,3383655),(1275,3416445),(1281,117659959255191),(1288,1032469801304868079467978063892),(1291,999920078253711519),(1292,3449175),(1295,3137847),(1302,105565330546729),(1322,3449189),(1330,1044953874094424196),(1332,3416421),(1336,6896781864114308599321605406228500),(1341,415961757322706005379592093700),(1344,15975132598552018321428),(1348,107598235323386772274356229),(1351,17181769881),(1356,106115422937238),(1357,106390084321065884673318929),(1358,1044931881915932808),(1363,17181253785),(1365,100066832883737),(1371,972865490711117969),(1372,12550619199),(1377,765076263939606970228950638612),(1379,111225861386506744800010320),(1380,8560149534498828394632),(1386,3449173),(1395,107599010140683813456879657),(1401,963840147567943775),(1406,3383639),(1411,93696104717478324525719593),(1422,1572948),(1424,267426182051991750787713015844),(1430,13208440776058035019846),(1440,11363446581224343371796),(1441,11363649243207575085076),(1445,102763306790159455309414420),(1446,95668116070537),(1456,13134590743870720876589),(1457,6899798442230055862412),(1463,104465886863513),(1466,7969714102104837202053),(1469,1044931881915957401),(1476,1044956624082018502),(1481,17114734808),(1485,9445881502955711479991),(1489,972864941223780499),(1495,121510733267131),(1508,102265051390005),(1513,118210252169375),(1518,141300197212256),(1521,118210252169363),(1523,7727912532637671866965966688362585),(1531,9408924951217222058144),(1534,106115422937254),(1539,14563639382),(1542,314473646274691918979631038534),(1558,14093884491596093177915),(1561,12544222866021097381913),(1564,19608019702233996458672799008914849812),(1571,141295700672576),(1573,13134568225872584024105),(1575,31133566412661804620914708),(1579,10330573028832560971783),(1583,693275741697817784297118154772),(1589,14093884494344469569567),(1590,111225861386506195044180016),(1593,12544222869320035377172),(1594,13134590746069945851940),(1596,85222352920708),(1597,14093884496544566927454),(1599,108203214755541699262816303),(1608,6711418933),(1609,14094172729670101770343),(1610,106389641527148872540528717),(1620,13134568226422339739683),(1626,693273020434064475570141560849),(1628,128657491853436),(1644,12885925947),(1650,12986944727638819987479),(1653,309521886043776930733535469588),(1657,140200014782623),(1659,12544200349122673451028),(1662,104466155282579),(1664,14093884496544365551703),(1669,8032705742153564118512365650313222),(1673,92367298699289),(1674,71284232806784039183714656296160665620),(1690,257522056795314166893839196185),(1692,250093207596888775321025060889),(1699,140753663361193),(1704,17181843609),(1719,103367511432038939215175750),(1727,1044943970637488137),(1732,85770296393781),(1734,102763306790158905553362969),(1735,2576145827663652890332513010057222),(1738,13577312601638340780073),(1754,7221379650771543236786418746949652),(1755,11363649242107258019859),(1756,126035128867282862048190484),(1758,14093884494345342271571),(1772,96768365985945),(1779,108203214796077944535818278),(1784,12886425725),(1791,13208440776058035019814),(1796,14462706750640181534754),(1797,12483272757),(1800,14093884496544902397999),(1801,38388006967746293205270566),(1802,141294761050176),(1805,12544200349672429264915),(1826,14093884498192760496190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296123 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c41fc831b0c71 0xad20cec6a30b4e 0xa144cb42b587ca 0x7760ee8cf68637) (w 0xa644078c930795 0xca64ee82270f72 0xcc6680828f1229 0x38a00bc0171191)) (q (w 0xd941a888a7061e 0x11e1b28046861f 0x754007807d02ed 0x33cc0e3800f8106) (w 0x2fdc355842109c2 0x351c16a800503d2 0x1f603980470052 0x4c418886ab0b55))) (q (q (w 0xc4c34e8b9b03d2 0x4c61cb8d5105d2 0x1cc023807d0052 0x641a889be808f) (w 0x362203ec39101c6 0x1aac4df801906ea 0x1f603e86a307a2 0x3aa0bbc4bf05d1)) (q (w 0x33c627804303ce 0x71e121824c81d7 0xe6c08280930595 0x104a049c6a30d36) (w 0x1a8c0ed816d032e 0x11c48f416d8b4e 0x312c3dc89f1033a 0x1f4238863b0b7a)))) (q (q (q (w 0xec433d860b099a 0x4c42d38093055e 0x1aac0b686a3044a 0x92c458407d8032) (w 0x4c443388c11196 0x5dc26681f7001e 0xdc40b685af0032 0x24c15786ab0d46)) (q (w 0x22c1e6400f80fa 0x3c16c81050d3a 0x6a007c6a30d56 0x16c443401b8b26) (w 0x16c1ad801880b7 0x132c007860b00e6 0x1a446a8400f9726 0xdc403940198022))) (q (q (w 0x6630580190006 0x273203ec3510021 0x3c0c8408b8052 0x3c4e640938032) (w 0x4c61a680e2820b 0x1cc35882c50632 0x30e20b6c60b0126 0x22a40ca834f0eba)) (q (w 0x11d4067891f02da 0x268425a85051a72 0x44251832b135a 0x182c0498073001e) (w 0x24c0398177020a 0x41600c88870c16 0x232c01281771359 0x182c04980730d62))))) (q (q (q (q (w 0x1ca012c9bf020a 0x41630580930542 0xb144324025804a 0x640a8836501c6) (w 0x24c03980250d62 0x62421641518c16 0xd94162889f03ba 0x544067807d01c6)) (q (w 0x139c0bb86b10022 0x24c03981c1020a 0x11a0a8c0250c16 0x22244d780110496) (w 0x5dc08281c102a2 0x1cc3588019001e 0x3e012860b0126 0x21cc2818e110b15))) (q (q (w 0xcac0f3820c804b 0x24e2338890808f 0x6445382250582 0xd8c0d68bc88033) (w 0xa14136889e820b 0x6410d814282a3 0xa44488bfd045a 0x661b283631792)) (q (w 0x132c19a81bf156d 0x5b6182822c8053 0x35bc24b8ce50239 0x1dcc1aa411d8a02) (w 0x384c0a0826303f2 0x1a9c087417786c6 0x227427381771156 0xadc44988a30022)))) (q (q (q (w 0x3c45485ad114e 0x12fc125889e821f 0x1a9c11d866710ca 0x19e40a8880082ef) (w 0x40bb88ab0cd2 0x3c45385c50022 0x22440a8c89d09ce 0x16b4454810f0942)) (q (w 0x504035410f9146 0x43e08785da80d7 0x43e08788970021 0x1cc428785dd0165) (w 0x165c5a185c503f2 0x634451883d0242 0x222c11981db001a 0x22440018895021e))) (q (q (w 0x229c43280cf0002 0x11a445140b3801e 0x222c00788a70166 0x2ce43288ab021e) (w 0x222c16080931791 0x22ac4518897021e 0x2272049c00f114e 0x2a6405582331006)) (q (w 0x171444b883d17fa 0x228c1958bc90cd2 0x229c087888b1156 0x2cc44e40ab801e) (w 0x2ae04988650156 0x414119840902a1 0x24c45188971122 0xbdc00c40938156)))))) (q (q (q (q (q (w 0x43c44580ab0126 0x41200cc8a3112e 0x24e44b80190d4e 0x1024333815103b5) (w 0x6444b86a71122 0xa6421540ab9146 0x22440558bc91642 0x3c45385c5107a)) (q (w 0x228c44b80190d4e 0x222c04988650656 0x643538837021e 0x664548011112e) (w 0x242049c2910445 0x7ec06b81d104fa 0x79c16e89ef0aaa 0x2ae27c812a8123))) (q (q (w 0x187413b827901ad 0x61c00c40b385ca 0x22e0458906820b 0x4b2087c143016d) (w 0x13e2090c19b13ce 0x62c05980e113ce 0x7941b1827281c3 0x136c0da81548257)) (q (w 0xd9433c83630032 0x1ec19d41518cd2 0xfbc24e80e50626 0xda42ee850f0772) (w 0x265c2828e451a02 0x159c204864b050a 0x201c57e880f14aa 0x79c2cb81511002)))) (q (q (q (w 0x3c334899b0096 0x1ee45f80110002 0x201c52a8ae71335 0x554025815082ab) (w 0x38c00888bf00f6 0x13140018e1500fa 0x28203dc08b001e 0x31ec5b089d10a12)) (q (w 0x5562f185910aa2 0x50c05b81110275 0x34042ee850f0426 0x1403483af132e) (w 0x203c52a877702aa 0x2004403880913e2 0x19a44cd804b02a2 0x8940008847001e))) (q (q (w 0x385400880051226 0x1f4071807b0006 0x1ee045800f098a 0x251447c83630359) (w 0x23e404588f70006 0x3c4cf407b80f6 0x12c0f383288223 0x19a400784091336)) (q (w 0x8cc33381110116 0x16e2025c07b11f2 0x12e025807b0466 0x251203dc1710141) (w 0x132c04580030096 0xc7400d404b9342 0x441b1830e8037 0x9cc19740a1801e))))) (q (q (q (q (w 0xd941b183690032 0xa520a1c66906ce 0xf320a8cd950b96 0x556334836706d2) (w 0xc320b8c00f1379 0x645a5868d036a 0x18341b28ad51432 0x22c23a84b10a0a)) (q (w 0x15c20bbc9bf0002 0x118c25485e30a1a 0x1a405f8b4b0c96 0xee20c3c13b026e) (w 0x249420483f50bba 0xef20c5c66918f6 0x50c20483f5042e 0x4045a688c51232))) (q (q (w 0x4dc09e84550206 0x6d420e87cb137e 0x17340164103812a 0x2b1a016c10b06a2) (w 0x178c286826902a2 0x23140c3852d0a22 0x258c4288069025e 0x2992097c50909fe)) (q (w 0x8a0a1c40907ea 0x178c14780e306c6 0x4bc06f89190286 0x203c56a87770316) (w 0x2004403880913e2 0x10743e58103005a 0x40078095036a 0xb60b889bf0cd2)))) (q (q (q (w 0x269c01683650031 0x12c0b889bf02ee 0x2462016c0110116 0x70c0088155015e) (w 0x2a3c204844b118a 0xb44df81710466 0xb626581c90116 0x232c09180af123d)) (q (w 0x2d843dc89f10b5a 0x8cc01680110cce 0x97c045800312a2 0x254411986670812) (w 0x256045825f0006 0x42057c1b70031 0x25604a80df86c6 0x225c0db841d00b1))) (q (q (w 0x25412f80110006 0x1f407141038116 0x40c11981ad0247 0xc3a58103812a) (w 0xb3448f412f8116 0x217408985e30036 0x4bc20488cb0386 0x40c4a882330cce)) (q (w 0x44001825f012a 0x26b204ac08b005a 0x6c48f8183024a 0x408984090bc6) (w 0xc4a8885d0022 0x69407d41039196 0x40c04a40fb935a 0x40e045804b005a))))))) (q (q (q (q (q (q (w 0xfbc07881cb0931 0x1414258816701aa 0x1e4c0ae89ad08ea 0xb744b7885d0e76) (w 0x356465891f063a 0x143c40a85dd0661 0x17e40fc873d01e6 0x39407185b50cea)) (q (w 0x4f409b803d009a 0x34c00c81b50fa6 0x3544ed8b43017e 0xc4a884cb0b2e) (w 0x44465891f063a 0x6e2f1801a81ab 0x44089891f01aa 0x18b206ac8cb10ba))) (q (q (w 0x303400c85dd0916 0xd433a83ef035e 0x5b4014806501c6 0x14142588125066a) (w 0x132c06a80fb08ea 0xb400880010206 0xc4a880950096 0x43c3fa40298116)) (q (w 0x1a45bd81f10426 0x50420f805d0996 0xb9a06ac00312a2 0x7e413180e306fa) (w 0x247c034824d038e 0xc4a88141000a 0xb401480d50b5a 0x16b45bd40298116)))) (q (q (q (w 0x160c0fc88cb0532 0x442f182eb0212 0xdc09f80a481ab 0x9246ec80070066) (w 0x1e03484cb083e 0x141425886e3023d 0x40419e89ad01c6 0x152c09d817b01ca)) (q (w 0x1a400383c3078e 0x4400084cb154e 0xc4a88005123e 0x4041a1400781aa) (w 0xfd423184c7094a 0x4a43d98c948067 0x165c16787e30fda 0xafa01bc4b10a0a))) (q (q (w 0x1ddc11b80b502ae 0x1e4c3cb871d14d2 0x7e41f781670f36 0xdc2ee850f0772) (w 0x132c2048033135a 0x1c46582a30b2e 0xa42e481eb01aa 0x44000800f12de)) (q (w 0x22c04a804b005a 0x19a400084f2800f 0xce06f80068053 0x4420484c30051) (w 0x19a40858801101e 0xb400385c50096 0x9b2014c08b012a 0x22c00189470812))))) (q (q (q (q (w 0x16043e940378096 0x38c00c8023007a 0x44136807d06ca 0x200401480370066) (w 0x1c33485c50216 0x22c025802d012a 0x161a014c4cb0812 0x187428481c508ba)) (q (w 0xbb463d852b158e 0x16442f18b6115ce 0x29543bb80290aa2 0x201c40489f1101e) (w 0x19a42e2810b1002 0x440008095000e 0xb4025808b0006 0xa613c861c800f))) (q (q (w 0xc00780a1129d 0x22c003800f1392 0x3c1b189c8805b 0x36417e80e28067) (w 0x6d45ba820300fa 0x253c17880191392 0x20c042800f0006 0x22c00380110066)) (q (w 0x107410140378996 0x644e481b51746 0x3c001894f05e2 0xa24071403d8996) (w 0x13c13983c9071a 0xbc400c81b5007a 0xd8c001800f129e 0x444e4802d006e)))) (q (q (q (w 0xb6045800f000e 0x232a00bc00f002d 0x21c1844037826a 0x12e648894a807b) (w 0x2794403806d0db1 0x1b62e287330e62 0x1ee43e1871d0121 0x1044180802b0b32)) (q (w 0x139c2cb85c50002 0x79c0368b43018a 0xaec043826a8057 0xde01b891e80fb) (w 0x285a041c00f1109 0x3bc48940918646 0x165c4424095932e 0x58c00c40a19102))) (q (q (w 0x2d6154808a814b 0x93c1228093083d 0x31612b821e8127 0xe741cf855b05f9) (w 0xae441840d599fa 0x16a01fc03f0082 0x734016404186b6 0xec4387804104ba)) (q (w 0x10fc287405b86ae 0x12e0f3804a81e3 0xeb410e832101e1 0x9741b482f705ba) (w 0x16c04280ad1392 0x51c03e82210096 0x1fd403a819f060e 0xd6c20d84230026)))))) (q (q (q (q (q (w 0xd6400c870f0046 0x247a009c3b106ae 0xd5c12e801300fe 0x4e1d8870f06b6) (w 0x10e4129843d0071 0xe8402b82310097 0x22c18a829d10ea 0x18b406a87f500ea)) (q (w 0x16e00c80030046 0x26fc0ec8339081d 0x32e421c843d0072 0x56c027814b00ae) (w 0x156c3fa807516c6 0xc04580c50346 0xb7400c80230c5a 0x104009805b123e))) (q (q (w 0xd5c1ac83b10e1e 0x3c4e482ab064e 0x1a01cc22106b6 0x5840a3804f018a) (w 0x8c316803904b6 0xd6400c804106ae 0x3c4e483b10e1e 0x15c025400786b6)) (q (w 0xb242ad804f02c6 0x51c03b80c50676 0xdcc55c82310116 0xe6011862d06d2) (w 0x2c40a584391971 0x96c0d9803102b6 0x8c316807100c6 0x314253833c8047)))) (q (q (q (w 0x1c011802d039a 0x4c02d891f0072 0xd5c1d8870f0082 0x1e1ac801906b6) (w 0x22a009c00f12d5 0x3c42c40238566 0xe611a802c8063 0xfa2016c2650059)) (q (w 0x7c02a4041896e 0x12e1958078803f 0x7202ac597059d 0x14233401d8966) (w 0x16e25880e880af 0x225a01ac0650069 0xbfc0a2405980b2 0x1f6329820080f3))) (q (q (w 0x99a042cc57012d 0x11a40234097863e 0x2b63258286808f 0x14204cc1e70131) (w 0x1a9c045405185f6 0x3561d0808a818b 0x22a074c3970115 0x118404540f18722)) (q (w 0x40628f808a81f7 0x22a081c3a90115 0xe64045410f874e 0x4a61cd808a823f) (w 0x22a08dc11b0115 0x1a6c045412f8756 0x22e34e808a826f 0x6209fc67b0989))))) (q (q (q (q (w 0x54c00c41438292 0x51e0a38018828b 0x620a4c14b0031 0x36400c407780ee) (w 0x52e0da801881b3 0x620a8c1b30031 0x36c00c41538372 0x1d603a801881b7)) (q (w 0x62038c0710031 0x69c00c41558352 0x586226801882af 0x620b1c2970031) (w 0x57c00c41678376 0x660ad801882bf 0x222063c0c701c1 0x40c045408982ce))) (q (q (w 0x311c01a847281c3 0x2a9c2d68437081a 0xd6034800f0996 0x40e06d80d90fd1) (w 0x2b5430680d50af9 0x124c1258d8d1216 0x56e43888ef00e6 0x5c6477836512a1)) (q (w 0x13c0b384490161 0x1fa40308075007a 0x50c0a482bb029a 0x2154011403d828e) (w 0x8e0b084d90122 0x1dc0b1808902bd 0xd041468023058e 0x23ba011c03d067a)))) (q (q (q (w 0x8c38740618776 0xbdc477806102e2 0x1661dd80588047 0x19c22480710161) (w 0xe7c15d804f02ce 0xeec01e833d05de 0x242c1a883651246 0x8e47789510046)) (q (w 0x363c059822f0d0d 0x386c1dd85610862 0x31cc54d8ceb02b2 0x12dc1a88a71008a) (w 0x29543bb87b3019e 0x27bc407873715aa 0x20244058871020e 0x2a9c400880d100e))) (q (q (w 0x1714334813f0cf2 0x3c49e883909ce 0x1cc4a588ef0002 0x171a01ec9510046) (w 0x16442a8820713a2 0x116c0108cea808b 0x9fc31085610b76 0xe2413c82830166)) (q (w 0x1cac1a8800102d2 0x1cec2ef81df05ba 0x1eb454d87e50df2 0x139c2e284b71b72) (w 0x3942324021819e 0x2a6c022802101ea 0x1cec3e386f90f5a 0xd446dc872b128e)))))))) (q (q (q (q (q (q (q (w 0x41c06784b70496 0xf449e883910e2 0x25442e2802309ce 0x23bc16e80731296) (w 0x5ec0b9813a8043 0x13a022c2bb067a 0x7dc109836502a2 0x40a030c0f901fa)) (q (w 0x2dc03081390782 0x2a7402e824d0fd2 0x1a447789510b5a 0x8401e80350996) (w 0x4ec1e0815680c3 0x11438740778576 0x18415d80770302 0x84265806911de))) (q (q (w 0x372010c8ef0776 0x124c0fb84ef01aa 0x894553800b006a 0x1fa2005c90b0b5a) (w 0x2f8c5e9804f047e 0x35417782f9128e 0x2c38783bb02b6 0xf44a880211216)) (q (w 0x2e47785ad0046 0x86189849f0115 0x17240f580bd1681 0x2d406a808a8047) (w 0xe4c1054035988e 0x3dc62586d90a82 0x1ccc57e86cf13ca 0x165c000872d0e6a)))) (q (q (q (w 0xf625980cf03ce 0x145c093816b0d19 0x1f9c22f827b01da 0x295457e86d3013a) (w 0x1b643bf87b90f86 0x242c32682e11172 0xf8c01e8b4305ea 0x20e42598d3507ca)) (q (w 0x79c2cb8001127a 0x23bc234832b019e 0xf600588b500e6 0x242c3dc82850069) (w 0xb7c16e86d91246 0x1cc00086490c9a 0x2c45a88ef03ce 0x199c1428c46806b))) (q (q (w 0x312c36c84090c8a 0xbd4396873313ca 0x76c01e8947006a 0x79c000807308d2) (w 0x2c45a832b019e 0x254201ac95111de 0xd603980350b8a 0x28b416e89cf0131)) (q (w 0xf647788391216 0x16402f80db0279 0x23bc4a88365015e 0x11601a887104be) (w 0x132c007813f0ccd 0x1024022803510e2 0x1404258849480b3 0x189413d8947055a))))) (q (q (q (q (w 0x11641f783f50c96 0x103c20586d918ea 0xf841f18a550eee 0x42c0d088071012) (w 0x165c000893d1072 0x171401a88710996 0x11427382db0f32 0x2c45a88ef03ce)) (q (w 0x1482030c40900e6 0x12c424a87e10a0e 0x9ec4a385f3055a 0xfbc1fa861b0c4a) (w 0x20e4207840b08b2 0x21c426585970002 0x139c16d8799006a 0x191c02c8409008a))) (q (q (w 0x1b6452a87e70cd6 0x79c2e280610c8a 0x1cc00588b511de 0xfd401c849880ef) (w 0xf8424484b1128e 0x1024030864700ee 0xd4438805f0012 0x11427382db0d9e)) (q (w 0x2c45a88ef03ce 0x3542a1400980e6 0xf433c80398cd2 0x29544f7871d100e) (w 0x2457387b90f86 0x139c2e2806d0e1e 0x23bc0f380730b2e 0x11401a800b116a)))) (q (q (q (w 0x4744a3400992a2 0x31d40fc82ad01e6 0x1ddc059893f047a 0x20244f7871d14aa) (w 0x1214400880d100e 0xc745a1802b0902 0x165c000893d1072 0x1ecc3cc806d0b8a)) (q (w 0xf940f384e705b6 0x2dbc5a6402b87c6 0xac485825901aa 0x1cc1f08077009a) (w 0xeec204800b116a 0x254402c8cd9008a 0x23bc01a88710e1e 0xed40a687e88057))) (q (q (w 0x12c44a383f5070e 0xac0d086470912 0x1c3c27382db0d9e 0x79c03989510776) (w 0x11400588b511de 0x2401a88710996 0x42c01c8df08013 0x201c01e89510b8a)) (q (w 0x29544f787370e3a 0x1cc2cb87b90f86 0xd4022800b116a 0x2b9c4a8402b8012) (w 0x23bc03980090056 0x264a5800b116a 0x141401380790571 0x2e57e89ef01de)))))) (q (q (q (q (q (w 0x2c24b85dd1b79 0x40778505096a 0x2c72005c80f15fa 0x1ec29540098012) (w 0x203c3bb89d118f6 0x178c400880913e2 0x1c7c12885228057 0x379c15882050e4a)) (q (w 0x44f789f10166 0xd62c8861d0aa2 0x1594179801f0259 0xd437b87b90a7e) (w 0x186c22e85310a66 0xd442c883630aa2 0x171433c817f0822 0x57c0f9833e803f))) (q (q (w 0x13fc07284f4806b 0xf6038815e8073 0x116071834d0021 0x13a026c0e90115) (w 0x247a02cc129023e 0xb7c16e893901a2 0x1fd40a1856e80bf 0x1c403a808105f2)) (q (w 0x1b639083c880c3 0x110421c83ff0119 0x3a409b406f80de 0x1d60a3833c80e7) (w 0x6c203bc10f0621 0x1e61e583cd0356 0x78a03dc153009d 0xb340aa815304e6)))) (q (q (q (w 0x15bc0a3804e8113 0x2460a18018811b 0x1e616684ed00f1 0x76067801d19ed) (w 0x6c2057c0f1026d 0x30b408c40b181f6 0x4bc13940b586d2 0x2de078808b079e)) (q (w 0x252c05ec1050615 0xd4447f402f805e 0xbe0178933137e 0xbc08d82330379) (w 0xd60a38034805f 0x9cc1258101134d 0x23fc16683cf1232 0x2204078808b137e))) (q (q (w 0xf2a068c0c5035a 0x2bc06881550136 0x314017899b01e2 0xf34094827281a3) (w 0x356062814b07a6 0x344076c3511265 0x3464a589bf11fe 0x177a079c30b1295)) (q (w 0xf2a07ac5bd03b2 0x54c0aa808104e6 0x23fc076894b01e6 0x6140fa40f3937e) (w 0x19a41b3802c81ef 0x246400789bd137e 0xda447f814b045a 0x1f2c06c809081f3))))) (q (q (q (q (w 0x9840318093010e 0x20403880f9118a 0x18e0a5822d0786 0x57c06d80d903e9) (w 0xcfc0c281f30032 0x52c1e48273028e 0x3b40178063010f 0x12f2031c9bf11fe)) (q (w 0x6426a833704de 0x12fc2224091814a 0x3c4de866906ce 0x220448c824b134e) (w 0x1112049c9bf11fe 0x16b425f8067038e 0x269c0488093118a 0xe2c03889190496))) (q (q (w 0xda41e18081071a 0x22044cd802f137e 0x3da048c8ff00c6 0x50c25e826f00de) (w 0x1c405280190292 0x5bc5c484bc80df 0x1d4139409387ea 0x45203ac0910792)) (q (w 0xcfc0a2826b01ea 0x54c0aa804f04ae 0x38c03a83c5078e 0x18c440822b06a2) (w 0x23fc00789bd01e6 0xbc068899b1296 0x130c501402f937e 0x64053813d0266)))) (q (q (q (w 0xba00cc07100de 0xf32017c8ff000e 0x13e0828bdd01e2 0x23fc4df8363005d) (w 0x18e07483cc805f 0x26fa03ac11b0895 0xbe01788ff06ca 0x2f7405780b1016d)) (q (w 0x3fc14981d68123 0xc4c1888073009a 0x314007802d0306 0x1c00440a781d2) (w 0x165c4e440078022 0xd9400840b1805e 0x1de108807681a3 0x2da070c12f01c1))) (q (q (w 0x35400340b797ba 0x221c05b812281db 0x3b6003810501da 0x382a079c08910d9) (w 0x440038105016e 0xdec583808481eb 0x27bc37f80ef0966 0x343968735135a)) (q (w 0x268407580cf1686 0x2dc07180f51196 0xbc0088aab0002 0x44c00381050762) (w 0x247a042c2f701da 0x21407a80b78112 0x4c2042c00717ba 0x440428007009e))))))) (q (q (q (q (q (q (w 0x15445448098809f 0x21740038887005a 0x1cb44f7800f0162 0x2d0c39989e50d9a) (w 0xbc465804f01a6 0x11d42598378810b 0x244071800d135a 0x2d0c042811301d6)) (q (w 0x232c003802f05ee 0x21602780d310ba 0x9cc443829305a1 0x3840fe831100e6) (w 0x247c07481db0cce 0x2f7406889a1010a 0x216008804f000e 0x13a048c02d10cd))) (q (q (w 0x4d401640e181a2 0x3b64658007005e 0x70c0768063123d 0xbc2e4800717ba) (w 0x232c00789c90546 0x221c0fe841880c7 0x21407089a100c6 0x13c0038bdd0022)) (q (w 0x31e4052404f80ea 0xad4248403d807a 0x1d6007891c80c7 0x71a042c00f1391) (w 0x5e404d40a59592 0x2bc04583cd0796 0xd44071808b81e2 0xf4c0a980588137)))) (q (q (q (w 0x22c02240598796 0x1a045c007018a 0x31404d40af805a 0x1660a080588137) (w 0x31d406682710a35 0x1b3c4f2815918e6 0x2d0439a87331586 0x33625b85910aa2)) (q (w 0x22c06280591195 0x344d64059800e 0x221c0758d3901c3 0x268405b80d50112) (w 0x440628059044a 0x22c003804f005e 0x2794024809880b3 0x10c4f786cf0d9a))) (q (q (w 0x313c39687350e66 0x247c06985931686 0x2a9c465802d014e 0x44c2748001018a) (w 0x746034043920a 0x12644384e9123e 0x1dc18980210175 0x3a4039804d01ba)) (q (w 0x3c06286670092 0x382010c88703fa 0x221c48f80eb003a 0x3a4189401d9196) (w 0x1be401d80e5003a 0x232c0f3832b1422 0x34c003802f0042 0x13c44384b709d2))))) (q (q (q (q (w 0x24144d080431342 0x1c027802f00b2 0x117411c83808043 0x39c27d86c10242) (w 0x8a463a4043824e 0x564639852709f6 0x26c00840498f8a 0xdba003c021000e)) (q (w 0x11a010c9f714d2 0x1cdc010803f09d6 0x1f8c3f787e513de 0x17142cb832b03ce) (w 0xce0198010809b 0x27bc1fe80390bf1 0x16440574039901e 0x13e443802f0066))) (q (q (w 0x1484338850918f5 0x1663b3876d0a46 0x191c0e784b11341 0xfc42828d010186) (w 0x7bc134857500b2 0x27c44078b2d05da 0x116c3dc829b15fa 0x15444ee870108ba)) (q (w 0xcc2e481990bc6 0x440f58001000e 0x13c0168073805e 0x221c00380030012) (w 0x165c2c88090809f 0x14ec0c780c280ef 0x22e15386190c26 0x179c2f0819b0325)))) (q (q (q (w 0x12dc63986210a76 0xe0c1c284348123 0x1174342868b0ce2 0x404580910c22) (w 0x12dc4d0408b896e 0x26b425f81648123 0x114199808b09fe 0x1ddc01f815907b2)) (q (w 0x203c37f86cf0f66 0x1cd43998ac313de 0x172417b8b410e5a 0x163c115811303d6) (w 0xbc01985910122 0x13c06780070006 0x142c46540458022 0x167418b408b923e))) (q (q (w 0xbd410a81190e5a 0x402f891f135a 0x17e04588cb15e6 0x7ac00480cf008a) (w 0x164404885970456 0x44027802f0066 0x1164d080070006 0x2cc2a086450b09)) (q (w 0x22e63985670242 0x2794024818f0a29 0x7ec4f786ff0d9e 0x1cb439a873303fe) (w 0x416e8b430e36 0x12625b8d3507ca 0x1542a082811c11 0x1ddc63981e11952)))))) (q (q (q (q (q (w 0x1ccc36786cd13ca 0x2460f585c90e6a 0x27943bb803f0115 0x27bc40786ff0d9e) (w 0x1cb439a873307aa 0x172417b8b410046 0xbc0f580070066 0x17a011c0cf096e)) (q (w 0x7ac001800900e6 0x8c06784b7005e 0xcc003822b008a 0x15202fc011009e) (w 0x1f1462b8c731b1e 0x1b4c36787e7013e 0x1f0c3e08a55101e 0x192432686d90f72))) (q (q (w 0xf541f1809105ea 0x8c02f81091a6a 0x42e484b7019e 0x8ac017801103d6) (w 0x1140198007009e 0x19d434740239342 0x54071836909fe 0x7e422c8bfd0622)) (q (w 0x203c3f38dff0c3e 0xdc3dc8a5513e2 0x8cc2e485e31896 0xa8c00380030012) (w 0xcc01788cb0b2e 0x176c11983030002 0x76c00380030012 0x2401181050022)))) (q (q (q (w 0x5606f80070006 0x4b42488d7f0081 0x32437b87850f56 0x8e25b819509d2) (w 0x5600a83610021 0x292019c5db1195 0x52c15e80690b5a 0x2400280150282)) (q (w 0x116c22e8058806f 0x31fc1348ac707e2 0x1f9c59681ef05da 0x1ee452a89f1101e) (w 0x1c2f189dd044e 0x38a020c02f0aa2 0x4e405c834f067e 0x2a741fb83df01fa))) (q (q (w 0x1740528b7b14ca 0x1400a81410022 0x1a400380030012 0x1c00180370b5a) (w 0x16b402e8a6503ee 0xc00480150282 0x2bc2658069000e 0x163429f40059196)) (q (w 0x19a4085880714aa 0x2400a8141000e 0x28a01bc02f0b8a 0x204038806f04c2) (w 0xd940a588f7057a 0x540a08011006e 0x5c00380030012 0xc004802d000a))))) (q (q (q (q (w 0x14c6854037800e 0x14fc30e852f0c56 0x178c5f3852b18f6 0x29543bb87b3158e) (w 0x1dc016880f15aa 0x200440388091016 0x22fc2e284e70216 0xdc00b88b7104a)) (q (w 0x44c00880050cd2 0x1c0018009005e 0x1b9c3848062800b 0xa3c409881713c2) (w 0x16442a886570cea 0xde00385e3005e 0x139437387090159 0xa3c01b8813102e))) (q (q (w 0x16442a886570cea 0xde00385e3005e 0x1ddc3d789d10085 0x1e2c56a89f10da6) (w 0x16442a887850f1e 0x1d0c3f180c68087 0xad43e789f10da6 0x30cc2488c730a9e)) (q (w 0x1cac0ef84e90086 0x12dc18f82dd019a 0x13a406481950b22 0x29a42c48db48087) (w 0x206c409873713c2 0x10a40714045819e 0x91c169803707ee 0x3340ec81ed03be)))) (q (q (q (w 0x50401782f705ba 0x12dc4b7885d0bc6 0x4406780070456 0x14e201bc5ad002a) (w 0x2d44d682bd02a6 0x1c33a80151a02 0x28440ef80ac809f 0xf8c23f85910e56)) (q (w 0x205c02286e70e12 0x19d416f804f1026 0xbc2c885510002 0x12dc4b7885d0bc6) (w 0x11606780070456 0x2a6415e817500f5 0x114071807f05de 0x540088037123e))) (q (q (w 0x93201bc8870012 0x14e43e68067021a 0x10c25f891f1a2a 0x13a402d81fd135a) (w 0x8ac0678037032a 0x25bc4d08887096e 0xbc2c885e310ba 0xc0048141000a)) (q (w 0x440008007002e 0xfd42684037802a 0xbc04b837d135a 0x8ac4b7885d083e) (w 0x247a021c0070cea 0x8fc01e404584ea 0x8c046806102a6 0x24c131815d13de))))))))) (q (q (q (q (q (q (q (w 0x26b407183f5097e 0xbc02280970086 0x26844b7885d083e 0x2401b88870456) (w 0x5400280110006 0x8e4658017000e 0x1eb4409809f0515 0x19a42288a110df2)) (q (w 0x1a1a01bc4b709ce 0x4846c784310052 0x11dc23c8c57013e 0x1ddc2b083d507c6) (w 0x23c40786d314aa 0x201c40485df19d6 0x8ac0678801101a 0x19a4120810b096e))) (q (q (w 0x401785c5000e 0x203c680831a8053 0x178c015801f0fc6 0x19a400185510b22) (w 0x211c000802f0b8a 0x1c00a822b12b2 0x287c1d7401f802e 0x12d44cb802b82ba)) (q (w 0xf60008669095e 0x2c1b486f700d9 0x1c04a8997004e 0x12fc015404385ee) (w 0x624055402b8002 0x1bdc3d583c90412 0x32c1b483850706 0x10c01385050016)))) (q (q (q (w 0xf40158095132e 0x50433485ad003e 0x44014887b0456 0x1400180090046) (w 0xbdc00b8007002a 0x76416985388017 0x16442d684930082 0x2ff447b401f805e)) (q (w 0x340440b8709021a 0x16442f1801f132e 0xbc2e280070cd2 0x244c13a80290002) (w 0x5c00880290016 0x1400380030012 0x9e4636400b8046 0x4842cc8a7b05ae))) (q (q (w 0xf8c23b8479013e 0x1ddc0f681df0ac2 0x33ac047880f0da6 0x200440688090bbe) (w 0x12dc11580cf0002 0x219c2e280110216 0x5c45b8825117e 0x1401186690016)) (q (w 0x22002c007005e 0xab42a4400b8006 0x166435e82d718da 0x4200bc007005e) (w 0x1ac465401f8e92 0x1c0018009002a 0x132465a8548804f 0x138c4d685410966))))) (q (q (q (q (w 0x2144b7801d001a 0x3ac0f38225000e 0x1ccc4f287350dfe 0x2d0c39689ef007e) (w 0x2c417b802f0192 0x4400f8027001e 0x8cc03c401f910e 0x2400a801f123e)) (q (w 0x7e06880070006 0x26b2013c14107a5 0x3426d846f04aa 0x1cb457e801d03b6) (w 0x9c4658b4301d6 0x41401782f70466 0x2400880cf003e 0x221c00a80070006))) (q (q (w 0x3411980b6801b 0x1c0018009003e 0xd4139400d802a 0x16642f08518803b) (w 0x203c3f882e105c6 0x29543f387b90002 0xbc2cb80070ace 0x29540be82f48053)) (q (w 0x19e440688070e6e 0x1c334802f0b8a 0x2f4091800c8057 0x241198015003e) (w 0x382a006c0070006 0xc0048233035a 0x3400fc011000e 0xce40164035802a)))) (q (q (q (w 0x2dc1e9837d0532 0x6b407182df0386 0x1c00180090466 0xbc00a801103ce) (w 0x8cc0d680e3069e 0x2401a80150022 0xcc00680070006 0x1c0018009006a)) (q (w 0x7e00a801e801b 0x38c18e834f016d 0xc0048233035a 0x7c00a8011000e) (w 0x2400f8033001a 0x3ca00fc0070006 0x3418e832b06ca 0x1c00180090466))) (q (q (w 0xce00f80150022 0x2240138aab10cd 0x7c0688233020a 0x1c0018009001a) (w 0x344a013c033002a 0x7c01388870bb6 0x1c0018009001a 0x38c1b280bc801b)) (q (w 0xc004823306a2 0x268400380150022 0x7e002800d801a 0xbc2e783e319d5) (w 0x9e00680070cd2 0x36c06c802b0405 0x8b40408019017e 0x139c1a880e3010e)))))) (q (q (q (q (q (w 0x440f3800f001a 0x52c017801f002a 0x6600380030012 0x204c563807d18f5) (w 0x8401687c70fca 0x1d441885c50b2e 0x2400684e70cd2 0x440f380070006)) (q (w 0x382a019c02f003e 0x2400a8011045a 0xca01ac0070006 0x6418e8035121a) (w 0xc004801f0296 0x101200cc011000e 0x14a41fa85dd0586 0x1024136887d097e))) (q (q (w 0x201c3f28a5515ce 0x42c01083e11002 0x20c05085c50342 0x1c33483650032) (w 0x79c007800d09ce 0x66017801f0022 0xce2a481ff01ad 0xcc03a838b0431)) (q (w 0x148c2cd853d0312 0x384428285031356 0x1cec3d68813006e 0x4c01880270b86) (w 0x11442ef80e31422 0x12dc23480cf0656 0x40f3801906a2 0x7c00780090022)))) (q (q (q (w 0x54017866909ce 0x4e0038003001a 0x153463a81690869 0x27bc37f89e50072) (w 0x6639687350e66 0x247c443801b0059 0xc004802f10ba 0x340098023000e)) (q (w 0xab400c401b8022 0x1245a189ad053e 0x247c69c80eb05ba 0x79c000800310ba) (w 0xf5419580cf000e 0x4469a83e507c6 0x12dc00980230b2e 0x151200cc02f001a))) (q (q (w 0x31ac3e28c7318ea 0x6400d402786fe 0xbc09282a48063 0xce009800d000e) (w 0xcc09d806509ed 0x4c443814b0996 0x1c00180090062 0x240098887005a)) (q (w 0x92019c0070006 0x1be4409809d013e 0x13746398a110f1e 0x165c0f380010ce6) (w 0xc42e82f7005e 0xcac06784b7000e 0x4c01180110066 0x317a012c031001a))))) (q (q (q (q (w 0x1c6c39a832d0dfe 0xcac28d88b905ea 0x1f0c3278a80806b 0x19c42df8c750052) (w 0x39401280350aa6 0x38c5fe8a9903f2 0x25bc42e82f703ce 0x1c00180090062)) (q (w 0xf941f1832b019e 0x8c2cb80111a6a 0x3401984b70026 0x27940134025805e) (w 0x1ccc40786ff0d9e 0xb7c17a872d0e6a 0xcac69a83e3004a 0x25bc01984b7019e))) (q (q (w 0x440f3800110ba 0x8c0178597000e 0x5b2000c00d0026 0x24443874900ae) (w 0x400980070006 0x6e00d80150022 0xd3c0718a990031 0x284437c803b01ca)) (q (w 0x34c00d84b70656 0xc004800109d2 0x8c00881e7000e 0x2724017800d0026) (w 0x21ea000c013001e 0x12001c001005a 0xbc00881110582 0x2684000800d000e)))) (q (q (q (w 0xe00180011226 0x8b400088f70021 0xe00a80030296 0xe001800110f5) (w 0x15340548ca900a1 0x201c39d871714aa 0x19e401080c10196 0x79c2e286570056)) (q (w 0xb74107802f0b2e 0x2600383250cd2 0x27942c28c750a45 0xbc3968733101e) (w 0x24fa007c00d000e 0x153405481fb022e 0x1cec38b8813002e 0x11c0258b431b6e))) (q (q (w 0x2426f84eb001e 0xb74026820f08d6 0x442e281e70b2e 0x1432b83250cd2) (w 0x211c48989a10222 0x40068007005e 0x1ec09540058006 0x55400e81e48013)) (q (w 0xe2c5fe821b0012 0x54008835101c6 0x3e00284db0013 0x97465481d30e15) (w 0x3040658a55175e 0x38c01588070716 0x6840f386790012 0x17142cb822b06a2))))))) (q (q (w 0x3c42381110022 0x1400180150002 0x340038669005e 0xd440a74003803e) (w 0x44400885c515ce 0x194c3348001108e 0xc0178593000e 0x1417b83b1003e)) (w 0x44ac80011342 0x441b280070016 0x11342 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h30 h64 h92 h100 h122 h123 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,Z924,(R u100 Z1862 100),Z2853⟩,⟨⟨(R u71 Z319 71),(R Z3954 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),Z2126,Z3230⟩,⟨⟨Z526,(R Z4029 u90 90),Z526,Z526⟩,Z1362,Z2383,Z3439⟩,⟨⟨(R u71 Z748 71),Z4119,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2630,Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u101 Z1898 101),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z344 7),Z3973,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1191,Z2205,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,Z1399,Z2430,Z3524⟩,⟨⟨Z779,(R (R Z4138 u106 106) u126 126),Z779,Z779⟩,Z1592,(R u124 (R u100 Z2681 100) 124),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3918,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1002,(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨⟨Z443,Z3991,Z443,Z443⟩,Z1213,(R u100 Z2258 100),Z3322⟩,⟨⟨(R Z620 u5 5),Z4068,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2473,Z3578⟩,⟨⟨Z802,(R Z4157 u114 114),Z802,Z802⟩,Z1640,Z2755,Z3782⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3937,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1105,(R Z2034 u36 36),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4011 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u57 Z1244 57),Z2335,Z3384⟩,⟨⟨(R Z703 u94 94),Z4090,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1517 30),Z2557,Z3633⟩,⟨Z875,Z1712,Z2808,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,(R u100 Z1867 100),Z2858⟩,⟨⟨(R u71 Z327 71),Z3959,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R Z2138 u58 58),(R Z3234 u64 64)⟩,⟨⟨Z535,Z4034,Z535,Z535⟩,Z1366,Z2392,Z3477⟩,⟨⟨Z758,Z4123,Z758,Z758⟩,Z1577,(R (R Z2644 u113 113) u123 123),Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,Z973,(R u37 Z1906 37),Z2887⟩,⟨⟨(R u71 Z367 71),(R Z3978 u126 126),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,(R (R Z2220 u105 105) u123 123),Z3298⟩,⟨⟨Z570,Z4054,Z570,Z570⟩,Z1406,Z2437,Z3550⟩,⟨⟨Z787,Z4142,Z787,Z787⟩,Z1598,(R u124 Z2691 124),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3922 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z453,Z3995,Z453,Z453⟩,Z1220,(R u124 Z2268 124),Z3328⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,(R u30 Z1503 30),Z2484,Z3599⟩,⟨⟨Z808,(R Z4163 u126 126),Z808,Z808⟩,(R (R Z1653 u92 92) u94 94),Z2766,Z3787⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3941,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1121,Z2052,(R u57 Z3106 57)⟩,⟨⟨Z497,Z4016,Z497,Z497⟩,(R u57 Z1251 57),Z2342,Z3390⟩,⟨⟨(R u7 Z713 7),Z4094,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,(R Z2565 u58 58),Z3645⟩,⟨Z880,(R Z1735 u36 36),Z2817,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u37 Z1885 37),Z2865⟩,⟨⟨(R u71 Z332 71),Z3963,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),(R Z2143 u58 58),Z3245⟩,⟨⟨Z545,Z4040,Z545,Z545⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2409,Z3505⟩,⟨⟨Z768,(R Z4129 u126 126),Z768,Z768⟩,Z1583,Z2648,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,(R u37 Z1911 37),Z2906⟩,⟨⟨Z386,Z3982,Z386,Z386⟩,Z1203,Z2224,(R u124 Z3308 124)⟩,⟨⟨Z576,Z4058,Z576,Z576⟩,(R Z1419 u60 60),Z2446,Z3566⟩,⟨⟨Z794,(R Z4147 u114 114),Z794,Z794⟩,Z1606,(R u37 Z2703 37),Z3761⟩⟩,⟨⟨⟨Z158,(R Z3927 u114 114),Z158,Z158⟩,(R Z1044 u5 5),(R u101 (R u71 Z1988 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z458,Z4000,Z458,Z458⟩,Z1224,Z2299,Z3338⟩,⟨⟨Z679,(R Z4077 u126 126),Z679,Z679⟩,(R u30 Z1507 30),(R u57 Z2490 57),Z3614⟩,⟨Z833,(R Z1657 u92 92),Z2771,Z3794⟩⟩,⟨⟨⟨Z287,Z3945,Z287,Z287⟩,(R Z1127 u94 94),(R u100 Z2056 100),(R u57 Z3116 57)⟩,⟨⟨Z509,(R Z4020 u90 90),Z509,Z509⟩,(R u30 Z1300 30),Z2348,Z3425⟩,⟨⟨(R u7 Z725 7),(R Z4100 u126 126),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1559,Z2601,Z3663⟩,⟨Z891,(R Z1787 u36 36),Z2829,Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,Z958,(R u101 Z1891 101),Z2878⟩,⟨⟨(R u7 Z340 7),Z3969,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,Z2194,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z549,(R Z4044 u114 114),Z549,Z549⟩,(R (R Z1393 u89 89) u123 123),Z2415,Z3510⟩,⟨⟨Z775,(R Z4133 u106 106),Z775,Z775⟩,Z1588,(R (R Z2668 u36 36) u60 60),Z3722⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,Z994,(R u101 Z1933 101),Z2910⟩,⟨⟨(R u65 Z418 65),Z3986,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1208,(R u100 Z2254 100),Z3317⟩,⟨⟨(R Z596 u92 92),(R Z4063 u126 126),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1494 u89 89) u94 94),(R Z2458 u64 64),Z3572⟩,⟨⟨Z798,Z4152,Z798,Z798⟩,Z1611,(R u101 Z2742 101),Z3775⟩⟩,⟨⟨⟨Z179,Z3931,Z179,Z179⟩,Z1054,Z2011,(R u57 Z3013 57)⟩,⟨⟨Z467,Z4006,Z467,Z467⟩,Z1228,(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨⟨Z685,(R Z4085 u106 106),Z685,Z685⟩,(R u30 Z1512 30),(R u57 Z2503 57),Z3618⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),(R (R Z2800 u114 114) u126 126),Z3818⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3950,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1137 7),(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z520,(R (R Z4025 u90 90) u106 106),Z520,Z520⟩,Z1346,Z2370,Z3433⟩,⟨⟨(R u71 Z740 71),(R Z4115 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1564,Z2618,Z3670⟩,⟨Z917,(R u100 Z1850 100),Z2839,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u100 Z1863 100),Z2855⟩,⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),Z2128,Z3231⟩,⟨⟨Z529,(R Z4030 u90 90),Z529,Z529⟩,Z1363,Z2385,Z3443⟩,⟨⟨(R u71 Z749 71),(R Z4120 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,Z2639,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u101 Z1901 101),(R Z2884 u64 64)⟩,⟨⟨Z360,(R Z3974 u114 114),Z360,Z360⟩,Z1195,Z2214,(R u124 Z3295 124)⟩,⟨⟨Z567,Z4050,Z567,Z567⟩,Z1400,Z2432,Z3545⟩,⟨⟨Z780,(R Z4139 u106 106),Z780,Z780⟩,Z1594,(R u124 Z2682 124),Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨Z444,Z3992,Z444,Z444⟩,Z1215,(R u124 Z2259 124),Z3323⟩,⟨⟨(R Z621 u5 5),Z4069,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1499 u89 89) u125 125),Z2481,Z3579⟩,⟨⟨Z803,Z4158,Z803,Z803⟩,Z1641,Z2758,Z3783⟩⟩,⟨⟨⟨Z184,Z3938,Z184,Z184⟩,Z1106,(R u100 Z2048 100),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4012,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u57 Z1245 57),Z2336,Z3385⟩,⟨⟨(R Z704 u94 94),(R Z4091 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1518 30),Z2560,Z3635⟩,⟨Z877,Z1729,Z2811,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,(R u100 Z1868 100),Z2859⟩,⟨⟨(R u71 Z328 71),Z3960,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R Z2140 u58 58),(R Z3235 u64 64)⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,Z1367,Z2394,Z3488⟩,⟨⟨Z759,Z4124,Z759,Z759⟩,Z1580,(R Z2645 u123 123),Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,Z975,(R u37 Z1907 37),Z2892⟩,⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1200,(R Z2221 u123 123),Z3299⟩,⟨⟨Z571,Z4055,Z571,Z571⟩,Z1408,Z2439,Z3551⟩,⟨⟨Z788,Z4143,Z788,Z788⟩,Z1603,(R u100 Z2692 100),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1020 u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z454,(R Z3997 u126 126),Z454,Z454⟩,Z1221,(R u124 (R u100 Z2269 100) 124),Z3333⟩,⟨⟨Z635,(R Z4073 u114 114),Z635,Z635⟩,(R u30 Z1504 30),Z2485,Z3606⟩,⟨⟨Z811,Z4164,Z811,Z811⟩,(R (R Z1654 u92 92) u94 94),Z2767,Z3789⟩⟩,⟨⟨⟨Z188,(R Z3942 u90 90),Z188,Z188⟩,(R Z1123 u94 94),Z2053,(R u57 Z3110 57)⟩,⟨⟨Z499,(R Z4017 u90 90),Z499,Z499⟩,(R u30 Z1289 30),Z2343,Z3399⟩,⟨⟨(R u7 Z714 7),Z4095,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1554,(R Z2566 u58 58),Z3647⟩,⟨Z882,(R u100 Z1751 100),Z2819,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u37 (R Z1888 u5 5) 37),Z2866⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3964,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),Z2170,Z3246⟩,⟨⟨Z546,(R Z4041 u106 106),Z546,Z546⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2411,Z3506⟩,⟨⟨Z769,Z4130,Z769,Z769⟩,Z1584,Z2651,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,Z991,(R u37 Z1913 37),Z2907⟩,⟨⟨Z387,Z3983,Z387,Z387⟩,Z1204,Z2227,(R u124 Z3309 124)⟩,⟨⟨(R Z593 u92 92),(R Z4059 u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1447,Z2450,Z3568⟩,⟨⟨Z795,Z4148,Z795,Z795⟩,(R u30 Z1607 30),(R u37 Z2712 37),Z3762⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3928 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z3010 57)⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,Z1225,(R u101 Z2304 101),Z3339⟩,⟨⟨Z680,Z4078,Z680,Z680⟩,(R u30 Z1509 30),(R u57 Z2493 57),Z3615⟩,⟨(R u65 Z840 65),(R (R Z1658 u92 92) u94 94),Z2776,Z3795⟩⟩,⟨⟨⟨Z289,Z3946,Z289,Z289⟩,(R Z1128 u94 94),Z2061,(R u57 Z3117 57)⟩,⟨⟨Z512,(R Z4021 u90 90),Z512,Z512⟩,(R u30 Z1305 30),Z2353,Z3427⟩,⟨⟨(R u71 Z733 71),Z4101,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1560,Z2606,Z3665⟩,⟨Z902,(R Z1788 u36 36),Z2832,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,(R u101 Z1892 101),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z341 7),Z3970,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1186,Z2195,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z552,Z4045,Z552,Z552⟩,Z1395,Z2418,Z3512⟩,⟨⟨Z776,(R (R Z4134 u106 106) u114 114),Z776,Z776⟩,Z1589,(R u124 Z2678 124),Z3724⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,Z995,(R u101 Z1934 101),Z2911⟩,⟨⟨(R u65 Z424 65),Z3988,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1209,(R u124 Z2255 124),Z3318⟩,⟨⟨(R Z597 u92 92),Z4064,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2460 u64 64),Z3574⟩,⟨⟨Z799,(R Z4153 u114 114),Z799,Z799⟩,(R u30 Z1617 30),(R (R Z2748 u113 113) u125 125),Z3776⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3932,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1058,Z2025,(R u57 Z3014 57)⟩,⟨⟨Z477,(R Z4008 u106 106),Z477,Z477⟩,Z1233,Z2329,Z3359⟩,⟨⟨(R Z699 u94 94),(R Z4086 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1513 30),Z2551,Z3619⟩,⟨Z866,(R u37 (R u1 Z1678 1) 37),(R (R Z2804 u114 114) u126 126),Z3820⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3951 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1139 7),(R u57 Z2076 57),Z3211⟩,⟨⟨Z522,(R Z4026 u90 90),Z522,Z522⟩,Z1347,(R (R Z2376 u106 106) u126 126),Z3434⟩,⟨⟨(R u71 Z742 71),Z4116,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1565,Z2619,Z3689⟩,⟨Z919,(R u100 Z1851 100),Z2841,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,(R u100 Z1865 100),Z2856⟩,⟨⟨(R u71 Z321 71),Z3956,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),Z2132,(R Z3232 u64 64)⟩,⟨⟨Z531,(R (R Z4032 u90 90) u126 126),Z531,Z531⟩,Z1364,Z2388,Z3446⟩,⟨⟨(R u71 Z751 71),(R Z4121 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,(R (R Z2641 u113 113) u123 123),Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z365 71),Z3975,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1197,(R (R Z2217 u105 105) u123 123),(R u124 Z3296 124)⟩,⟨⟨Z568,Z4051,Z568,Z568⟩,Z1402,Z2434,Z3546⟩,⟨⟨Z782,Z4140,Z782,Z782⟩,Z1595,(R u100 Z2683 100),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1017 u92 92),Z1957,(R u57 Z2923 57)⟩,⟨⟨Z450,(R Z3993 u114 114),Z450,Z450⟩,Z1217,(R u124 (R u100 Z2266 100) 124),Z3324⟩,⟨⟨Z626,(R Z4070 u106 106),Z626,Z626⟩,(R u30 Z1501 30),Z2482,Z3585⟩,⟨⟨Z804,(R Z4160 u126 126),Z804,Z804⟩,Z1642,Z2764,Z3784⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3939,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1109,(R u100 Z2049 100),(R u124 Z3095 124)⟩,⟨⟨Z493,Z4013,Z493,Z493⟩,(R u57 Z1248 57),Z2340,Z3386⟩,⟨⟨Z705,(R Z4092 u114 114),Z705,Z705⟩,(R u30 Z1519 30),(R Z2562 u58 58),Z3641⟩,⟨Z878,Z1732,Z2813,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u100 Z1869 100),Z2862⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R Z2141 u58 58),(R Z3236 u64 64)⟩,⟨⟨Z540,Z4036,Z540,Z540⟩,Z1384,Z2401,Z3500⟩,⟨⟨Z764,Z4125,Z764,Z764⟩,Z1581,(R (R Z2646 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3903 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z976,(R u37 Z1908 37),Z2903⟩,⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1201,(R (R Z2222 u105 105) u123 123),Z3300⟩,⟨⟨Z572,(R Z4056 u106 106),Z572,Z572⟩,Z1411,Z2440,Z3563⟩,⟨⟨Z790,(R Z4145 u126 126),Z790,Z790⟩,Z1604,(R u124 (R u100 Z2693 100) 124),Z3759⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,(R Z1021 u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,Z1222,Z2276,Z3335⟩,⟨⟨(R Z647 u69 69),Z4074,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1505 30),Z2486,Z3610⟩,⟨⟨(R u1 Z814 1),(R Z4167 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1655 u92 92) u94 94),Z2768,Z3791⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3943,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1124 u94 94),(R u100 Z2054 100),(R u57 Z3111 57)⟩,⟨⟨Z500,(R Z4018 u90 90),Z500,Z500⟩,(R u30 Z1293 30),Z2344,Z3412⟩,⟨⟨(R u7 Z722 7),Z4096,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1557,(R Z2567 u58 58),Z3651⟩,⟨Z884,(R (R Z1763 u106 106) u114 114),Z2821,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u101 Z1889 101),Z2869⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,(R u71 Z1175 71),Z2191,Z3247⟩,⟨⟨Z547,Z4042,Z547,Z547⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2412,Z3508⟩,⟨⟨Z771,Z4131,Z771,Z771⟩,Z1585,Z2654,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3907,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,(R u37 Z1915 37),Z2908⟩,⟨⟨(R u1 Z389 1),Z3984,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1205,Z2230,Z3310⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,Z1473,Z2453,Z3569⟩,⟨⟨Z796,Z4149,Z796,Z796⟩,(R u30 Z1608 30),Z2722,Z3763⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3929,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1999 71) 101),(R u57 Z3011 57)⟩,⟨⟨Z460,Z4002,Z460,Z460⟩,Z1226,(R u101 Z2311 101),Z3351⟩,⟨⟨Z682,Z4082,Z682,Z682⟩,(R u30 Z1510 30),(R u57 Z2497 57),Z3616⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),Z2783,Z3801⟩⟩,⟨⟨⟨Z290,Z3947,Z290,Z290⟩,Z1129,(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨Z515,(R Z4023 u90 90),Z515,Z515⟩,(R Z1312 u58 58),Z2354,Z3430⟩,⟨⟨(R u71 Z736 71),Z4102,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1562,Z2615,Z3666⟩,⟨(R (R Z914 u90 90) u114 114),(R u100 Z1799 100),Z2834,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,Z964,(R u101 Z1895 101),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z3971 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1187,Z2196,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z557,Z4046,Z557,Z557⟩,Z1396,Z2420,Z3515⟩,⟨⟨Z777,(R Z4135 u106 106),Z777,Z777⟩,Z1590,(R u100 Z2679 100),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3912,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z996,(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3989,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1210,Z2256,Z3319⟩,⟨⟨(R Z598 u92 92),Z4065,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2461 u64 64),Z3575⟩,⟨⟨Z800,(R Z4154 u114 114),Z800,Z800⟩,(R u30 Z1620 30),Z2753,Z3778⟩⟩,⟨⟨⟨Z181,(R Z3935 u126 126),Z181,Z181⟩,Z1076,Z2031,(R u57 Z3015 57)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4009,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u57 Z1239 57),Z2330,Z3372⟩,⟨⟨(R Z701 u94 94),Z4088,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1515 30),Z2553,Z3620⟩,⟨Z868,(R u101 (R u65 Z1692 65) 101),Z2806,Z3823⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3952,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1143 7),(R u57 Z2080 57),Z3225⟩,⟨⟨Z523,(R Z4027 u90 90),Z523,Z523⟩,Z1358,(R (R Z2380 u106 106) u126 126),Z3436⟩,⟨⟨(R u71 Z745 71),Z4117,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,Z2620,Z3690⟩,⟨Z921,(R u100 Z1853 100),Z2843,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,(R u100 Z1866 100),Z2857⟩,⟨⟨(R u71 Z322 71),(R Z3958 u126 126),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),Z2135,(R Z3233 u64 64)⟩,⟨⟨Z532,(R Z4033 u90 90),Z532,Z532⟩,Z1365,Z2389,Z3469⟩,⟨⟨Z754,Z4122,Z754,Z754⟩,Z1574,(R (R Z2642 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨Z61,Z3900,Z61,Z61⟩,Z971,Z1905,Z2886⟩,⟨⟨(R u71 Z366 71),Z3976,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1198,(R (R Z2219 u105 105) u123 123),(R u124 Z3297 124)⟩,⟨⟨Z569,Z4052,Z569,Z569⟩,Z1405,Z2435,Z3547⟩,⟨⟨Z785,(R Z4141 u114 114),Z785,Z785⟩,Z1597,(R u124 (R u100 Z2690 100) 124),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3921 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1018 u92 92),Z1958,(R u57 Z2924 57)⟩,⟨⟨Z452,Z3994,Z452,Z452⟩,Z1219,(R u100 Z2267 100),Z3327⟩,⟨⟨Z628,Z4071,Z628,Z628⟩,(R u30 Z1502 30),Z2483,Z3591⟩,⟨⟨Z806,Z4161,Z806,Z806⟩,Z1652,Z2765,Z3786⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3940,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1115,(R u100 Z2050 100),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z496,(R Z4015 u126 126),Z496,Z496⟩,(R u57 Z1250 57),Z2341,Z3388⟩,⟨⟨(R u7 Z710 7),Z4093,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1524 30),(R Z2563 u58 58),Z3644⟩,⟨Z879,(R Z1734 u36 36),Z2815,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R u100 Z1870 100),Z2863⟩,⟨⟨(R u71 Z331 71),(R Z3962 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R Z2142 u58 58),Z3237⟩,⟨⟨Z541,Z4037,Z541,Z541⟩,(R (R Z1388 u89 89) u92 92),Z2408,Z3501⟩,⟨⟨Z765,(R Z4128 u126 126),Z765,Z765⟩,Z1582,Z2647,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3904 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z980,(R u37 Z1910 37),Z2905⟩,⟨⟨(R u71 Z370 71),(R Z3981 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1202,Z2223,(R u124 Z3307 124)⟩,⟨⟨Z574,Z4057,Z574,Z574⟩,(R Z1416 u60 60),Z2444,Z3564⟩,⟨⟨Z791,Z4146,Z791,Z791⟩,Z1605,Z2700,Z3760⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R Z1022 u92 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z456,(R Z3999 u90 90),Z456,Z456⟩,Z1223,(R u37 Z2278 37),Z3337⟩,⟨⟨Z652,Z4075,Z652,Z652⟩,(R u30 Z1506 30),Z2487,Z3613⟩,⟨(R u1 Z827 1),(R Z1656 u94 94),Z2770,Z3792⟩⟩,⟨⟨⟨Z285,Z3944,Z285,Z285⟩,(R Z1126 u94 94),(R u100 Z2055 100),(R u57 Z3112 57)⟩,⟨⟨Z503,(R Z4019 u90 90),Z503,Z503⟩,(R u30 Z1299 30),Z2346,Z3424⟩,⟨⟨(R u7 Z723 7),(R Z4099 u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1558,Z2594,Z3661⟩,⟨Z887,Z1765,Z2824,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3884,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z956,(R u101 Z1890 101),Z2875⟩,⟨⟨(R u7 Z339 7),Z3967,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,Z2193,Z3257⟩,⟨⟨Z548,Z4043,Z548,Z548⟩,(R (R Z1392 u92 92) u123 123),Z2414,Z3509⟩,⟨⟨Z774,(R Z4132 u106 106),Z774,Z774⟩,Z1586,Z2660,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,Z993,(R u101 Z1932 101),Z2909⟩,⟨⟨(R u65 Z415 65),Z3985,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1207,Z2236,(R Z3314 u126 126)⟩,⟨⟨(R Z595 u92 92),Z4061,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1487,(R Z2456 u64 64),Z3570⟩,⟨⟨Z797,(R Z4151 u126 126),Z797,Z797⟩,(R u30 Z1609 30),(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨Z178,Z3930,Z178,Z178⟩,Z1051,(R u101 (R u71 Z2000 71) 101),(R u57 Z3012 57)⟩,⟨⟨Z462,Z4003,Z462,Z462⟩,Z1227,(R u101 Z2317 101),Z3352⟩,⟨⟨Z683,Z4084,Z683,Z683⟩,(R u30 Z1511 30),(R u57 Z2499 57),Z3617⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1672 1) 37),Z2795,Z3816⟩⟩,⟨⟨⟨Z293,Z3949,Z293,Z293⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R u30 Z3167 30)⟩,⟨⟨Z519,(R Z4024 u90 90),Z519,Z519⟩,Z1341,Z2359,Z3432⟩,⟨⟨(R u71 Z739 71),(R Z4114 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1563,Z2616,Z3668⟩,⟨(R (R Z915 u90 90) u114 114),Z1817,Z2837,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,Z966,(R u101 Z1896 101),Z2882⟩,⟨⟨(R u7 Z343 7),Z3972,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1189,Z2203,(R Z3262 u123 123)⟩,⟨⟨Z558,(R Z4048 u126 126),Z558,Z558⟩,Z1397,Z2427,Z3519⟩,⟨⟨Z778,(R Z4136 u106 106),Z778,Z778⟩,Z1591,Z2680,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3913,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,(R u101 Z1937 101),(R u57 Z2920 57)⟩,⟨⟨Z440,(R Z3990 u106 106),Z440,Z440⟩,Z1212,(R u124 (R u100 Z2257 100) 124),Z3321⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,(R (R Z1497 u94 94) u125 125),Z2469,Z3577⟩,⟨⟨Z801,(R (R Z4156 u114 114) u126 126),Z801,Z801⟩,(R Z1631 u64 64),Z2754,Z3780⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3936 u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1103,(R Z2033 u36 36),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4010,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u57 Z1242 57),Z2332,Z3382⟩,⟨⟨(R Z702 u94 94),Z4089,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1516 30),Z2554,Z3632⟩,⟨Z873,(R u101 (R u65 Z1698 65) 101),Z2807,Z3824⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3953,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),Z2122,Z3226⟩,⟨⟨Z525,(R (R Z4028 u90 90) u114 114),Z525,Z525⟩,Z1359,Z2382,Z3437⟩,⟨⟨(R u71 Z746 71),Z4118,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2627,Z3691⟩,⟨Z922,(R u100 Z1854 100),Z2850,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
