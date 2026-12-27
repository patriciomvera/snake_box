import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13087719478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855876) (lf 62128917192721) (lf 141303956119745)) (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 1567303803656044572) (lf 3391803)) (node (lf 118209782210711) (lf 33539064504365) (lf 66527500755045) (lf 3359103)) (node (lf 35736342732825) (lf 15369543813) (lf 69826438291503) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 1695802) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 1761367) (lf 3162383)) (node (node (lf 14027202705) (lf 136353804124246) (lf 14027202705) (lf 14027202705)) (lf 62126769446957) (lf 123710025162911) (lf 3408201)) (node (lf 7969714099905612644488) (lf 12684992669) (lf 66528037642281) (lf 12214255623)) (node (lf 123705863938201) (lf 99135754527527676485861384) (lf 9445818464106941382832) (lf 98967321215016))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 128104984289445) (lf 53332287348761) (lf 3490073)) (node (node (lf 86321931657363) (lf 16644030584) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 9445746397716005126304) (lf 3473761)) (node (lf 51131384569877) (lf 105565935485086) (lf 136904835899593) (lf 15301640199)) (node (lf 93469629776035) (lf 12175328519692063703106) (lf 2105533) (lf 100067101294636))) (node (node (node (lf 7379382255801213173892) (lf 16107724912) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26941055131685) (lf 15101272265) (lf 3162411)) (node (lf 6641530511650192507012) (lf 34638307581975) (lf 57731273252903) (lf 3408241)) (node (lf 6375596055) (lf 565315) (lf 59930162339885) (lf 105563317338136)) (node (lf 99517413499043) (lf 8707854109071898083468) (lf 70927023808577) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 8855378520966094717072) (lf 3227907)) (node (node (lf 1433759) (lf 15435874383) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 15101305037) (lf 3375425)) (node (lf 1253401) (lf 35738221977629) (lf 62129454243913) (lf 3473791)) (node (lf 53330676293661) (lf 98530627489893313900199942) (lf 131407076245678) (lf 13087506460))) (node (node (node (lf 10000375941) (lf 15435874362) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 1540282755513507862) (lf 3326223)) (node (node (lf 1234000593027235859) (lf 131956428636256) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62125695639569) (lf 53332690018337) (lf 3539273)) (node (lf 972865490711117960) (lf 35738356244511) (lf 136904835916005) (lf 12885426183)) (node (lf 123705863905425) (lf 128107668906181) (lf 827445) (lf 13087604776))) (node (node (node (lf 40133852209157) (lf 13423370312) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957384) (lf 66526963769417) (lf 3277083)) (node (lf 10537312403) (lf 1482805) (lf 59930162274341) (lf 3375461)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 136905372803241) (lf 16107044871)) (node (lf 55528088969251) (lf 1679437) (lf 17248919741) (lf 109962706092076))) (node (node (node (lf 24740957888517) (lf 1597566) (lf 24740957888517) (lf 24740957888517)) (lf 130304007577765) (lf 14564270233) (lf 3375413)) (node (lf 30238650343447) (lf 1396149973036613654) (lf 1612345848116068390) (lf 3506545)) (node (lf 12819112095) (lf 1613893) (lf 16175177901) (lf 10201194520)) (node (lf 125905692598437) (lf 909391) (lf 70926621089889) (lf 12080242740)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 14564237461) (lf 3326211)) (node (node (lf 1187857) (lf 16643981391) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 1810589) (lf 3506497)) (node (lf 10330573015638421454856) (lf 106115557138589) (lf 57731273269289) (lf 10201653272)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 111225898279995991999184944) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 122060287959238) (lf 3211543)) (node (node (lf 84672462880915) (lf 131956697071716) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 106390194929471084095471648) (lf 3359063)) (node (lf 50031738724379) (lf 69823350956063) (lf 132506789404873) (lf 1597575)) (node (lf 8264866511433774596240) (lf 8560262142083443769540) (lf 140754200363224) (lf 117659019165736))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 32438613270563) (lf 15101272279) (lf 3260711)) (node (lf 10537345173) (lf 103915996881045) (lf 130307497435301) (lf 3424615)) (node (lf 8117414155484147122316) (lf 11806492703664705503264) (lf 9150634525732254580904) (lf 1032199)) (node (lf 29139809902597) (lf 14832771277) (lf 69826438225983) (lf 123156845821996))) (node (node (node (lf 774704907479523460) (lf 123158724870216) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709976289488486540) (lf 136903761928345) (lf 3522869)) (node (lf 47832447049751) (lf 12282282134) (lf 130857454854342) (lf 3424633)) (node (lf 14966579355) (lf 11953832472922519257092) (lf 15906480301) (lf 125354526933016)) (node (lf 99517413499013) (lf 1958095) (lf 17249018097) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 548922) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 14765719700) (lf 3482023)) (node (node (lf 11879456905) (lf 123159664394326) (lf 11879456905) (lf 11879456905)) (lf 35737416605737) (lf 69825498701915) (lf 3227973)) (node (lf 119307817394327) (lf 12953559197) (lf 66527500738633) (lf 11275395112)) (node (lf 123705863954585) (lf 44535120437257) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 319495) (lf 13893107776) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 122060220711062) (lf 3375385)) (node (node (lf 15944596496389) (lf 136354877866086) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 141302345441441) (lf 3195229)) (node (lf 18143888236565) (lf 69823216705583) (lf 128108608430249) (lf 14362001415)) (node (lf 2885984291) (lf 8560262142083443769480) (lf 140754200363224) (lf 131952670539816))) (node (node (node (lf 110511187435657) (lf 15302418532) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664867) (lf 123709622509769) (lf 3408169)) (node (lf 99516339626117) (lf 12148048020) (lf 129757741613220) (lf 3211631)) (node (lf 4228128799) (lf 1153027620231151776) (lf 7449960491) (lf 94568200896536)) (node (lf 55528894341157) (lf 13758931085) (lf 14093889002892771967038) (lf 136350985551916))) (node (node (node (lf 647215) (lf 136352864600136) (lf 647215) (lf 647215)) (lf 7449468967) (lf 6376087579) (lf 3473719)) (node (lf 118207768879251) (lf 1548349) (lf 1071984270166769830) (lf 3539321)) (node (lf 1318945) (lf 13490495621) (lf 69826572574823) (lf 10201579544)) (node (lf 8412526040113757855906) (lf 62128917192781) (lf 17248952513) (lf 12080627764))))) (node (node (node (node (node (lf 1106053) (lf 109963377180726) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 132505178579145) (lf 1157561459784024256)) (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 15101305037) (lf 3440955)) (node (lf 6715326495144419672198) (lf 33539064504349) (lf 57731273498697) (lf 3383707)) (node (lf 53328528777241) (lf 8412634141899923931268) (lf 110620845065368920025317422) (lf 10469457948))) (node (node (node (lf 10000343173) (lf 14362001466) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 52232775720983) (lf 3211535)) (node (node (lf 1543675923) (lf 14362329174) (lf 1543675923) (lf 1543675923)) (lf 62125695672337) (lf 123160269275294) (lf 3424585)) (node (lf 972865490711134356) (lf 864795044384964764) (lf 62129453998121) (lf 12214919222)) (node (lf 106113677893777) (lf 128106595147973) (lf 9445818463007429755056) (lf 100066832859176))) (node (node (node (lf 1630343) (lf 131954281152576) (lf 1630343) (lf 1630343)) (lf 792726454291169416) (lf 66526426882121) (lf 3522841)) (node (lf 99516071190675) (lf 7084346957107568115856) (lf 9445746397715736690848) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 105015575691422) (lf 136904835899561) (lf 15301927012)) (node (lf 1351717) (lf 1695949) (lf 1941725) (lf 11543199788))) (node (node (node (lf 7379454313395251101828) (lf 16643981379) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941055131661) (lf 16711950553) (lf 3244331)) (node (lf 1237015) (lf 170428463505446) (lf 61029808136231) (lf 3441009)) (node (lf 6375858207) (lf 581699) (lf 16175177957) (lf 10201096216)) (node (lf 125905692565667) (lf 663631) (lf 70927023743073) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 8855446076609906966672) (lf 3252619)) (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 15101304989) (lf 3408193)) (node (lf 84628054144109948558278664) (lf 35738221912093) (lf 62129454243881) (lf 3506559)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 1974385) (lf 109961632350236))) (node (node (node (lf 11074117765) (lf 16107044922) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 1540279456911376406) (lf 3490065)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 53332689952801) (lf 3195211)) (node (lf 1269787) (lf 69823350956091) (lf 128108608659657) (lf 12886007872)) (node (lf 123708011454617) (lf 119310502109321) (lf 2039929) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 1597519) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915941000) (lf 53332287234073) (lf 3391773)) (node (lf 12147925139) (lf 4094074917) (lf 13134568226422339960868) (lf 3391845)) (node (lf 8117288054694580748428) (lf 11806492703664705601584) (lf 132506789159081) (lf 16107233392)) (node (lf 29140078370853) (lf 6241787981) (lf 17248788669) (lf 11543371820))) (node (node (node (lf 95118293082253) (lf 13422420040) (lf 95118293082253) (lf 95118293082253)) (lf 103915728511117) (lf 16711884953) (lf 3391797)) (node (lf 47830836387863) (lf 104465886920854) (lf 131407277777095) (lf 3539313)) (node (lf 14966595743) (lf 55530505183301) (lf 15906676941) (lf 13892780056)) (node (lf 99517145063557) (lf 1712335) (lf 70926621089857) (lf 13893009460)))) (node (node (node (node (lf 1597603) (lf 136351656640566) (lf 1597603) (lf 1597603)) (lf 88859811120685952352403462) (lf 14832672917) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 16644694136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 14832738461) (lf 3522881)) (node (lf 10330573015638421438472) (lf 12953559221) (lf 66528037642341) (lf 10469212167)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 111225898279995991730552880) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 999917878962077846) (lf 3227927)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 106390194929471083827036192) (lf 3424599)) (node (lf 10404368998033204142098) (lf 34638576148527) (lf 132506789404841) (lf 13422878792)) (node (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 17181909224) (lf 123156577386536))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 58827831877675) (lf 14564384969) (lf 3309863)) (node (lf 99516071190661) (lf 103366241058964) (lf 129757943210180) (lf 3457383)) (node (lf 8117414157133615890572) (lf 11806492703664571285536) (lf 9150666052579047833768) (lf 1106046)) (node (lf 55528894308389) (lf 15906513101) (lf 1720445434923434078) (lf 125355869110316))) (node (node (node (lf 918828891648401540) (lf 125357748158536) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709974640019669132) (lf 9150593986187843141784) (lf 3359031)) (node (lf 84023517438318590189256710) (lf 34638576050203) (lf 130857454854310) (lf 3449251)) (node (lf 12819095703) (lf 13758963909) (lf 1080994217999302828) (lf 126454038577176)) (node (lf 125906229502117) (lf 1712209) (lf 17249018081) (lf 126455917625396)))) (node (node (node (node (lf 2483200005) (lf 1597498) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 14497120404) (lf 3522821)) (node (node (lf 14026940553) (lf 125358687682646) (lf 14026940553) (lf 14026940553)) (lf 26941055115281) (lf 69825498701911) (lf 3227975)) (node (lf 119307280507017) (lf 103915996946589) (lf 66527500738601) (lf 11543830572)) (node (lf 123708011454623) (lf 99135754527527676485877828) (lf 9445818464107210014928) (lf 136349911810076))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 1777753) (lf 3408153)) (node (node (lf 29139004497941) (lf 15436071014) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 9445746397716005191888) (lf 3318163)) (node (lf 51129505521691) (lf 69823216705567) (lf 136905372803301) (lf 14362402902)) (node (lf 2886000675) (lf 647245) (lf 140754200363224) (lf 136350717116456))) (node (node (node (lf 110512261177481) (lf 15435874371) (lf 110512261177481) (lf 110512261177481)) (lf 11678351531) (lf 136904298930391) (lf 3424553)) (node (lf 10537312389) (lf 103366241058964) (lf 1062977070777794724) (lf 3285391)) (node (lf 2080595991) (lf 9445602264933595480224) (lf 1941613) (lf 98966247473176)) (node (lf 95119098552483) (lf 15906611405) (lf 2105473) (lf 11543756844))) (node (node (node (lf 9961593105864873607174) (lf 13422805064) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 1810525) (lf 3506487)) (node (lf 100615985504407) (lf 35738222026805) (lf 130857387475110) (lf 3187075)) (node (lf 18144022470681) (lf 125907571875973) (lf 62129856897071) (lf 92369446043676)) (node (lf 8412490009117514285188) (lf 62128917192777) (lf 17248821441) (lf 12214288438))))) (node (node (node (node (node (lf 1204357) (lf 12214460470) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 132506252353741) (lf 3162371)) (node (node (lf 1302663) (lf 15301640271) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 1843421) (lf 3522875)) (node (lf 7895918115861830975622) (lf 33539064438813) (lf 57731273498665) (lf 3408255)) (node (lf 35736342732817) (lf 1630279) (lf 132507192058031) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 15033172026) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 52232641372183) (lf 3244303)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 122609909481630) (lf 3457353)) (node (lf 972861642219094152) (lf 1564735) (lf 66527500509225) (lf 475143)) (node (lf 123708011454621) (lf 110514274869385) (lf 991333) (lf 11274764328))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (lf 1044931881915957412) (lf 48934106505241) (lf 3195163)) (node (lf 10268876947) (lf 8855234388183685070992) (lf 9445746396616225063072) (lf 3514795)) (node (lf 103914654638229) (lf 1581121) (lf 128108474212521) (lf 15435874311)) (node (lf 24741763391523) (lf 1679555) (lf 1941693) (lf 105564659515436))) (node (node (node (lf 1155085) (lf 16644595832) (lf 1155085) (lf 1155085)) (lf 90673421238059478307651620) (lf 15101272217) (lf 3391789)) (node (lf 30238247673875) (lf 170428463505430) (lf 1612349146718330950) (lf 3457393)) (node (lf 10805829787) (lf 1614019) (lf 132507057823949) (lf 13087473688)) (node (lf 125906229436579) (lf 647239) (lf 70927023743041) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 125356540198966) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 14832836805) (lf 3293443)) (node (node (lf 1695919) (lf 16107044943) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 1810637) (lf 3440961)) (node (lf 10330573015638421454868) (lf 33538661785629) (lf 66527500755017) (lf 3539327)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 62129856716849) (lf 10469629980))) (node (node (node (lf 13221601413) (lf 16643981370) (lf 13221601413) (lf 13221601413)) (lf 57727649128487) (lf 12617996333166656798742) (lf 3358995)) (node (node (lf 10403094675) (lf 15033417824) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 106390194929471084095537232) (lf 3244363)) (node (lf 32437673631771) (lf 69823350956087) (lf 128108608659625) (lf 1597447)) (node (lf 123708011454609) (lf 128107668971721) (lf 1693423836756508760) (lf 11274936360))) (node (node (node (lf 40133852274697) (lf 1695939) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 66526963769369) (lf 3277089)) (node (lf 86321931657349) (lf 4094074901) (lf 130307766132901) (lf 3539301)) (node (lf 8117414157133615939732) (lf 11806492703664705601568) (lf 136904835670185) (lf 16643981319)) (node (lf 24741763391493) (lf 5167947789) (lf 140753327849660) (lf 13892943916))) (node (node (node (lf 95118293049477) (lf 13893173320) (lf 95118293049477) (lf 95118293049477)) (lf 103915460010125) (lf 136904298930377) (lf 3473717)) (node (lf 47832447000599) (lf 12752183462) (lf 131407277777063) (lf 3252619)) (node (lf 10671579287) (lf 42336097181701) (lf 15906676909) (lf 117657945423896)) (node (lf 125906229469349) (lf 1695943) (lf 70926620958785) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 12214845494) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 14765719748) (lf 3416479)) (node (node (lf 9731940489) (lf 1032271) (lf 9731940489) (lf 9731940489)) (lf 62125695688745) (lf 1826911) (lf 3547567)) (node (lf 88520954929301) (lf 106115557073053) (lf 62129454227529) (lf 10470088732)) (node (lf 106113677910173) (lf 8486466157489704943750) (lf 111225898279994892218925104) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 109964048269376) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 122060287959190) (lf 3277079)) (node (node (lf 15944596496403) (lf 15301853284) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 106390194929469984315408416) (lf 3473751)) (node (lf 10604470418) (lf 34638576148511) (lf 136904835915977) (lf 1105999)) (node (lf 1335331) (lf 8560226109437932765320) (lf 17181909208) (lf 125355600674856))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 16711885015) (lf 3326247)) (node (lf 10268876933) (lf 12617949348) (lf 129757943210148) (lf 3506535)) (node (lf 1302559) (lf 141300197630113) (lf 9150666052578913616040) (lf 85772107743256)) (node (lf 55528088969221) (lf 14832738501) (lf 1720445434923434046) (lf 126455380754476))) (node (node (node (lf 647185) (lf 126457259802696) (lf 647185) (lf 647185)) (lf 8707709976289488437388) (lf 6376104027) (lf 3408183)) (node (lf 84023517546408279781031942) (lf 1414164371881812010) (lf 1071984270166769830) (lf 3473785)) (node (lf 14966579351) (lf 125907840344261) (lf 1957999) (lf 131951596797976)) (node (lf 125906229436549) (lf 53331750395977) (lf 17249018049) (lf 131953475846196)))) (node (node (node (node (lf 4630814725) (lf 13422362682) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 14765555860) (lf 3547567)) (node (node (lf 11879587985) (lf 126458199326806) (lf 11879587985) (lf 11879587985)) (lf 62125695672361) (lf 53332690001951) (lf 3342663)) (node (lf 88520954912905) (lf 12685058221) (lf 57731139051561) (lf 12080021511)) (node (lf 88521223381137) (lf 99135754527523827993837576) (lf 8892402629997261095088) (lf 10470015004))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 53332287348809) (lf 3424537)) (node (node (lf 29138736029701) (lf 136355548954736) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607913) (lf 8302034753247350751392) (lf 3375457)) (node (lf 33537319477269) (lf 106115691372719) (lf 132506789388489) (lf 15033171975)) (node (lf 11208532131) (lf 745551) (lf 2105581) (lf 11275321384))) (node (node (node (lf 110512261243017) (lf 15436636262) (lf 110512261243017) (lf 110512261243017)) (lf 11678343330) (lf 136903762043081) (lf 3457321)) (node (lf 12147990677) (lf 103366241058964) (lf 1892455) (lf 3342703)) (node (lf 6375596059) (lf 1153027620096835744) (lf 62129722712109) (lf 100065759117336)) (node (lf 99517145063587) (lf 14832738445) (lf 70927023808625) (lf 100067638165556))) (node (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 53332555816989) (lf 3522871)) (node (lf 118209782161559) (lf 35738222026797) (lf 1908841) (lf 3219847)) (node (lf 35736342749213) (lf 15369609413) (lf 69826572574767) (lf 94568469331996)) (node (lf 8412526037914533249156) (lf 53331750363153) (lf 141303956250849) (lf 105565330604086))))) (node (node (node (node (node (lf 1335429) (lf 13893025846) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 132506252353737) (lf 3195139)) (node (node (lf 1433735) (lf 15302516836) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 15101304989) (lf 3350935)) (node (lf 7896026205551489900678) (lf 35738221977645) (lf 66528037642343) (lf 3441023)) (node (lf 53328528777233) (lf 56630687899719) (lf 131957436039342) (lf 10469531676))) (node (node (node (lf 13221568645) (lf 15301640250) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 1540282755513507910) (lf 3260687)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 1843297) (lf 3490121)) (node (lf 972865490711134344) (lf 35738356244535) (lf 132506789404901) (lf 1105978)) (node (lf 106113677861009) (lf 119310502125705) (lf 991285) (lf 105564391079976))) (node (node (node (lf 22541666164741) (lf 12885934144) (lf 22541666164741) (lf 22541666164741)) (lf 1044928033423917192) (lf 66526426882073) (lf 3244315)) (node (lf 99516339626131) (lf 8855301943827497287824) (lf 1876069) (lf 3539297)) (node (lf 103914386137229) (lf 70922862469153) (lf 136905372803273) (lf 15436144742)) (node (lf 29139809902627) (lf 13826097346) (lf 1810621) (lf 13087637548))) (node (node (node (lf 24740957921293) (lf 1032259) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307602444) (lf 16711885001) (lf 3522861)) (node (lf 47830433718291) (lf 170427993604118) (lf 1612349146718330918) (lf 3482023)) (node (lf 10805829783) (lf 1630403) (lf 16175177933) (lf 109961363914776)) (node (lf 99517413531813) (lf 778319) (lf 70927023611969) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 14832836757) (lf 3318163)) (node (node (lf 927837191354318982) (lf 16107823216) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 14832738461) (lf 3473729)) (node (lf 10330573011789929414664) (lf 106115557138605) (lf 66527500754985) (lf 10200743943)) (node (lf 53330676293657) (lf 127008023060679) (lf 111225898279995991999184976) (lf 13892812828))) (node (node (node (lf 11074183301) (lf 1032250) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 122610110881991) (lf 3195157)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 32437539397651) (lf 69823350956079) (lf 136905372803303) (lf 1105987)) (node (lf 7084274890716363292816) (lf 128107668906121) (lf 141303956185305) (lf 13892911144))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 32438747504683) (lf 66526426767385) (lf 3211559)) (node (lf 99516339658901) (lf 1387141674136010772) (lf 128108474179749) (lf 3359079)) (node (lf 8117414157133615939724) (lf 96718788228421268288176160) (lf 8855486620552901755048) (lf 16644104312)) (node (lf 55528357437477) (lf 14027432133) (lf 70927023726687) (lf 117659287601196))) (node (node (node (lf 112711552966797) (lf 117661166649416) (lf 112711552966797) (lf 112711552966797)) (lf 8707655931444491223180) (lf 136904298930329) (lf 3506485)) (node (lf 47832446984211) (lf 12752183446) (lf 128108608413863) (lf 3375481)) (node (lf 12819095707) (lf 55530236715013) (lf 130307497500845) (lf 123155503644696)) (node (lf 125905424130181) (lf 1827023) (lf 70926084087873) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 12885426234) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 120960776175764) (lf 3449251)) (node (node (lf 10805715081) (lf 1695870) (lf 10805715081) (lf 10805715081)) (lf 62126769446959) (lf 53332690034775) (lf 3178821)) (node (lf 119307280507029) (lf 12953559213) (lf 62129454227497) (lf 11274616839)) (node (lf 106113677910169) (lf 1646665) (lf 132507192074417) (lf 126454307012636))) (node (node (node (lf 188423) (lf 12885549120) (lf 188423) (lf 188423)) (lf 10920940892388331913224) (lf 118761685827734) (lf 3293463)) (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 141302345441489) (lf 3490135)) (node (lf 1286173) (lf 69823216705591) (lf 136904835915945) (lf 1695879)) (node (lf 2617548835) (lf 8560262138234951729288) (lf 16712007896) (lf 126455112319016))) (node (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380318601250) (lf 14564384921) (lf 3375401)) (node (lf 12147957909) (lf 12617949332) (lf 127558718357668) (lf 3539303)) (node (lf 2214846491) (lf 1153027620231151792) (lf 7449976939) (lf 92369177608216)) (node (lf 29140078338053) (lf 15906480325) (lf 1720445434923302974) (lf 131952938975276))) (node (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (lf 7449468971) (lf 6241869851) (lf 3424567)) (node (lf 100615582834835) (lf 1414164371881811994) (lf 127558852591782) (lf 3506553)) (node (lf 14966841503) (lf 15369576645) (lf 69826572574827) (lf 136349643374616)) (node (lf 6641602578041397330052) (lf 62127843418185) (lf 17248952545) (lf 136351522422836)))) (node (node (node (node (lf 78582687194285503361908741) (lf 647226) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298467) (lf 120960776175764) (lf 3383707)) (node (node (lf 14027071633) (lf 131955757547606) (lf 14027071633) (lf 14027071633)) (lf 35737416605713) (lf 69825498701855) (lf 3375433)) (node (lf 720660063086346376) (lf 12685058205) (lf 66528037642313) (lf 12080701492)) (node (lf 106113677893785) (lf 99135754527527676485877768) (lf 9445818464107209818288) (lf 94569274638376))) (node (node (node (lf 1237127) (lf 125357211287616) (lf 1237127) (lf 1237127)) (lf 128104984289447) (lf 66526963769431) (lf 3473689)) (node (node (lf 10182836931262867980292) (lf 16107159664) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030800529) (lf 9445746397716005191840) (lf 3440993)) (node (lf 51129237020685) (lf 106115691372703) (lf 132506789388457) (lf 15033491552)) (node (lf 11476967587) (lf 876623) (lf 2105565) (lf 98967589650476))) (node (node (node (lf 6198790635083801870468) (lf 16107044931) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 136903762043033) (lf 3522857)) (node (lf 12147925125) (lf 1499191) (lf 61029942616103) (lf 3375473)) (node (lf 4228112407) (lf 1597507) (lf 62129722662957) (lf 10201022488)) (node (lf 125905424130211) (lf 15906480269) (lf 70927023808609) (lf 12080070708))) (node (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 53332555702301) (lf 3359035)) (node (lf 118209782145171) (lf 35738222026781) (lf 62129454243941) (lf 3416479)) (node (lf 53330676293663) (lf 13758931077) (lf 69826438324327) (lf 98966515908636)) (node (lf 8412526040113556504708) (lf 62127843385361) (lf 141303956250817) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6446e87ab0532207419383490d12187c2da88fd0ce611543b3894305c9258e1b4841a92c30d3447b82e492bf121c20c495d8a7616c24adc4631255249e30a831d0f92249c494c3131069249e49385c70c29249e0658615063e1e2c4ac881d04be0b6400780050596106421d846308d61154438876710de249c0fd85b311de21ec27e88770656179c24d892892b306040c4876710e211ac495c4850831249e2d984cf124b171c20e490b8a5216ca47cc32d11f20d2a378c6910d871b1436146b388d616da277c5910ba60b7649c86de85971ccc42484ef05961f9c16e88350626185449782d48c2b032c16b42dd90f6212443684ef123218543b386b310f213bc16587e7124a176c27e82dd10ee17dc29f88710f56063c22685ad0de2185c3468351069a0a6417c87c903e60b5216ec6b310f20b2c3f389250c2a1d9c48581810f160c7c06e895b05b9242e27782cb0fce24942ed890b03da14b443a85790baa1c0430f8689069a0be416a490b8d6621e41a2858b0c06121427e84ef05961f9c49285db0f560a9c1a8868d0c2e1bc42d6843b082a133c2e082d48d6713bc49286150ece176c2f885f3121621dc438818f0d65246e0f689269217246c277458d8d261752165c6150ece13bc2ed85a710f217c42f985f510ee21ec4388835059616342db42cb831e169c43c82cb0d6714a42a188750f5615e415385d506a21a4e48587008b1b169c43c84ef10da21242d78918859b1a4c49585d68597063c2d38879064a0cb440182ef05da038c10182cb0b6e10ec22a886f093610a435886b30c3e185c31c86890d7a1c1c08684b30ba60b342c683528597169c43c84fd0a52150c43a87ab0af20a9c27386cf0c3e195c344823105960d4a368c6f30da1185630a8959106a20744a7c32b10f518564ac8835129e21c430a887a92b7169c3f384ef0bb607b43d58521054e0b5c17c85cb06961064346843b125925662fa88790b4e1f9c4abc0d712ab0c4c16b494f8be621e42d387e71297035c490c48508ca106230ac61512421f9c06b84571295248627785db0e6621b442485a710f217c422f88770b6e14a41c98875086e15e407180fd0baa2484401467d8c3a19f230ac4ef0bb621bc24d85d70e02187c34486150fce169c43c85f108d621dc4a7841909221e2c4a9c30912a306241a6494f81a21e2c1848189069e0a8415387c90f56251e2b681e90a86135230ac86f0bb6126c2eb87070c2e1acc38286150d02129c4a3894d88d6035c4a5c4191293172c16b494790de13bc43c88cf0852035c071873310920b5c16c82f9125e20744a2c0b102560bda49fc189069d24e638187009253248c40185d70e021c1c30f86170d121acc21480e305e224fc3d582a706a113be43985a510f216a43f38849125213bc3b3492988d6035c20c841b0b9612341c1803305b913be43985a510f217d441a85f310e221ec2d487e70bb61ccc424818f127213bc401832d1252187c344834d05f22502494c32d0ce624a41728455128703b443744ef927221cc2d288790bea20d42f98871031e21ec2f888770b521f9c2ed8733109224944a082f9063a1f24150834f0d121a2c30f86150e021b2c2ea85d70af2126c43a886f08aa13ba4a0c2d505ae032c46e493f8406087443a857909ce175449ec6d10de61c1a49cc8730b4a21e42fa88350be621c40c7887b0be221dc2ed87ab054e24e44928350927700bc00a493990e6169443c85f5106a17cc438887b0bb61a2430f86b10e0224e421d845510de126c2eb8429064a0cb407182ef100524e634586150d961a2430f870110e6169443c85f5106a21ec2f885db0b6e153c494880309de175c492c32b103913be2d487e70b4a21e42db89250be621c443d85f110ee17d44368849092a126c43784350862040427782ed0b8216f42df82d5078e0d0420a81c307b20a04142836904e2132c2af87c892531c04339832d125124de37986f0926b14b427949338936187c3588428926306041a9492f83ca07d400a492d8c2e1bc42d6492b8c3a1c32494c2e50bae038c0768495086a21ba493c4d50b920b52492c5db09fa1ccc43688490be217cc2fa887710f621c441a851709fe1eac43a85b708d611543b3886f0722126c48e880312470cb407685d712430b9448fc7070cef1bcc33b491d843a13da48dc91b0b6524662de8918923716f443688491233134c48bc37d078d245621489138e0e244637986b2921f15ac1e3490d831e0d42485c7030d1119c6223886e8cd71874338463b8cd61bfc31d4909818a1062483c1a9011d241606e82da8c531a74309c07b0c2618a2481c19b035a023a480c0b305ad09760c7834c837f09d413881bf04b923fe37f868a91fb11ac2da48fb8e061b3a47cc2e311ef1a2447ac7030ce523ce00a822501560bc2478c005001e07ea477c5490b6523b637888eb8de61a32474c00100f6181c37e86228c170004304c60b0c11239e30e869291cb12341e348e380020f0430486ed0d59238633982e491bf1bfc33548dd83ba07ac00a48db8a66087412448d98416139a46bc2d505ae07ac061801491ab124c1e340f181e2127421448d387f211fc25a48d188fa125c25748cf919e10fc224886e919f22642218870919b10fc226876c91970ddc20a48c9901210fc40548c7905a1f6445e88c585fa0c9c461c2a10695) (q (ReplayFast.packedGroup 6 0x225c1e388e502f202b44568ac108c62b2a46ac869112e0f1c47280ad115a05e45608463118223544d88313158d23564348897078e23940bc8ac108a217141e98359098205dc25240ad82f2225c4348183031e1e7442388d506320d641ef814f02de054c0568134959f0df4566c5a511692b2e2d388c095932304563c5a70ff12b162d487f895871194560c4c5079e105255fc1710269238630f80ed11c12af629a85b093cf279c32e4abb88da16d255ac325064e2ad255cc6190cb92ade192832704062ad61768814956717ac15089e284b709f412d4ab1843a0bb2557c5ed0312278e4f185ac955b06f44b348f3801e02ac47982f105120bba555c3d307a21732554c4fb0b0e0a0c146835691d723ac11b4aa78de6196a552c1f305b52a8e29384d4954317c44774a9f8be622b254ec23715370d44475c8eb0cb52a661fd818f07420d4454bc8eb0d452a561fd84b4952703fc1784a9185fe2a42356c6ad07812a460c0834c951f063c546c2a700a208dc545c11315131974373863e950f15c453b416d81fa10da057c0af02d9235646a8a8586321732541c5f5108d2a0619282ec94ff117c2da4a7d830629ee028811294f311bc2da4a77862e17d42e64a7581fa0bba539c52d09a929c644b886905f20c0c180879d0fb62354537c5710b99290e434889714860f1a536c21505d929ae1be84d894d30bf41a54a67840613a2532c37308a610520b6c16d0269298e028844f14ae297c0874a618b5a043452fc6f70c831b143204a5d91d618f2523c52d148d241e0cc890694b711242d64a598a460fec1cf4a57889e16b252ac38f0a5613da529c20b05c5294601b803905cd28ee282820b0461285629484f291f30c1c47c491794760f541e3490f865a17941a546b18a7617fc2d9441f890a118c20f42018e061ac20fcc1f9000e08023c7c37d082913462d287950b4e1dfc3c787890e2a243c49780cb09a2239420e44d18b4e1dfc38a85a50f2a1e2449780cb03da1dec1bb84d10f16149448b85ad0876112420c84850f25245e2d3877f0f1e1e242ed89b106262852487c5a50f2a1e3c3c489170b4a1e543c78789121e1362527c52b131d293648b8414949707bc1c084d6942b28543c24a4981f6023a523c1df09a91c0638087030cd129163c78789078d0ac6158808e89bf0b8c26f85d4948723941b9841485830b04159808e948303f44f24a3f8af2126c2ec42ab855610042ca4a3d872a14e41c84a3b8b9a159c1e34a398af2142c46c4a3787d60fc42ce4a3582e2128a519c7f703a622ca518c30913d128be19b82e4945b15e42c74a2b81ba2802514c1ed05b1289e067831f05ad289641f85631085288e19b88469443126c2eb4a1f8b4e1dfa50ec0cf05ad27f620f837713f9286e17d87a494330c7c16d4a17818e0b5a4c1c54d1305235e39f885511ad28562f0879c91af0c7c46b4a138b4e1d6a508c2fb0ebd283e18382fb0f85283617d8782941709240de824a92d725ac3674a099166281e2d487f6940b1e6c501c0d11403124420c49ff83be091a4fec5a50f6926ce2a089b293f70c744fcc1e105b526360f9898c93ef169c3d049f583c22622325c6ff0c9527ce0f683770ac6136a4f8c31d13df15a42e649a9856e26a24f6c4bb098a05ac0d749eb843a091a4f4c99306a5279e30c86f493cb0e3c21b49e391da0d4a4f0c1e71311277e2f885b293bb158c26a49db8b4a1dc24ecc4670b6d275e2fa85b293ab0ee41db83730815274e2d3887893a311ac4e7c5f50b6927362d48872939700541b28367076d27262d287f0938f16a44594281850227160b4808e938717cc41e49c1842a0bc24dfc6190cd926f61f583ed077126ee2d487d28d971bfc36548d791ae26e60ee82d4936f0c4c16a46378a9a16da307c60f0c6d26d61bb84d8936716a43da49b191ca17324d7c47112fd26b64768350935716a43b849a98ad2168a4d3c1e91319191631886fd0c89269637f86649347032c05849a18b4a1fda4cfc47b083126762d487a09337030c16b49998b4a1dda4cbc5a90eb523fe47f86ca932b169c3dd4993859e237c345499188d20314092498f86ee135a4c6c56d09a9262e18782d493130c7416a498788ce15342ddc5f10b75260e2368982930b1f9c0f68872930717cc2dd49818b4e1dda4bfc5f50b7525f61bb84d29037206c393801492f70c4c4bcc1ed05a925de2a284d292eb15042dd497381ae107a4b8c7ab10e614fc43b42bd857a09224b7c0d708d204924b6c7e10bea1fda328c6db0ca116362c6834a92cb14a42d8493b8d260d3a499c9390d79237647a865685970b2c493886f11ba2592493c4550b69237608488dd124e0b2c3998849084224ec40180ed12da03743c585b5016610ec23188710306043443d89330c7125b646e82d69277259c16a82d7037a24ea4b5c7030dbd25a619b85d691bb237406b876705f20b2c2da846308aa21c44378313106a20744a7887a92b30b9408686738ce61c0c31c494f8656179c24d85d70e1a239c12e49438b8a1362494c07b0782188c37e86aa91bb24a417c892705961ccc424894310060b642d985b511fa070c46e831d12b213f422a87ab0f920a6440e8967040608c432d86170d1a253c1a4496785da0bc40b9810492cb23f43b349439286256618f89590f15250e18e87c905f2249c16587331092) (ReplayFast.packedGroup 6 0x28f21e3c737078d1a1e39a86a4806b00d4343436780860d9a1afc72f06bd0e561f6839487230fb41c8439387da0e4a1c6c7370d4d0d8e1f2836287170f941c5438987ca0e221b1c36307190e2e1b1838a87130d8c1c443c78e620f1a009c013078d002600483c6802300441e3401590c20052396c85500291c0e3b280148dff219400a46fd9002005237dc83300291bce3f280148ddb214400a46e790ba0052372c78900291b4e42c80148d8b21a400a46bb8f52005235cc7c700291ade42480148d4f213400a46a590960052343c72d00290d9e1b3801486bf0d7c00a43c5878a00521b2c3650029184634386108cab1a1c32a40018d760002319c6ed0c651a6e376869a8c0f1bf430346958dfa1ae2317c6fd0c5d01ee37d807a8cc31bec330401f8d2a007a32fc6950cbd199e34a86668d471bcc35146818dfe1a02049c6c5012518b636286b68c571b1435346258dce1b92310c6e70da5186e37386a481531c0c31680a8812718ac049407b8c4201ea306c62500f5007e30d801e8003183400046118c220002547c523151d23ce00888f2937f00dc4df4a8d8a462a321e0c3e90781245e1b289169583120c56042ab8bde0aaa51fc5e3147d28f61b38a3c842700e41094211807208422c1c3e90b050dc61b08370871b00ec1c6438b80760e2a1c4c03b071103d601b80f481e700dc0794063807a018a02fc03d00bd018601e806088130fac204440b87d6102a082c03f0209040e01f8102820f00fc083422580820892111c0410445089e020822689470fbc251438386ca0e0a2c3c3f10b0d12961f784a4872b0d9c1ca439186ce0e422c4c3f10b110e4e1b3839295eb00f457a411d807a047251ac3ef14692c7e2bc84e6963b10e443f4b1b81da10a2313c62700f5181e30380008e0b1a0437f87049633082c11946d98a36148445846ab81c610da342c6950d0919fe381867e85030274140464781fe0bba304c1330002182432343c18782160c35586fd0db12c5e49c86ee962b174c589c495086109c61ed83dd04e12c4607e843295fb208457e46db8eae074c3b843d187a20f6c2cf44c387de0fac26146278db6189a587c825105e126c4114b0d81f210d2585c0fd08692c261f883ed09f12c1e283851f10e90cf619f833d011d2c160ec81cb0f692c0e58185250a1a1eda581c7ab0a1e21d2580c7190a4a1cca57fc3fb0b292bf6393808e95f7038c24a843495f3125c213406b80d606740a946058df6181400046998dda1a6257bc42704021a7a08ec0970046047402f4af5812e008c08e806095e719cc0884af18a9216ea577c25f06452bb618982d295d70bfc41746af8d5e0f02574c8f706992b9e0e98517046d2b960888a5d06a5290e2338a4295c7114c20c4ae185f20c7455782990fb52b761fe839e938b0bc4177828913892b6e1a68327105d2b3e248841c958711c42a6805d076d2ade1938349156b23dc4a04aa988da16e24dfc0e901ca23a232ec9bf0cb929f622d85b494e317fc4774a4d843e259a4d8c21512cd250607682e4925f0e1c27442b985720ab4047491988962a52472c4630d4318042da4665889629f232dc75310d2225c30f80ad078e1a8445a882f0bb616f42df85c101ba035c06580df0f3a1de400a86cf118217c42f985f5117e22b4423818305fe0b544a089f5038606f43de87db156a145c153855f069a1a2c346868f0dfe1bcc37386650cb61b9413382370b2a019402883f310f60dcc1f0463d8de618f2367c61f15991a863fc864395aa187e05685bd112e21a447283c70ea624641be8a4d09b210742d788c1158e032c49740ad912e21a447283c7015a22b430f88b50ad60df452684d91362107423182d11591187e05688ad0c2e18762d288c08c331874321461788c616d2056c0ad105e1d4c4348acf11822b7430b87bd15b615342a185370a9221ec45a88bb117e0fec35087f9124e250445182f906260c741c388470fb617bc2af82a10b2a1b7c372861f0c321b3c34784e9156e0d3a350cacf1182185c3de8adb0a862b52311c62300f5185e56e8acf11822b0c3bc80ad112e21a447283c7105e1d4c11486170ace17142b5857107ae22fc45a87db082a10740e7843b08ce1154059887b07222a3402888470d421fe45388ade8d43225c3a988690196037c00a82d50b6606f4554854e8c2f2b745618779015a21a444b83c7105e26c417c86a106e60df443d88b5089601442d487f906260c7442387db0532073c11b865b0cba185c30c868d0c7e0d240888325064e038c17788148d4321a444b89b105f22b7456788c115861de405688e5082a107421d846708aa02cc43d88a300a216cc57088b51216136429d88bb03860b4445f83870ff2296416788df0d412b8602882f915be1fe4189831f063a211c3ce87db053229f40e78a89046d2b7e0e9863b859e18ec0894add89fa2b6e56785b311812b3e566889710d223941e3856b06fa26c420e84d905a22b1a561cac3159e1fe256cc38709c92b562d488b49587225c43488e5078e035c20c841d08d60df446acacd118102b644b886911ca0f1c0bc80ad0ef22b0c45688d50f3a06244238ad512ae1fe256bc0d705ad2b560568779159f23f456548d590d2225c1e388e5015a1de447e88c101a22b3c20e40ad91aa211c0c0879d015a1fe4569c31f15a3037416b40ad90d2))) (q (ReplayFast.packedGroup 6 0x309420d4c29887611a4232881d104a14945574bc78ebe205c3c18821154a1f0c42c8299178e20942428c27883a30961be8a8e978f17b42268aaf178e13f4292882b103a158c4be4c238b4e25543ef4c21891a2a3a60fc56b151d2c6e4118b0f1635307629f89dc98370d3c2ca8c198c4a1a3a60bc4550861100e20183e085630afc158425d8bce097260ac3870936139425986c30da923a602488e898270cb4172462984062a02104c4e709ca0824314838896e32dc41774c1182ce040a607c415083200c41c14483890610142624a4988360f5420c40b9808e02e408940eb867a0bb417782211491039e07580e711d130360e78a3b164e195a605c0ed088e0ba433d862d08513026288820b0daf13a436b867d14a5301e2e98c0585ba163a601c511070e0e741b484d29803126c2e94bff8222044c07180b305170bc416c8203038608ba111c4f709e20a2c1114bfd88b616c2215c42b05cd2fee16e859297f31e0406c86fa97ef03fc4f2493187c60f945d88b51073d05ee1538930828704b40bd814297eb0cdc5f9ca21123e25025f8c7e70a6a1fca5f7c33717db294c48f8b52865302cc552415786520d340ab82f68f0f080c17647138e261e1c49442e185c208d25f5c12b02992fa6149832f06952f9e10f84f297cb07cc4c54be3866e1752528c5770ba91c86528872097c3221442b874112512f7e150879e97bb0c4c2e685670ca12f6e171886905c9075602381d5046d06de11b81b704692efe5df84f297b30cac15382fb06952c8e3b5800916452f5e14c818113c52f562e68b47979a2d1a5e9c567167d0a6e14d823697a32cf42b38842979f15a42b88bba979b158c2b58bbb911e004c0048bba968f22c44438567002600245a34bcb8fea158c3f84bad8ad22eb25e4c7d70ac61f4a5e3c521054e063c4f14bc5853a0a9c3e2418b8096062c0894b238ed62c8a5e1c1f3178315b426c4bbf8406070c118495185fe25425dec0c701b21bfa5ddc01100292ee63e881f311492ede1958a68976b0c4c18f8784976722fc2fb88ac97630f8c1f48592975f0c7418f877c975b15b445849ad8a420a9c4d685ac8c9f0f8c1f384b28c0f181c3274ba98bf617e44544a558a5629525cec8810bee22320c6c18d175105860b08b9c97570fa41f385d29753012c154840101252e9e24f8b9c97470ce42be85d48ca31ebc5d146498aea13ca074c327069a1a2447a867f127228bc17182f505ee2e842eb85d501ca03a413c81bb08f204cc10886510c912e962b184d29747002400980110d712e861958b52973f15e42e944ab8b2612ac2ec4b9d8676175a5cdc8930ad628f21bac3750a56134a277c50b0af213ba5ccc57916a62e5e16e8590972b0a342c34b938b7a13525c8c32b15212e3e07182f0867f0d741ac833f05712cf641c8b3c971b15d42784b8b8d1224e42ec4b8992722d4a5c3c32f066218325c2c65f0c322dfa556c5b30e4e2c842e682d5155a0b5a5c1c56b167d2e061958a20967f1fac59f4b7f846e08d40e1820305b20bc405980e3021d2df617682f102e62dee055810496f3063c0c0879296ef201c009800900221bea5bac42916e7080431c4b7185e20a245b7c1bd04492db629484d496d70be416b4b6993121f425b3ca2110112d962788b6509ed29561c78a5509e22d96145858696c70c640a94b618ba6244e489842696bf156c2ba859096bb0cac1a58b5b8d262d4a556c02f099a07ec0078aac96b30ff41fa833296af16f42694b5588ba14d42db4b538af217521c5c60d0d360e2a5a8c6a30dc52d3e22e8974951f00245474b4d8a6a13ca5a5c8930b9a2c962b38a3c93df0c5c4f74a3d801228f219ac893165e2c92199c499093e24a2179c0510a4608da054c33506661834133826500d20bcc128860b137e02a25a4c29b00ce099a594c00916512d1e00886c4968b2a0c0564b4385ba16525a0c7eb0b9a159c59fc013002200243764b3d8026004400486f29677197c3544b3985c6247c2ea4b2190422c8259bc45d0b612a6602882a70a462a6259ac1e105a92c865978b209667285c38143f987f224a258ec0e316392cc655a8350965f17342b88008965b17c4595c52f0b652ca600880130d6d2c9e47a8a5294d30a645344b258b9a15c451e4a63866e298c5174b238026004437f4b218b9a15c4547c0130022206a531c86905c52966028844b14b121a61038868947b004c00886fc938717d44e148f3849e23a2434c205137d19ce0878673145d10ae33d862d0855219614e859490c3165455386e290bb0a842ca485990b21df417e878290b30bfc18587c290ab094417a48518be2213629785b0909701fc162484980ce0ff40494833839e08da400c24f05e91f96452851b0f651f1e42988810e7a23a23d4c883089a1daa39bc73711051e2637f84470dcd1d96381844d0dfd1cfe4668899088e1dba39dc8ad087e228a39bc43f10fd19c639b86710ecd1cde221844f0ed91cd639a876f089e21c239ac44d08921d9a398c3db07ae1072397c77b03a61e52396c36508391c6e2258a8e8e2b002c47947118a4a298a00ac74b00291c0e39f872c8dff1c4438146fd8e9e1bfa37dc7230df91bce39586fa8ddb1c7c37946e78e761bb2372c7470dcd1b4e38a86e48d8b1d0c36946bb8ea61b1235cc7190d751ade38d86b88d4f1ccc35b46a587da) (q (ReplayFast.packedGroup 6 0x14ec26983cf0507168c2cd82830b112ab62a38b36955302ec3324a8f986a1a22516c6931219088e27b81bd044527a629b85b292871bc41a8492587f6148c2c9491b8abe164240cc46715791c9e27287258da21c1c600471b8bc628b235fc65d05e5163e2f9861687ab12ec087c16b0949011e35f87df0b52209c02381c31235011e3ef85a9104e1c944168a8f0a521c9c2a08393103a2494415858f0f4a0f5408787c30ada011c40c89e9062e0c8423d8485081e205c6138782808f1c9441687df0b52209c5478541103a249441580470ebe163c3d283d5016617cc2fa871b1049043e392882d0fbe16a44138a8f0a8220742c787a5008e1d7c492882b07aa02cc14e82f30cb2237c16782f9060e043c4a14a8f8fbe16a44138c1f151e1f7a38dc71b102d2a3e2d488271042309426949258e4a20b4492881d1517151c4ef4925808e24943af4047808e0f5406a80c510352a262f88a398a7616ca492c58f0f4a0144392882d008e0f5405986bf0fbe16a441385f10a76158c40c82f9124a206c06487831472070c0fb82cf062e19bc40b8641030219940898825088a2ff44114a398d7e1f7c2d484d5104d24961c0802f09b51afe02386bf07a91c9602383d50b4e1f7c35fc0cb01be206a023c725008e13f42c787a507aa1afc2ed85f10bea20ac40b882f054e249440e85410a6a209c41485a90af21f7c06e80d713ea1e0c42c875f0f86157c0bd8c190b21249635f882f0bea205c2f988250be220ac02385db0b1e1e941ea80b307f624944148529104e16a43ef80d70ebe112c0c549258b1e1e94153804709fa15e42c986df11f624e451c84e70baa18a43fd46bf924a20ac02386bf0fbe16a441389430b8e27a62a0881d0a5220a41ea865b123615e42678415087611542318823104a2c3c1c385e316c1250e40c84cd12351afe492882b008e250c4f48a890d7e209a4f4c9e916412a261ea80d70ebe03743c184fd0b1e1e943e1829d039e249c2da88230876118c2078467104a2ab440e81830ff601440768a889287249441583d501ae1d7c2c787a501660b4418e83130f86205c2da84630822119c4128943103a1c6c0e78826924b011c27e858f0f4a0f54059853b0a8e209c40e85a90fbe037406b87830ebe0144492831d06261f0c40b8927039e060414c8823046e11145454925904220642b38012903327a42e64047808e1d7c40c86b31059248e0f282d490330f542d380d70fbd011e0238725905a16942d388270fbe1afe0f2891a8ba31be430c8664808f011c214c4550b6d062e0c782a700a20fec29181130c7e18f4312868d0d7e164c1a885d10965043e2fa8816808f208c4ef882b124606d42c787a507aa02cc3928819103e043c3fd882f0b66176c2f985f5104a2c3c40b818f054e10a449285d30e1a239c30c83510226062c197804701cd24962ba857917ce20a2214c42916e60432087c82301da248c417810f0cf60b9419689d7102d043e41180ed0b1e1e941ea80b30c8218b40878b1b00a217cc554881c9247248c40e8925151e20b2492c5a50b4e209c49287de951f10ec2db492583ca263a491c44f089611144168825104617cc5fe458f8b1e20b42d288270b4e1f7c0f6891b9042307c5358a8e8b1f0f54393891b09fa14dc2a185490a9a20a4413882b103a0e4c2d487df01ba035c06580df0f061d7c492881b13ea0b543e182f90626157c40b81810542163c23188250bde0fec2ca86eb11ce0d4a2c7c5b50bb617cc41788250af2112c1fd858f182a1b7c41189391629246e2db891b104e16a43ef83d501ae037c065892510360b5418988170ebe1c9c22a8463104620944178b0f0bce248c4d887fa93d32084610491b8b660f542ed891b0fbe17d42f985f1102e20944158b930166070c01781e903be1f0c507881b054203143af818f13d130de19286bd186b24e45104c09870e302248bc563122e134a611c62d0da92f1e3468348953314740288a89846e2a240884a4d972e3002492c1eb03ba206a1eac821184620841ea8373151d247616b85cb0b690f56492882d178e209c2d487df123a10641ea8383006616d42e582d29493112c54c46c18c361b0248ec925105a292440e895b0e4e11541c88a4d124a20b422a882308d61d7c21d8825178e209c2d487df0bb617d42d785f1102e20bc587882b031e248c1fd87fb09660b6448e86c703861e9432f8c33854e0bca526ca4910422a3c492882d08aa208c235875f081a2f1c413895b104a16a43ef87270e620dfc05685cd12aa2c3c18e88170bce248c3fd82d90b6614dc0fd800f1499292640e8369124a20b45e3882712b620942d487df10421c9c41483930a0630cc411843d070e25544178b0f151e205c2f3842714922d8435a846b0af2186c3af882b073a17c447780510f4930ce4ad8c3188aa10c421b8c2f82ea128a614c821151d309e41283fb0bde0a9c0c4830906a61a4436184b5096210f424a84311045308e610841c983f208460f48eb91d60d4a5e3c8211842208461349259042169441389250922309a492c5a70fbe169441387831846205c5e382f9063a1f0c4928c2914521e92614c377103a0a642928c290ebe060422789e3185b176c2f080ac98530ddc40e8525185620942428c29083130ae2248aae978f205c3c1882105b607b40f987a50f8621645e382991852) (ReplayFast.packedGroup 6 0x131c11483ed01160fbc16a82d7005e07ec0de82f1022e305c5bd4c778a5e222c63b8d230be21f3469a829910720c4c1ab4d35900e1f3469a8839181a34de19688969a6b17c41898c7706ad16862f88229011a020c1f583f10b42275c161471585aa07c40f082d70e2a0e32699c43110fd348669087ae9a63035c16c4d2f8b4a221a696c0fd087134ae4498d298b4a2d1a693c3ed07e213c2692c377076134864478b4715423482691c5a90fd534862d288929a3f0bc4055838c9a3b122c2604d1b83be076c2b94ce5915e33944524d19885227641234d178f721b6445e4a9b831e014454d4d15843e0bb2589c8fb1272310c5cf83851625344e47a893918262bee57d85d689571a3437184ab06a129ae3fa82a70f4115be0f1856f14d534463d982a71151343e2c58d050a2a1ed261cc0ed1871343641e8843106a211c66288409a1715c40094d0983c231c267ec7b30f561ec467e87b69a0f1fd45a987f296cf2d9c4054d059a0a145c29188729a0b22c428e88769a070dcc24784149a030bec4124cff865a163256ec45f08e2091a027c04f15b933f63dc8cc50f7933ee19b82e296ef12345bb4cf988ce232a631c5db18c5279e2908a5713ce0bca67bcb171441174e146859e84f7175c13d85d299770cb419587fa8c6b189c31a80f4990f22d4196880c987301440884bc799720bb40e08285068107460e881c70c152af65538bc68daf082c28286d6906714744194a9b953608d2081c431187205d458780050205192610186488e4b178c39245658aca2af20c5c44b031526c600689b0935b17ac4d640a9860a02a2634c5e316a503a62f280e886c30d8465d4b5987ce2d62526c5e314990ae618a82b898970fa462543f987c60fe224bc3e7092d30be2f18c2e831717bc0c540e7806e039a524c5ef14910cce1f3833293ab26f44ea460586c218124d8c00f13611c4e3c6871297b317945ec4849830e21224e2ccb3138915ee2968c86852b0a542bd4ad989fe2b625fdc5e517f52f762fc8bdc8e2b001438a4b818bce2e025d0c5e517412f262b18c68977b033c5de4bad975a2f224f7c5f913dd2ca63e68b28947b224c51e46a580861a921cac04307290e4e021839299eb0c4c48b4cf38a160a9c1184cf196760e7a677c0e3008a02cc0924cc38406330a676c0d319d707ac16c49638166258a674c37708352ba657482e294bb2974086442b841610aa673c7e7198a1fb2672c87319c7331444d4ce185f6011a66fc68d06a1042e18982d705e202cc0854cdd8876112c21e877702da228266dc21d19a9336606d86fc99af036c06486ec99ab14b427b4cd38a9e275a668c48d0ca1333e2fa8926999b00fc0218436999724e42ea410b81c6042a4b3c54313ad0e466598966848f010c1c84099813201841234cc9893630ea663c31909261732662c5090af2178c3934cc38a0613a2660c201084d32fe0b78340997b03fc21c43fd87fa12ca497c503125d32ee1b5836f11c5329e2f38ca699730bc40b982ec996f16242d04cb58bde063c1fd8c1a996700fc02082f092d725ac2c84a4d89fe15e45264cb1865e16042ea43d387a6102a657c1890ea932b60ee81eb0d7532ae06c8ca299530cdc5104b5b96b60d3a653c2f9008e2e04195893a994b0cac0234bf98f020c7c5fc4ca383d60b4a5fcc781142e0b5416b81dd17f127760f689dc994317c44544c9f86220b5a64ec5f50be2210a64dc5f50de5282e20c841501960d92113ca0b044d326618d82d28e4b15e439284e789fe139a02dc05b0495325e2f38a20905b0c4c416832b108932560c78c7a992703442348416992302f40248112991f11444954c8d843e0bc2011c1230046049a0fec005001e07f204cc2450132091a645c537043a13cc10e89e90be232265ca82ec990f07bc0ef836709ed321610e8c838a6e13da640c5370b6d31fe153834a8e4f0e1c3934c7d88a212146074b5d8bca2d72592c893164931ee028844b022531e61428289038131de045808d068531d618282f698e7004400480e098e30c6c4824c6f88fa12642574c6d87f612b20a0c0fd08ae10da09ec13d028212d2635c47d093212b2302c6050d2e0dc24d4c5f7135131a629384d298cb068c632423b84760ed2633c1ed183931960ca808e98c717740564c6188aa106262fc69304b931761b4841498b70e1421b442b81da11141c3842a98b3063c51081110c321c3262bc5d7126612ba5cbcb970ba92d462ca8b5107410b8630c865f05c204424afc0dd12bd2ce627b84f1040615d459c4c5581a2105a629c5430b6d314629485b6893b17f44ae4497893a125c49442b98346065419e82b8989f150c2d9457b8a1615ec2c94c4d8a9a2762625c57d0aee24a2624c34d14ba044238dc3fb0a121c6a27cc53709f1311e0e18c32988b10d4178828902ee0d02621c4ff188315e42724b1f89fe2c7a61fc28906812b662bc8ad8987b02cc20c4c23984610b215cc2b906ad30ee1fd84b2987310dc21881750156040a617c5d905ba2492613c203054223e2612c437185e305a610c6770e0e288260ac6f109652ff610e82f0972715b45c94bfb865e15f414b8bfb0bb12f9e19682e2972707a45b64b7383220d42590c045051e090a58dc38712252c563168426961f106c20c848d0705100606a841b004e04921fcc40107f11e1e3c384e6957b)))) (q (q (ReplayFast.packedGroup 6 0x148406c87eb112e0cb436b8883131a23d433b86890dde1c1c1a885ad0952175a4c6c32d1a7a0b8a36bc3a9054e1b5c37c88e70cbe243c17c82d50106224c1d482a70a42070c69e82308daf0cb40418893075217ac153852107d60fbc2d6843b090a12f40bc83510d1223d449c82e51a42175c211887e81b3020c2d3889281072e1443f86d70fd6263453c822907520fb404183eb1536222c54680d91106225c6628a37137a21b206cc5f301b12a3606c8a8d0be6220a546c3a9112e33146a44a7981b229e42d7847108de21b4441889707520fb41f88cc509e2222a53cc8970dae1fac06c85f30b6e220c4c68a3787522a6c2a0888b198a21b236bc6d7075228dc41c82a701b20fb41f783c3063e17cc5228883112e062465387148daf08a40468a8d15361b5c16a892305ae07d453c46d787522a3454d888b01b2225c2ed86d7100d2a3606c88970be6220c54687cd075228dc41c82a70bb608a41f683ef110e145c2af8abb100e0cb4606888b1a4e14d443683fb0b2a1b7c60b893910fe34765c080469577023404582d505ae00bc0fd81bd06820bb2546cd3505a912ae38384aa94f3089468f4a378bea0362261c0d305a5036606c8839146e201c44b832d0752179415384c311062e1443f8c9f1a45130e06c8abb0116020c53c81af08c6130a51bcabb01b2022c04183eb07de23f40d78a37110629f426085c7151928de06c883907862aec5228a370fd60ea415388fd0ed606042da843b0b6613f42f78b85151a0be41a9868d0c7a2a9c6a58b7e951b036441c83c31576291451b87eb075223f43b581810b6a10ec2d98229011a022c16a82d7151a2dec43682f116df14d45b74abb957616d264fcab512192aee51b87eb144e119c55d888301b220e43b5818f146e1fac2d984fd08760ea42f782a710da014454680dd05f20b640e188ea9577036441c8a370fd629f443f8c9f03421dac68e8abb10d934760bc83a9088a0c7c546c2d505ae070c0598a8c993f0fac1f78d1c81b3185c47e876b01b2201c1d48883112e178c5c288e510fd2e161f683ef182d262e2f188e597ea011a06ccd23146e1fac2da85b304520f0c08488e5110603645228467030628dc3f585b30b6a225c1d488e51106178c21d84fd07da0fbc4368051182e21fc4c5849b0f9a30ec14e8b850d8d03661d4858b07da0fc41888a17193e0b5406c838d037a248c1c884fb08ba153a4c5c30f131634d616b80cb1a69352e0288d4988ce21b26a3c3ed07de1c524dec3b1137a0dec02f4d41866e011a51bc3ed07de305c51b4d2391fa1daa48fca53123e28fa51bcd23110621fc44b83a91a6e21b46628a369a6f119c2da4d239a46239441c4d23912e28dc67083a918330a9c5ae804697df0c1c2c64aa39832164a54dc5291a4d28de4458d270a5226362d48886911f179436bcbef008d16663498c9687530ea436b88390b3223944414715982e21fa2ccc715111e0ea41f883eb0b321b5c41c85ff0b36151c2a487af10da1dac2da80510896167c15d87cd146e221c1e18821131a1734248840f148a25540c183050fd602ec56f498d8626348a38ac3a9111e1b5c41c85ff11f91b5e1d48599111e0fac1f886d70a92263236bc345146e221c1d48599111e0fac1f885f10b3614bc36b88070e2a348a36bc88f07520fc41f585990be2166c297888b0a8e21b43d786d7110629f443f842b14f21daa36bc7af0752223c1f883eb0b3217c42cd852f1116082c69b854710da167c14784fd112e28dc44385e70dae21fc2da845f15361daa36bc3870dad1c561d48599111e023404183eb07e217c42cf82c3063a1c5251bc88f07520fc41f585990a7626362f8859a8b3b035c51443a99a8e224c2d387eb0b4a221c2cc888f011a020c1f583f10b3a0c741d4859b0b3e14fc16143a98b32224c2d28887111e16741d48aa311160f0c2d387eb063e29144108d471072176c2fb889711060cac4a8868d126e263429f84db06ee1cdc436850d0b5926362cc88930b4a221c447859d07522a8c44585a70fd60c743e683c3063e291417c8d471072023404187af05860a64287898d146d0ea644985a70fd60c746a385a5110e1664447808d01060fac1e183f105a207b41618a370b3e172c1d4498d8a7a30ac436459d9126169c3f585a5110e223c6338d471126169c3f585a5110e1664447808d01060fac1f887af1a8216744c682c29a83224c2d288870c3e351c41c8821065617842d387eb111e13f429e852710da222c6a485f71106296c37786f911ea24e44738a53176e201c6a087cc9a93224c2d28887111e14f443684fd1a8e20e42cc83eb07860fc42cf85cd051e12142488883148a0bfc6154d479126169c3f585a5110e0c4c30a892305aa07d41c6473787da0fbc21d84310e6d35160e582ce9a870c9c4a84d41912e220c1f683ef10422e0443f8cbd1a6a26225e7c897065630a23d4cbcf0f510ea620e8419099e00cc1d483829a7f082c1744d3d8406082c4458d3b87da0fc427d4d2187da0fbc69082e49a73037464f4d3583c207c41c64d2b87da0fbc21d84471a652f3e1f683ef08762f3a690c0e3087130e624283eb07de12ec260845108ca10ec0bc887f18721daa2ccc5991a5531de24284ba979f2c4439b41ab8356130a2d0c02f071916665a38d21111e2f3c2f885a10b3231dc69185c50b6a) (q (ReplayFast.packedGroup 6 0x1bf268fc2d903d62c3a3d4c0ff0f5202c2685c21d03ba2f1a638c9b905ae31c416a4d03937a2f2248bc00f122d100607e8457028210041b34cf5891a2c8a66cc56b002531de07e8bfc94b7149452d4c73843a0baa638c02f0df9069e68a86fc832f069c0cb808e98cb115c5014c158012004400986c48c930a9c2918ab90c4a08c43248c1491b70ac446d4c5589223152631c21f09ed27fe10a89fe836702040d94c398de20d4a60ac2a71249008e0298023024a0a040178242981b14dc2a68392979f12145c2c9bd08292cbe1908047176e1f6258ec5fd10992c46670883a8c8f191c37e46a589f61a942794a0d819233620adc15b06122832584c84705f620ba0adc81706061e12099c15b02652aee2498a3c9547123451b4a9b8a2622c428c88768a27147c2898872952b25f4546c56b14f129f62298d0294f3002400880130dcd28de008800900261c0a50ec5250a3621ca4e2c00903ed26f61c0837d135b0f1c4c6c01100260d92496c01100260024372445988b2121446542138ca6084a48bc21f0721240e1538902920f0de420b49038a42278a462c52b173625f244bc03f00820baa15cc2b9067d224e2f78a9482bf057c088488b8b5e196a443c48d1679220e0c78c150699040e08184368cb7196c2df84188107020c67a487f8106342a436c08318e50ae604182b89073020c632433f81060cfa410c083122d03ae04180ea8563020c158400981060022008c0830021201e0418b2e8027020c009433d81060cf2140c08305011fae04189c48583020c16047cd8106241a3d7c0831205023e041808e871b0e341b147a9946a10d23c3c5f501591dae18180468063105401884188e6f123451e46d78bea2102322c09b0142092225ec5370a6a1eaa257c48507e30ecc20a43ef8a6a27621f6c45311950fae19a83cb891228f2099c0a70266191407a43b386e628f21d4cc61113908ee248879a81b312bc1e584b2811b12442468a4481170cac17d834c8107020c449823b011621b423083b31a5d022e11d84850106224c1d483eb07de147c045843b089e110c25e876b10fe036408a8c8e811708ec04685db0106224c04585ac847708ec1f683ef1a6608ec04188930752220c2f4808b087e169444383b307e108ee04188930752220c2f4808b087608ec3b5846907e321b428f85ac8477020c44983a9110617a4045823b10fe114c436851f14ad08ee084843b0106224c1d488830bd2022c2108473047616b2046c08311260ea41f583ef090a12ec23284610ed621b404685dd112d023604188930752147c0458a5681070fac1f78083110617cc2318c768107020c1f683f10dae023238ac5370d651b5e6a3889701060ea46628c4d10d91a762f98a7c8c232a8c1a8408b811620820a4c5f30b69022e0458893112e1bbc47d808307520fb41f78149107217d44f4888b189e16cc443854d188621b41c387148293022c44988970dde24e404183a907da0fc45d0808d911614dc278408b8b4e1fac1d486f911ce052441c808b100e20841e1808d0f990f0e2f588c4811b2784041408b8dde24e444b882110720ea4046808b17420d041e1888a8b430c9c1a5423b8752141c289888b0476221a1a1c3071185052644b8149064a1bbc49c80830752023404585dd06862d4c445821d1a75139e019838282930524410438d8c221a720a4c4e7100e1bbc47a83ed07de1b5c0a4876b12822c7417241498292020c18989b913360e34261c1eb0985139e37788fb0752225c1e1888b0af20bb410184e7110e020c2d3897b0fd50f0e55880828767020c1f683eb0a8a349211dc0830a5a2c241f683eb06ee08ec527408381061eba08ec387084d020e1e18083185103661f683ef0871020e0418893023a20e41d980d9100e0ea429085a1110617a42d686ef127223d436b8d2110fe288444b46d7866e225a2d0c11d107217ec04188930766036440383a90a420fac1f784850976318c23085ad10da1be430c8c3887670fac1f7843b0766220c2fd8c768767129c39b41ab84162c7a06cc11d1072020c44980d90626052206cc0831126225c06c83b310fe06ac44186d7064a0bbc17680f702920b5416b81bd0b4106ae0d580d88daf020c44983a90bba148421f8a21095324b438343b387da0fbc69641498b4e1faa06cc149111634ec10f80d90fd60b5416b802f0c2a0e320a4c08311260ea444b85dd0ed6148469585ad0dde24e447d857916a60c943c340218292008403141ab823a20e42fd8465035504761e18bcf0952201c0418893075217ac15385210f520be41a5868d126e16b4695876b0dae020c449822907da0fac1f7843b131a21fc221886d090a12f42d2888706ee105c08e83b28f5312a440386d70106224c1d482a707da0fac1f783c310421ea421d8d2b0ed6263443f844310da121425e81a10b4a291444b888705fe2d741bb888b0a560ec24c6c3ed07de2c423d4c8210952201c36b808311260ea42f582a70a420fac1f783c30b5a26b437c817911ce197c1a58a6905f60bfc3e687eb148a122c25e846110da28743b58c33038631c236bc08311260ea42f582a70a420f0c44187a90b5a1be4473898d0dae0d441a5818905f2291441082fb143a1faa4c6c08311260ea42f582a70f521484441876b0b5a1be4473890d0daf0f0c5e744a98106224c1d485eb054e) (ReplayFast.packedGroup 6 0x21e421d86a4865f126c197481b8042244c07e84690876206c24d85869037169c40d87f2922711a4489849b092a00841c984390b0d244e010843b0b4e1fcc22b881b8fce1f7c3f6832f870e244c5c0406388d6008419788bb0f7a211c45680631182143c23480d705ae21ec17c8a27063a1e7469987da865f0cbc48a881a94cf327451c491580420cbc420883d0f4e018c21d845708d2035c41d883505b21abe28785df09360e1c4898a21064a169441f81f503ca109c37986b501ee188453382ea865f11ac19787b30042229c031843b1156178428785ad0df2239c5a180c301a61c0c4fa8914865f008419787b70876115c23486ae865f11ac0318021144e0cbc2108ac70756035c0c4893b05ad2b1e47685e70876244406b82d7063a11a458185ad155e1bbc14c89391a392446513819d833a1342476c2f915ad0cbe197845711410cbe51385e70876115c44e87911046143c476406380c60cbc40dc46b10890cbe031832f08d622aa3c1c8a91a222d722b4c3210be215a42e68493146d117e51c88a8865f018c197846b0fed0fd61fa84ac865f018c197846b11810cbe031802108760cbc3dd87b708be11c4357c7b10f561a9624d8613870e2442197c5e700c60cbc1d581890d4a117c309806c8d4b06242f384571142184e0238b81085b1a4c04543ab88d61e6a197c5e700c6338422b806d008e0cac5c0870d11ce1a1404582f702f204ac235813704762cbc068814c80db11ac450406387fa2e1c56389f70bda018c07e80e3004210ec2d387f30fda143c24d85ad0dde0804216838708d21f9a031cb87158e018c22b85ed004210ec2348b030b5a1bbc37b82010d86161c24d806d00d60cc419785a70fc61fa43f987e70efe1c9c1c38187031215fc57c861301b21aba0cec6ef12721e0a036c037007610b2035c6ef1272325a031c4570bda008421d8469160616b403189f70df2239c37789390755018e24880d108d20c84035819d02a601b4031811e875717b41d58d1c8b0f169c3f643ab976e0eaa1d7c5630a7a13521d5c5a70fbd0e9e0c48951069a046e0ad87de81830c1c14c834a804332cc010821d05e20bb465c80fd0236236c5ca86a480ab0a3435240218042030440d85a5107e015407b811705b207940fa86f280ab0bc41778c8d04420d0464182ef02d20bc41108c8d05ae0b6463b811f063a0e9c1d78055075607ec5e4858709e1320e06180d30de5206e060843b103622b43d985e1190616b4292846910e1320e06088ad0bc200846418d2b8df2239c5a14b8f83e21c0a5a1c2d7063a24565a187d090372e3c01080c1087617b448a87bd103616b4292846910f5206e37c88e70f3a06242f6881b022e0b5c17c831d1a921f6a40dc2ef191a0c9440d49158182115c5c780211a7a10ec69580e3022e0b646a387b10f4a126c48a8b809a8f17b421d84d10b5a146c023832b12a2351c34481e51272325c44d4d2b8bda0bc41778c8d04420c946a387b10f4a2e0438688e708d234aa6a3c5ed087613442d681890a4a206c3448939192e11a44374d3d8182115c5c780210df2239c37789390bda351c08b82d705f20c7468e8783031234f46a4c29906a5351e37c88e70dde24e42f682ef191a0c943c18189103534f63d88b810f49206e40d8b6b069934ae17783250682206c63bcd2b05b1206e06180d30da6254440d4b8f944e00825a1cbb71049008606083fd018200845c3411982720bda010c0c1004204643fc8c770fda17b410e843b0fbe0cac5c78b429a77091c66a89c8950324e410e8a8114410086060802107fb169c3f04187830e0ff2010c0c100422e1e2d387ee8c1b0a945c3417d82fa0614306402188d200821c5c3e5071534d649c8c97109d008601080c10bda10ec2d387f90f421f9c3ef877f0a4a23b619585ad11da25423c1c79117021e0a699c29918550a4e3068b8705260d42010c0c10bda10ec01083210b4e1fe43d087e70fbe1efc2928bb71a5f23b42d64d1d8f9e2e043e14c1f92722e0208cc5a701810086068849102320084057814c95bb169c3764a0f941e1f7c17e87be9437286c3d0416f979a2e0c5ec8c1e8043046417882ef023e08841a0807f02de0082060c0c11a3a087456e82f101ee045c696cd2105b13476060846b1156211468e879b031223043dd845701ae0b5c450893b85f2179c416831d0fb2011c14c893b170134ae03f8169023e00940314d278186034c37e4d1d944e0302641c0c301a6045c64687029687126c48a8a20818310ec060821d15ba22ac42288c10bce115c23488a1048e21e424d8cd5190622f45a1879b031230ec35e89391a392d0e0688b429907087429984f6968722cc45588c1108a22f430183fb0a2a22f445985e719060c843ec80470542157c5a18b80990704dc11d83350b9a1cc42b94911884e24443838d1c95bb087456e8c82818311ac0604c6d8bc631b2692c52916c9046608c819c8183115c455884511821eec45085e70182349445085e7008e2e0438688e7165d030645588c108ae228442285e7018234963cd804706562fae4a880cd8d262e02060c0cd022e0302066c7f7108a230445585e708ae2284248804705f60cac5c0870d11ce1a1404582f702f22faa060c0c1019a323437e4cbd8d1225420cec19d0fd528d607f80b1146a32f2691c1e103e21aea690c1dd03d6))) (q (q (ReplayFast.packedGroup 6 0x8e40d84770042009c09386230046015c3fb88a10f36056c0c48055087a21e446289c680ab228424d821d0bce2a0434486bd05da087417880fb064a0d3c1478055043a236c12488bd0a7230ec43c40578042009c31180230b4e087465c82ed02da015602b8055011d05b610e82f101ee34ec29c89eb0af62722011c21d01fa05b45498c731382008c1b3432f807a04920d9c0d50df9049e09385a91341049e0138623004211dc19781b3072a12f402e854513fe0ee41db837b139603dc093809f0fd506ce010805d01fa049c0d98a74865f00841c9816d0b0e0cbc24d85e70fee1c743f187e90fe61f9c3bf88cf0a1a0e1c58d81890e4e33042bf85810d7a175c0c3833101b10cbe1c985a7117221e40238cdd065d161e2c388a08c4702140438341112d12f645984818b4e1fc223bc021140505fe64187f282432a543ea40278242008404a8027107a1fbc090802102fe31440c8c5a9114905fe3d985b51942229c6808b0b104901ce17782ed01c6080c039402782420084013809581ae247420c4027804e1f840908021012a31440a64095804e008409085b70b6a17c43f080950a8205362d4883e812b0e4c686816d107501ce497843d070e308a013c1210d6613f447e85e7004217c4615893f0f5a1c5c3d887b9093626cc25e843d07f62fec0238a1b06562884386870b0d0a1b0c17b8c3b18da04ac23b817902fe06440c4847b0c461dec34a80d118aa0534240812902960c841e48027012a01ca4d9c12111fa17c449f802118561e8435989b319f924fe0108121185623f42f886b30bce24fc26e8a6b0fda2fc43fa849b087a1e0c38586c318760624501877e94d700840908c2b127e314447e85f10bce011c1958be90b52226a49fc8fd0be2179c5888a6b008e1e0c195870d11ce280c3bf8c77127d2fa6510870d11ce2f645b5c5a911612c4647e85f10bce2c44023832b14421c344738bd912a2280c3cc4b438f2e1e64662878a962323f42f8889d113e2c4460c4b0b854e2d7254ac7cf0f9233143eb4121824220f44558a9501ae0b5c17c82d90bc21ecc5a18689104a19fc19585a505ee229409581e503ea1c0c07b80b0952b0484352416f8b4e22aa090c021024205bc4f1c0d71277221c20c416f90360486090802102de22e43dd89e3152a228406b893a952b03f404b8c8d1a4d278e0b785e700421fdc4f1879b0312011c195808b0d1224e45c085d71142125458549e3804204dc0688d3c859b0c1c0e58993018105be0b780d702de179c16680d10b4e011c0ce87830656278a488c5750bb10b360b785e70242008407e80d101aa031421b8367086a12544888a1f09a20b341d34a1f8bce1be450f8a4191ce0e9a488c32506563454414416f804205bc48880970f6210fc04b87b10936179c51387a50ef60cac0c4899f933e315a4f1c69312a124464fb816f824200844f1816f012e179c52d89110b4a011c19589510d1224e45c0889d10de226c512c52b152905be4f18121144a179c52d85a70b4a1fcc3c187e70fe21c341bb852b11ce05bc2694a2593c6048401086af01fa179c52d8a011482134421a881d0312046c24a832b059a0d324f1c0210dde1be449c88e713c6025c2f38a2705ae067417c831d0312352468e49e38df2239c2f389e3026e32941d349e3943e008450047838fbe2e043f646af8b4e1fca090c021024220f445586af0b4e035c3f746af8bc21ecc2878097104a169c3f78b6b0f061abc2d685a5119e353445246af8bc234aa306cbe902fa0d3430683528243048442286af01ae0ff2357c121108a1e9c0108097107610fc1fe82d90d5e20d467488d18b4a20fa091c843107e289469640d981b2234449441218042179c09187bb008e0cac09080d10f3630ac5f588a08243137401081211142278c49dc2d7144e24ec0c4879a93c7008426e8d46824700844f180d71856048a08dc2ff023530ae07e8c4505dd27f65db87ce93c7179c26e80210242048c51382d711da0c744f187a50f621dec1958b81093610fc0c48c57163611ec4fe87aa93c7179c287819d031230ac21f83a513c60a643e14c2b8a1e208c3e7829918562d74437889f0b4a226c6a6c5631a59048e2d387ed0fbe1e8428783a4812f03f40928123012e1faa6a5c5a71089351e023832b0bce34f409b83a70d1224e45c08121114134f611d84189a5b14f44be412181fa04821d2c5e7087e12a45c04121886e0e4c21a841b074a128c0b5812080c70c2c6a4402188d600840318d2d0ff22304699c0d705b207b45664d2d959600862358020988314246204c8399ce1fd20d9c16903660d0263bc2ff05f61dfa5c3ccc500292b1e67288b0804300840318b87158d2e560ee81eb0e052e1e45580d705b207b4597c5a511492b1e01086a5970e22aa010c0630d4a0084563884495f307740f586f2958f16942ce883e80431a94031802101ee045c69685a505b207740f581ed0d89184e0ee81eb0dcd008635280630042184c23485e707262b1c45080d705ae0b640f38d210fb202c40958a27075620b40238a210e1a1a1463a4ac79382349c51a8d2c8c2711a4352845700c6008406b82d903da2454309849b0b4a226a48ac5a5115d184e03186a50592115c06b82d903da10ec2d289850c26226a489c39308711a96352881b87fa2112352c81b08ae01b401088b908d2) (ReplayFast.packedGroup 6 0x84035822d074e1f8450187fd093e02cc0ad838b0cd216a4167883f0386072c3e2856d0525127e078822d110e3182149cb6d09aa210429d8bed108508b6078806b045a278c3f0422d9a9603c601082930f460cb4078806b093e08b23d2ca8f12a5127e19685e714060e9c3bd8a750f410a4e14980f100d6008424f804719761e945018821129206143bf80d7063a27ec169861503e21b4a4a4c7ed01ae0c744fd82d30c2a07c437348218bce20844a48b81030a1c343be88e7176d25263e78791113a1acc14c899110a2314427e85350d1e227c44d886f0c4a157c57f48218bce082c52986d111ea126c34489fc8f4b20243ee8185144e1e0224fc29301e2179c035849f065a011c50187a50d12254c5ec87910f32126c42886d104161e5a3d2c5a9065a179c47a893917ce294c51085d504062274520889a8cf3293c1238d24893f0a4c03580211976127a255c3d70ae5127e24f85e7092e254a24fca030f01125e344893916cd0a4e078806b05260e9e06b83898b6a2524630429380d6280c2f3802105261f741968389074b1a241c5c8f5127216640234389874e1dfa149c06b140603c42f3802105260cb42d4838907161a244a9879710a2011c5ec879887170cb46894389865a179c26e820b0956294c33c88f50cee188434487070182175c5d68495182e0e141c984e909fa2cdc2f8897d11610a4e50185e70f0216a44068cbb10421a2449c85d7092a305c1498c51101d0a4e26e8b5307262f34111c54112f903c6111806b05260cb4078822d8f62280c3bd81850f4903c6149832d044601ac07888a114061e6c103c047030b179c5f540f185260cb41118a950bce16940c2889b0e82126c21f8a210e1a1c2c38388e70cfa18b449b82e314a603c42138a5b0b5a081c1c5822d16e506162d2832d0bce0e2406b8aa5074a061402389510d121a3449c8937192e296c44e8a2510dd061619685e714a630840c243a589a233dc3c84389865a179c3f6843f14421c1c49b8a5b0b5a1f9c27e852106ee2f2c26942938446008440987a3101223242d283a5101a204c2f3870d0e0e239c49b8a5b0b5a1fec40184fd0a422edc5d6897c84472a5403582230f42035c6688418844701ac5018421152a008450f85a5158e0cb40c282230fe2035c20c848d1829088e2f38222830b0cb42f3820b0a1e125c5298a5b09a219e447a867703121884344870709d206145d585d700760e2424f869b05252b1e3ee80d716ee106250fc7f701ae1cdc20c4223943e296c56387f304461f9a50fca03143e2b1e06b89bd083520862f38cbb10412a5654a806b0bce0084535832d140b169c67088a114421c34473834d03122812552c49111892a56010806b140629ac19685e71503169c3cd8a7599c206241a68d130d1129ae2d3881294ab32742da4a418aea28524f5cc4b0ba9161e4fa85871311272e153857917160d424d9c5f112b91b463688cfa9037250c3fa85f110362d02255c2a7065a179c52985790a1619dc25549a18fe621443fa4943863e0c843df43f98aba0fe2152c5f1054924761058cfa904325443fd46d18cee1c1c2eb459995f628ba2c3c1f10dc910360f281f50dc90e965c087fa84470e3c2958a5504460eba035c021123a11ac234806b10161ecc3c988ab10e214942d387ef01ae20f445585e1087616b437c88e70b4e1fbc19689910fa22cbc462856d03e6103426c406b88ae11a4235843b0042225c03587fd0f4e211441d86d1106901ae235889708d2115c48e843b004201ac0c483a50f461eec3d8832d0936169c3d080d70b4a315c41087b4874b008421d846b08ae11a448e889700d60e9419681890b0e035c2cc887910de126c2d28c5710e6208623d88c48b33208444b832d0b31208e15389431875208619688971142296c37c88e712a2208a2c3c32d112e161c64b8a410e1901ae3c083ab0ef61e443c5832d00d6296a152c53b10410616152818506a1264614c830b069516662cc8951008d1b4629285ad0dde24e4368491d95a611ac0688491118a247449fc9a10fe124762d389c6918b26f420e402d805a0e0a1d2c8131012200c29283a50ff5225e2f385df1089206e2498b3e8fd72c0c45c851110f11cee2b487d08e3b004400486a68e2f2d4c44f46d194421a9619b88168d2b15d432dc20309e9188e17e8046892f0cb424b457b83ea079435c4557863a2a9224bcb270ddd10062d2880c804300840118497080114e658780330835100601180210802030c564405581fa050404b89c100a91006011884700421ef42008539012a230229cc0d705ae025c456873b144e1e7457085250a3621ec67488b48803008c01087f90802125e32d88fc852b0e1c21e8189054e0fec1a9868d0d1e1a4435186250d86013c4928595052a30ec4698557092d11de32d80ac8803008c565402783c62f02011c021004e008c061c05301860cc2029c05d00a6035c16c81ed161d0dee30d86f48663035c09282d919da00fc0ee8365083509262d288b881ef08545e340c3818603dc0924057922a22e2011c021004e008c640805704921fba093c6d10e0e049a124cc530321015e0118027004209243598c4d00ae15240bf4249804e008c0108c530d66313402b85490b522b1a0b6cc0d0b6d008e01186a4824f2e84412405781fa025c4e080c5080101564c880d506cd)) (q (ReplayFast.packedGroup 6 0xdc31a40ff81fe10d21d5c5330b110a1e13883dd07a20a1c0df43a7937232ac599438b94ba0d421b6c1eb03ba005219ac2d903d60774690864701fe2a4c0588289197d0cc6103801285cf0a4c5ed42958c7a337a131cabb0669098618f82238be22c8c24982078ace17320cec2990eb105b618f82d7063e26e45de41398aee1ab2093c6210c7d049639d879281f3124c59140c182262c841a840a18932175a010c31b0042266c6914021819e326200fc01f01421fe4010809588d60252010c01f01421fe44608d33003e211c45688c101421fe401088150f7a0304569879d031217b407c86f911ce2b6a07cc0d70bda296c43d846919d22b32060c84715a62bac3ce40a18042007c45680a108d603046298ad4818311ac06088bf0be2257456a40c18f7a11ac5848815108e03e43ed8a030f3a16a445a856d0182088c43d40c1854e17bc0c483530d1a2a9c34488f50d1e219c3a883970a4603040e18b6d11760e4c105829505ce1aac45140c18bde030445d85290c9103e63de82a70bde11ac40a81cb0b5222d407c879d031228c41a980b30d1a1a3c55380c1117614a43248ce910f503e623589bd18a903061058cf28143007c56540538e0a0bd200fc0f900d6008409387ef003e22ac235871515e205b40508206803f008407c880b00d6049c3f788d7107a035c0608859065a178400f805302520674092411f81c6258200fc5e111ae035c06088590fa21e4c412843b08ae11a444c8871003e229c08f88a90786147c697411f87722cba00fc5e1065a1cf442988810a1a16b437786f911ea19fc49c88e719f628bc17a8c7502ae32c42ea834b069a083407180ef0ab2098c130813102720a7c0bc811f0f8e24a4022836d003d049e07c883d004201ac198846b0e2a2bc40b6840b114e22a4050889910e2314c452812715b10cc607c816e830f26e4261817f93361c0a09dc2a116b903e6035817f01f2127c17c80d700421ff45da831d102e1f1419b893b0e5220c441b843b08d6115c2348897107620d424d8a210e1a1c2c34286c318ea0bd40c3812d0262093c12980d9125204ec1fa417f81f21f8407c806b00420cc441d817f08d61c54578816d01423432198c06b08ae102c0bfcd4b01f301ac010838b01f211ac38a8af102da102c050817f040f035c200415b8bce25440c28689113a2e2444f411b96861e4207cc3ab01ae01ac1d380210716046c07c832d0bce056c02e896f02520676071817912c1056e1d5806b074e056c010838b023603e41968a27033a0cc410388a08663179c1968189069a1a3449b8689127223d412388cf0b5a184c27e886f0baa0b8c2868575040613d444e419d833a1e6a0adc15b0b762c3402983308b7705ac251440185b207b468f415b81ae014c09440f981ae179c4098bf91976062407c88091192126c4cf40f982b601744b780f90661056e06b841908f62fe40c48cbb0bce200c2248c57092a2c340ad8d3087570084035838b074e046c2f387dd0fee0cb42ec877f03120d34346893707561f9c2d287f106ee2e0c4bb43ab8bce11242d685190a3e14343f887f50fe62f241be8b3e82370be456b8a0302361dfa1d3c38b0bce01ac010843b08ae11a4200832d074e0eac0c4860d0b75184e0c485ba8c1b0eac476813702350eae22b85d9033a0eaa2ecca2701a20e2c24888c5127d16ee19685e7151e0d321d3c43b00da1fb443783a70f220624476834d0d1a24dc2d684fd0a32147c44d89dd113d10062f388130fba2024401849b17f21fec0c48b810e162c6c361880f1876204420083b98a6627721c5c5e700d600841c5846b0e2a2bc40b6840b01420ee419685d90b76254c3448939192e179c19689530d1224e45788717113916ee2358af10e2a2d0c2dd45d988d6280a2ddc46b14061e421dcc80f102220246628802814311ac02e854d15860ee41b980a0881705b4612438b88160e2c19685e7140a0cb42f38a031501102e1c584570b4e01b420583ab047603442d48569918a22ca205c5e7065a1e921c5c02114d5089e23d838a8143102c04080a1044e191229cc55f1731133e28a855f07f6217224fc9b91336130c37943a7863e033c50b83a58c260b4a149c3e907ce1762116cc0d086d056e0ee81eb0df503c60c4830b0699030618e89fb05a618545c7406b81e203043f780d700d62a8c20c40c181e220f4035822d018217942d4815b1149030611680f1107a1ecc010880b065a01ac06088a710a2344414987d10b5222942b685291a4a280c4be8793048e0c241d2834a85270cb447c8bef0b52080c2ba8a1511490306196873d10a622041058bed14a622a433a88f511be1a0434480c10fa215a43c98309104a2ba430682f7025e04e40e882ce845b03c40b7415b915232844ae41238c5a0e9a078c22d01e21e9c03582931076048c3f080d70832056c62885b50d66172c29a81ab8a720b4a0adc0210ffa205c19b80d7083621040ad883f14aa28fc49e81aa82b70b641bb84cf0b763432091c293045a03c401087fd00d61a94501883b0f4e1ff409188511086178c49d80b302b62884386866b0b520b3c41f81c30cf1048e41d849b1082247c529867b0c5a0e9c41a85a902450e9e21e811c8717126c21e8c6c852708b407880210ffa01ac1d387e107161a94149438b8bb6178c2d888430a760532149c0f10f4e) (ReplayFast.packedGroup 6 0x127424280fb036a33842f280530e9a218c0e58a03008e1e6c1958bd90d1219fc49c82f505ee2e8c2ea855904aa04bc0e8866281ef014c0e1834501ed03ee11189090df903be10880ef0c0d014e01181490fee271c07d802302921fdc0298813065a1ddc1a2801f090a11944848ce104461bf40ef8c1d117a17940d387d9119e22e4501804717421e6c38688e70cd61a141a68119059d069e0a480fb00461fdc1a28777003e1214232890904461bf40ef8c1d117a3384029881305421fec2bc88b91736291a07dc149068a1ddc00f848508ca069c07d88cb1165069e02983450292008c3dd88130fee1ddc00f846510f2127467081a7070222f20d3c32d0bca0a9c2918c7f0d121a2c34688f511be2a9c60982cf19de08da029c1490eee0d1400f848508ca24242b780530af6017437e80fb116615144ff40fb8292008c50340538ade05243bb80230fee0d1400f848508ca24241c4824701f633841118cdb0dfa22e410a81df183a070445e824d194a011c0298ba081f715bc0a4877700460d140d388bd0bca03ea0d3c01f090a1194484892b0796034406a86fd064608540ed8bc681f715bc652814911661ddc1a2801f08ca0e2412388a110f2121448486fb1172087417880fb0062069c1a0828d09f515be0a48777068a007c24284650ade232c24e457b81aa241a2b7c02302920d143bb801f093a0e0445e85e50add0e0624284651212088c1c086fc8adf1274652804702921ddc01187f7068a007c24284651212088c37e8ce10f760a9c5858bd90b1a22e43458575043e237c27d82cf048e02cc647438192560f2c06883230ade28f2111c381044512760a4802314110e260a080fd17fa0e4a111c0d5082d00ce0198364829700b40a5419d85f21aca0a4c19d0046088c3ab838902910e662f286fa829318dc2db8c8102921d9c2a487730ede102c29c87748713088c3ab875b08c61154233876f048e179c1c4875d065a16a43b8854307321dd42f88b23167215921ccc3890eba118c3b785e708ce115412385fd0ee6233c66a8c270eb10e262338455048e118c3b78aa10eea17f43b982dd843a15ea111c75b044633d44d58a1113661dd4153849d0ede179c1cc877312ca160416e8523071116065ec875e85bb1a3c312868d154e16042ba85bd05b916064928388893b33842f985b11356127429487750ee60e66585875e871333e43b342238eb6118c22a876f0eda179c3af818517021d5438688e717b22edc3ba87590642088a0d5c517039e157c4c888ff099505b62b38b2282b715d41018b4c80470d1401180d70711013e2af81cf0d161a3434786cb154e1894265823707321652011c0230eee1d74196804f0eae06ac640877315e205b43ba87550ebe17942c0876f0816056a2c0c5f30e0a260c49387710ece1bec3b641ab809e1d5c23184550ede1db40b68755030a1d7a027c75d065a013c3b98b2d0eea1794153858118a216dc0a4877109fa14d43b7876707f628ac3aa818906a21a3c31285950abe1d6418e89f501b206aa2c0c04f0ee62cb43ba85e50eba0cb421d846308aa119c3b7876d0ece126c411818915a61d52027c75d09ba19142f885b5065a1154233876d18121d9a011c345009e160432a87bb018611940114655812a160602787770eae31343b38aa10b1e1dd4645876f08161dcc29cccc50ed9013e02780d7068a0e26490801e84c3179429c419d868a05561fa801e809f1ddc652858f0ede179c0278773165a1dd4153815508aa28ac2148b5518a21d5427e87670ee206241fd819d01b20e220cec9f50eb221642af8c1a82ab163c3b7876d122e036416b831f195e329a06cc0df01961bfa027c58f0ede179c3b1870f068a19543ba8a8b0be2277c1308767147216d449384fd0eaa1dc421d876d0312126c1c3872700e633042bf85810d3e1af402780d902aa1b7416b831d033a329a36ecc3f16f919562c7876f054e17f45158755031209143af45fd88aa119c3b68cc50ecd13a62fe8616807714342808872807300ec01c84e88b9f13942e784268b0723d433f893919f60bd42ea82790ab208442c186550db9194e17c88c3175d183e5a988b882c328bc5d1821102c2194c30782f7014e03ca108c21119f5233e29689a690bb179c42e4219847a0862464c1df01ed225e2218b1a810717e404140d98c9e036242ec44118b1086610e821890433294456415b8656056a3fdc5e519fd1b4619b86d08817115420547eb8bd6240a3e3c29917dd0f2e2fb83ca84c70c841314185865606123d2c50511b11cee2f68a5a8e3b08a43f54717890a2a8a38ac31313710f661cb8d0e805b0f6401643438bca0d0a382c5f3189d1bee5a9893d15b11ace2e68b3f0ae2283a355c46d02911a962f98a388cf31f2443f871c8c931224537464786421732322c7750eba223c3b9463587ca0fa41f38b608c271a3431e8aa716fd13ce5b68b5f09e5084617a81bb04210b762948bbf16d908e65d582dd1761086610c8239196d09162f2832b05fe2d6a02dc54b0562016c10c824480b7152c158805b011d0f2e1e58b4a87ef2e5c344868f0cfe24e43128c750bae1654098815d07fe0fdc625460d8a7e2e922ecc1f103c21bf22ddc50d0a221eea2bdcc8909f113d61c38c4089871dec0f586d2893f07b42bd43f588de05221e8c0e50c110f0e4998c3a806f))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc22a8a2b0f1621cc66689270b7e10540d9836913ea06ac3e440cd88aa28ac5bc84f500a20334454879908960bfc4a88c490d1a038c62d81d8819b115451580cd034e0e1461840cd854e01445bc8351153a070c452804f16d1022e5bc82a706a21a44361808b0896069c61d83850421022e3f787930612074a00ec69d00373294011808b008e006c3d8801d054a0be43528380803b006c0be87b90bca1ec43d584450f66063c08c401b848e006c0be80ef003a0a9417c8d03024a179c12e80cd0d12307c43741258be2159451b40cd854a0be4066834700a2158c29d81250d121a3449c86a3180617545c688a6824b2e445348124819b014442787390fda22640c7825d18921a24346867f127218f417b85d7174e32546488479014e02ec3048133040a2ba200ec0ef09ea088c00e87e710de21c40668bd884471fd444f88a905f60d1a00ec4f305f62f6400e8b0b0d121a343478939154e189464b8223114d05f62318bce80372a242c781c7003605f443741c7913e22a40c28ad30f31006e2c780ef0a46006a08cc7b10f66126c3d582470f7233f461d852909e21af449c8910803b0a9c2918051109e1ce444c818f07f6069c524818b153a184400e80b7038e15e41c6408b994a008c0238119011603ee4e687e681170464149808b0f62286c07d83818f660d1e62f8b8081f717c4231848507aa1942045c293023203ec04582018bce0672045c58b0116063c0cec1910fdd022e0ce808b0d1224e42d4889b170222920cec7ed0fde061420f82fd070103ee02882930be2162c08c819d08c612140e8844501f605e40c08347090613141f982010b52256c3ca80db07061052100c7f11342107c28e838719e220ca07dc46301f6074422280510be215ec2cc88af0a220e1c4ad80b3022618e410088fb0b9d166617d848500a230f456f457b890a2cfc1eac40507aa2b020cec051052617c42c5811908c612140e88445033a05e40c084bf092a175c38688e7176e107c2bd85a90fa62eb4323457b8b521e5220fc81b0efd067624285f1083e022c0ce834c8527046414980ef09ea0ffc2bd87b10f66286c2c0c3fb0936220a2bdc4f503a2014427982a717b21a243468939154e2e0457388a4852704641498409933a1ed2149c11900a2074422282930bca0ffa149c29307ff2dac3fa4293890a118c2f982a7081205e425f84950bae1c344738bd9033a0d2a0e8c89b0b521fb208cc11910de163c438818515a61e2a0bec5e5054e163c4388a2d170104662c780ef023217c40be87b10f66063c2f3849b1702315c386847b11ce27c43cf82fd069905f62f8805115a62de40be85e7114a1e4c17f856f0fa21c5c4f8417d80a203bc5bc81d1052605f417f8185189203b440542938be21e4417f858113e2123453c41d196f217c42d984fd0b320a640e887d10efa06143e741d18be216d418e89f1027f103c16b41198b1e03bc27a81190f621ee43d9849b1702063c1e141198b1e03bc682801b95a6006a049c0dd1431006e02884f516f217f454e835103a21a243468691127218f455386c30526044c5ff8235003604642bd8b6710d203b41ff809311321e4409f84b48bfb0a9c688889f030a1e622ccc61306a1160644d856f0f9d15ee3dc889f10221e64028844501da06045798a2e883f1214231868d0c7a30f40894409890a118c2f983510d121a3449c863d0bae044c24a80b3097e12ec20f83cf013e10222b7c299157a20ca2a5c0bb0c7513d62f385e5115113ce3f687ef0936063c411449d8fda33243f7439d8cd60b3a1c4cc51072630c2090c1210fa1074e1ec82a700a22de41a988eb0d1a074c397863d114a02ec64a43818f421fc428e805103690c6e228895e856f037c06586fc836f07140db822f09fa196c38e429781be0b6214ac61518e10a360bc81810f360c6c24380dd04de054a0dac1cf036909be016841c84b3150c2db81ed05b2104426b425581be032c38140ef81de21c4077844110dd088e153852900a2148c61982350386080c2794211892a305a0abc1570831076e0c080bb13260d320ecc44b00a218f43518c9512c60e720ebc93911ea16620e8c295022106d614c88ea836700c450541a7854e296454b890c82fb1e043c5879300a203520b0c4b30d820e7a0abc415006203241b2414981be032c00a4119909e1ffc06a885281f7118c58e40f788aa040a077c44b088a226206ac32d01da2172029c0ed11ea332c34a82e880470d1401181490fee1ddc00f805301de22f41c088b3146603540ec87bb080e1f642a589a881ab119449580f301aa17dc24281c30e9e1fdc4598a3303b21eec3ec8415147a0adc56080f704b21f3207bc02d07060f5c13740f3818a06ca077c053038605243bb80230fee0d1400f846501de1214484857b0dfa03dc3dd80f3138d03de3fb8a3303960ddc01387d881e715144c740ef8bca05243bb80230fee0d1400f846511221d3443c849d090a338407d81190f76011c07b832b102603bc46788b914062e845ae879b0e1a1c2414b88e70cfa1a14310834d02ae28bc17b817d025e18cc27a80f281df052401187f7093a338408c87bb0eee0d1400f8465090a03ec07b8813008e0cac0da85e50b16014c3a688630fb2231c0eb82a10d122d7447a867f127205845178ba301dd04660a4877700461fdc1a2801f08ca) (q (ReplayFast.packedGroup 6 0x422884850e9e06cc00e89f50fb1007600d8001003a0f2c45e845112be1e6c023832b0bca008c548887911661454150804f0241007600080bd003600742f288bd0bb6008c18f879b03020c743ec8047105a000443c8109068a22cc04587bb090a11446478c7d082a120c168840507ae2bd44f68081057e092c1d5859e81170144045401d8002007405ec48508a22e1200ec01b063e1e6c023882d00021d3c0118109068a22cc5488689127212142288c7d036610541e7836907ae007445e85f7090627b425d809d092a24442cf401d80360c7c3cd8047105a008c548868912720c743ec8001068a2d4c0d588b90f76342c0eb88128003006c43c889110c6008c450801d008e03ec3fb82fb129e22ac00083cb117a179405e81470fb212143cd856d07d628f44de8b8500de12dc1f04001803603ec3fb8047003a228443c889110c6008c00087d90ada0c843cd81470bca22f42428a3d137a101426c826d07c1051e05d818105f60cac22281db15221a24346867f127218f417a85d51922044c086827703720134073400181f6007400d834504be0c8c24580010bca22f42b18a3d080a04ce4de83e1028e1072000c01d0036000405e88bd137a183205ec001008e006c07d87f705f60cac00e82471142008c1a182a116ba1a2445c88e119b6204a000c047003603ec3fb82fb0656091c45088790e9a218c01187bb00a22edc14c81cb059a1f1c344868d016e02f42ba88f50cfe2a9c0db894105ea08dc1178001049e16ec10940fb808e007400d88a101f622ac0c281198f3608ec06e88c481f7007400d80fb090a04643ec856d03e60b6c26c812588222e1208cc01b01f60f2c45e85e5008e0cac43c802305fa0a841a5868d154e04643cd80dd052a1eec62382da8233006c07d83cb117a011c17e85e50232048614a87ba81f7011c195801d003621e401188a1088a0be418e831f0fb21e6c0c081210bca22f463387bb00a20a641a4868d0c7a03ea090c02300360c7c3cd818105f2011c195801d048e22841a68689127204643dd88e118ce204c45e8cdb0c1d0466023832b0036008c0c0834d0d1a18f400e88791142111402880fb822602cc24288c4814b0a84122401d803622cc503801d0036228405288ab052a0c7c02381850f3503be1968bf2814b007400d88790046228422288910e9a218c0848345008e0cac24280ef0bee0f2c4f882f9063e1f643cd818101f6204c0768ab712820a4414f86770cf61a0c32082f505ee04440868251025a029447440fb8bee12143a780fb05b210740f583830ace101410c82ed19720ac42e9834081f7037c06589b10df903be023801d003622f414a801b065621e445985150bca1d34431802305f20c7418f87d90f360a842af818107ee0d3a00ec01b1166281c011801b003a22ac08484731142011c0c2879b0476037420c40e98532073c54e401d803621e401187bb11661214023832b003a17dc1e58a0705f201444f8831f0fb21e6c0c0856e803b011c195801b116621e43dd851d0046014412388a1117a15542f282a7073216a445c87f7003a29a41a8828d0fb10076344868d12722a9c2ea86950469006e00d801d0d3a102a00ec01d0036329401180e901f6011c55080ef048e13d4111811905f6048409281330b02202c4a088f50cee1a24383834317421f445c988a682670bec44c88090272063c574820319a9048617d84f501de091c66d81390266251c09041399132227412e8693174104ce1a186890d2224e43618133031e126c51f8c3b10e904ce5c488a681f7006c38280e9803a006c1148ca50046163c023813301d208042c580ef024a04e417d80fb026e06440c7825d0d121a3447a867f127234d431e872105ee2d9c5d385d7192211e45748583145e08341e841398fda1fbc5fa87dc81d303bc11484f50446046417d80fb026e06440c7825d01d2125a099c247154213d4111811905f604cc12e868912722e845c085d5113a15d410e84f88267091c4388899114a1bec16e88a6823303bc3f387ef031e1e0c499849c81f703ec2f38899101604643c940fb826607440768bf301f61e4a099c7dd0b522032092c80310de2fcc438411981da03ea00ec01b0b1e102c00d825900362a8400e405396b20d841cd401d8b1e00740e38046803b006c2c784f5194a008c023801d10de21c45c0818f0e1a239c4f087c905fa0a841a7401d8b1e13d40778247024a046426e80530266061400e889a8267063c1148bf901d22fd417c8ad10f2100761fd818f030a0bfc548887d109e1ce440488830d121a4400e849912721b0c1b185d511a61a6c09c40538a6e226440580530d122a443c98653074d046627a8ce502320c740f389f50c2a0b4c06f86e70df61b92092c24713c2321408ccce50242145417e855f0542098465a88a681f7060405d8958803b14541fd844b15220bfc344868d110623d433f89390d46126467d8a2f05ea17541cd80e5037615dc1b0401b803a006c07d8455071103ee22a8bce803b0074204801d0046329400d869d0f66179c02380cd08aa28ac3bd82ff0f561ecc225818f0f720f641fd8a9111061a3434884950d461b0c2188893070a11ec62e839a803b006c00e80cd8be2249a045c2fd0add0076011801b194a007427a8047019a0ffc07d845501162804059818b0339033627a8d05019a) (ReplayFast.packedGroup 6 0x17342d78d4a836f01240dac14d0fc103562d487e08093221c40b802f05a2032c37981e503c206dc2c580d50bb6173405685730bc617741eb883d0092211206ac1c30166035c0da80dd0f0a00bc06586f303ca078416887c5036e1e9c5e2883f0abe1d8439488371062169442280d50ffa02a41798a3b106a0fbc42040a9860a195c32c88f5134a2d2413380a900d22f6a06ac1b50f4e00bc06586f303c20b440f281bd0f8a06dc5e2883f0abe145c06b87610b1e2df441e892708aa105406a8369106a01441fd844b16a106e622a8414836f20fc44381b7193a169442241b797a217320dac0cb15f103a614e80e88357121420a41a791f624e458f862916a5067600087d90bea1f120c5c46b189a2c3a0b6c03f065d057e1938a5282b7143c24f4159889a1dca0a3ca4f03ca07d41b3404d8e7e22840268776827306f41c8411982b2057a081c4550c6e10a46298c0d020503ee2298392809b1104455404988c61052011c04d0092008a05ec0bd044903be15385211a5e0d2a074c517039e08c205bc5a50001026e17e882680cb05b42e640378016000c37f402385c60b94107820d137d000601b806500020ddc04d87d917861fdc670802301d222ac023894f016e228204dc0370002019404d80b78e6e0fb204dc03701361fdc18380230002019407488ab016e2282074c48508c2232a048c1bd16f9019601b8001068a02443cd823b00ca03a43ec82630c0616f451e837300de100a074c0371166281c04dc03701221e6c03288ab0002008c02382fd129e22842298a2a8123019401b88ab0002024439b83f0812300dc0008453114206140234065806e000423084ae809f0ddc2a281ed09ad00de00084670c6e019400080e5009e00dc0118b5501221ecc3db87b9031e026c3d084f5194a011c2168b528137119c2da82d70c2a035406f86b8812301940008091169e16fc1f640918046013c000806501ca13d46528091033a011c1ff82a7121a1a2449c8ba100a6341a048c03700ca32940008467009e039427a8023145616d416b861501be024406a814901361b1206ac5bf14ca004a04dca2b054e2434344893916a61e5c37289f50faa06ac2df8c5c8123008c5bc88a91a22229c3c98245008d0196032804f01221ecc3d88023008e286c4a740918002024440c853501360ddc5ab409b80022a2c03283ff194a013c0008a8b09ea026c01182a7121a1a2449c8c9700ca074204dc04f00ca0672048c04f00022a2c011806502120e540128ca501221ecc3d887b70f7228fc38688e714360972048c4f5033a0ffc01182a7121a1a2449c8c9716a62272032c00108ce013c01b8023021203ec077811910a213d465d81390136024444f8a2500c9024607680d480cb0a9c64f82a7121a1a3c312868d154e1a2449c88f50d22226c42782a7031e0d1428b81d505ce0244025818d055603a454e80650ab61f3c0e1827304ea09f4163409b8046202440882a7013504e60118109000200dc23380fb009e03bc08c8cbb10a213d444c8d11101604e41a88a2b16f104e6076868911ea332c0ad82e881df1ecc3d887a30bce03ba08cc001009e046454584f482330004545800108ce28ac0118109000200dc23380fb009e2de408c8cbb0272051c44f88b701da308469f4147854e223c4868ab5113904e64048811101e126c4e54119913220846888b31101500962338541004903ee16a82d70b6e2df405e8b6e81cb17c4556409b951e243202fc031082a0dcc4d6402586ee0edc1d8809b00be00944c740d598420ba406a822b193d02f65be808905122dec1774037800200dc22e804f1862249c21485cb0746105201bc001189a000423380370a8216c4053c5cb19f100de01b80a700460be4023894f03a102de4a78046814f013c0ce40378002119c02782f900460c742db8ca5008e151c29a81c7006e04e44a788a680a716a4457404f8d56000201bcb0b17be2d72000c0230036218c3a6889110f200743fb804706560bec00088ab031e179c225825d0d121a2c34686910cfe24e446f863d0d860bdc17a8ba70baa175c64880370ab209dc24c8b59096a11ec02781b9059e16a40598568809f1824305847f0d5900de05b80a702190006000848508a22e1400d8a09003b006c00e804f0529007600d804f003a22ac2f38023031e000421088791122218c3dd8053008e0cac08c8a9105fe1a3401b863d0fb20ca463d4053803622cc0298ad30f35014e011801b003a013c455818f0bce1eec43c80510a3a014c3ec80470656112c17f8b9118921a2434680e30cfe18f463d80b305b625142ec40538c4606d2027c023003621e400e88ab0896179c0c7800108422244431834505f220b418e831f008e1f643cd804f01e21a2434688f5127218f401b87bb00a6204c67d8a2f0bae175410180e3092a15d449a8912806f179c07886890cfe022c346863d11ea1a44225818f00a20a6463d80b910922b9405a8a63006d022e0968c74806f200401b404f80360c7c3cd831d0fb2011c41682f9004621e400e88ab0896179c0c7800111221d344318345116603c404586890d1a1a3c34887bb0c7a1a8c31286c318de133c029804f1025014e19a80b301be032c08686fd01c62702027c9390bce17542eb88f50896160c67d8a2f0a0632c4271857f041a0394029401d800212142288b850036))) (q (q (ReplayFast.packedGroup 6 0x16a406a422b88ae106209cc4910ac617e454240d5915e035442086b1002e1fcc095c5a7117103ee23585b881ab015c1174099889601442a540578d5e005e02b8841002e08ba027c48d1259005e4148017114e015c42085a5115e30b44a587730456013c2d68bcf08c22c0c5838c67116d013e37c88e70dde23d402b8841009e203c19389411522227418d8796802f015c42085ed009e203c41483271112216c3a280d505fe254434488f50cfe0b9417180e30406169417a82f7115e09340dd812b025e04c44d18099081a0c743ea825303821b9400b88e3079224b206ac7970922037413b40c18b9a15ac49640578626015c45780999246185420680c080af169445c80570132185c4534099813222dc02b85a5117203ec2d98a710a8e1edc493804f101e21d4263889d117603543cb80dd0369026602b85a51172131c07d8099064a013c407858b0272334c10a889d1176178c5f9421588ba16d2060c0c105a5084e2da85b308e2153a07dc77313a20924457899b01f5056624d88ba827318544dc86e5024b07ac07ec0df05a503ee206892304b1026604c835901f60b5204cc09915a61e5a04cc2d505ae00bc04c87150c2a1b9204cc13701fa20a44ab8773125a013c1aa880f05aa0b5c14780b30386222442d87470e8a1edc09280990912192445b85cd0faa156c1eb80a905e621d42308414824b02740d880890c2a0944162848d040d03f616a835701f7185420688af00af17d4124404f809e0c4c16a82d7005e015c07d861502721b9207dc957009d02661ab835905661eba02bc0570ee6013c13988b90132114422988a710ea0c4c30a82d705aa22ec05980df0bbe1b944dc81bd0f6e0bc407187108183037c372409984e622e4496848d049d015e02780fd05e20c4c16b899b05aa034c2c38261081a084a027c8410132013c065805714521edc13988b91176178407d88a7090a155c20c87d508c221d4581815914ad015e13980568133013c07d88a70ee611942428908809f09cc45c88411176178414680b301be037406b86e50f2e1dcc0c0812503ba085404c804f122902663b988750132113c27e8a6114ae038c37c82eb11ce186419280c0824b210413988b9051a035c3b980dd0f2e22ec2f08289122a0494346893704fa08ac2d6427d89fa09f2146c27311720b64144c40d1229056637c88e702b109f64c78b02824b09cc45c85e104f903ee42088bb094e049406582890f2e03ec44e8185105103ee51a80fb0f510a2613988b9024a032c2488277918a24520accbb71051049613988b91082129c0ac8277003e1dcc0c78125122909f65c88828824b1edc13988b9081a049416d855705f20c7c3ea87eb0f2e0a6413e4125881a037c06e86e50f2e0a243ea802708260492144c7b706160a643f5827d955e22dc1d78b0284ef09cc45c827701be032c37285a5119222ba13bc273117228a448a427384e60b5416b802f0b56185406b86e5037a0e4449382759176000436b408b8676022a139c5ab0626098e117884084c333b40ee86e484b30b4c06986e484a307c40f086e4849f1694125cb85115d091637785ac82b3229c00f815884770ddc2488c92846b03445b1422f800222ea115c44d088e113c453889d08b221d2112c1830a95088e0ee89048433123c1b98c92842706f40fd42118a321454107c0731089015602e845700a907160e281cd11c5083639b8b4a825b0bdc17a812d025e23ca102cb150da9048e091867a8403032c2004115822a02ac60841fd86f20dcc4c641e38b4e27220edc3c70026002400883650829075e2b08267079a132a0dac319092205ce2e6841d0e6200241c14127855208d207bcbcf01ed041619b81d681ef20f4039884701ee25944ba8841072620d466281da81ef16fc5c24073993a01ca06ac49b01da1114028818316ea0442039c0f703c616d4493846303fa20d410081b50f4e21040aa8761107610ac3fe80d505b22dc416b88430a7620fc41e8105024e01ca082c1550a7605cc082831d11e106d642182010a7606d2100c9df108507f6595884283eb10bc12340d581aa20d40f1c8430a8e078a093c49b108d035606a81f5107d03de550884281ab327449380d5107603dc64e884311de1e9c47e876103fa20f405985b301ba14bc5be87851082080c3328127125d03de64e884301ee20ec10088ef0f4d08060aa87610ffa3274421842b1656210207bc155098e0e5c64e884301ee1154426839283fb13a442141f594ce210a0f1cc9d0b65076e618883a83a7169c000415d86760bdc0ae85d6836f0c4c509417d83120c2c1a940bd967a221c2b5841d00921362053c0bd16f9012602487e11a96029c0f181db107e06dc3d381c705f201243f080b3038605543b081e7059e20d4337866d0c822ae40e987850cca05f441e40a7836e029c2f9806b1505029e0f181db107e06dc3d381c705f201243f080b303861d84167866f0cda190455c80a7106a074c3c286651385029e0e381db014e20fa0f1c843193a076c41f8d0303c5079e233897483c7159459e41db836e012401784c7038e07e40fe8155064203820dbc1db03be06da0edc1db03d206da0edc1c7009200bc37980c90645076619c82f504ee17520e9c02f0386034406487610de60bcc0f18bc483a321fc2e641c7836e01243f089bd167a12342b58b8509a6) (ReplayFast.packedGroup 6 0x1c5c0e8417b85fe176c5c8817b176501ae0b787ef009a1f442d288a5177215b44da404d803e1ecc1a285ab0b4a229445685e100d61dbc41282fd06562edc34689370e2e05fc43883ed009a16b40778191115105fe2928a568127115c04b401f812608dc00f4093965e05fc2c58237107a1dbc2d5816f0fde07b4191871707da21c439a851f065e1f44049879316f20ca2197c31d0ada180c2e6432986162aca191c16f0fde07b42d583230a8a11cc38b8b848647135c1be8a3685cf114c152417f915205bc3f785a518ce2292069c16f0fde034c0bf42978c2a1c0c5ca8296846f05bc3f7897b165d079e38b805e83231ecc28787e506ee0afa0a0c8550085015602a81b5028105be0b785ab115a000441e89c30e2e0b043e8819111fa1dbc0f38871146e26f42b58cc709a61e4c11b827c85830c5c0e8880714ee1c0c2b88010846f064405d8c4f0f66072c02080510a2219b455c8237053a117a15cc0d7045508b622a822d08510ac6234816c850312345dd400380060ae20fec00303f900ce001803282af000c0ab405b8006016a0d9c003036509ce001872c832f000c0cb41ab80060b9a0acc003141504b600188388257000c19f40eb800603aa07dc0030561035600183648183000c1e2408f80060cf2043c003050101f600182c0809f000c0474043860a04b2020c30d1a8900fe18c849117a900de0018345007a1bfc00f83c5006d00f600183c50212010451e800b0d7600fc01e40418b5604aa01fc00315ba178437c88e7078a0104396803f0119010600188e7078a0374369803f972230a201ec5e1004900de25384650e2e076a012c5ad001b000c27e83650b4a169c36286ed09ae134c5e68521093d002e0018365087606ac3b24003804a0c8c006800b00060ca43818087007a15343538037008603046628c310dcd00f60ac89d7064500de0128323008601041398248804b0ca4191803700fa010c01e800d0006002c06a86a708ce030400086f3004a098416285ff13a90096006800b000600dc06080010de60c8c2fa8003001a002c35c804f0416030419180d50d4e119c19786e706521c0c021803d007e03ec376896f0b7200942a386c50e4a005207dc003001a002c19180d50d4e0ce407d854106690ce6001800d00160c8c06a86a70086009419ac5a90d890356006800b00060354191833511fa1bfa19ac00d0016000c19a801501aa0cbc37383230d72013c2158016866b0354027800d0016000c19786e706460ca438180c10bc623f447286fe865f0c8c021803f08aa10da06ac00d0006002c19180d519350ca6191846306461a840ac4323806e1d3a043c0870e95084e26e8212802f2cac00b432194e6005a053c4dd014d051e0a3801686372ff400b43099902005a183c8cf002d046e26e811a85f7323400b42f7922e005a174cab1002d0b9e46d801685bb318c00b42cd9916005a141c4dd05050b1e5b28016858b206400b42bf9792005a15ec4f9002d0ace4f4801681d703ac00b42ab97ee005a154c375002d0a964f280168443088400b421b8436005a10bc217002d087e10f8016853f0e3c00b42938b0a005a148c4ed002d087610e8016851b13742a7428989d6005a13ec529002d09de299801684eb14b400b42738a6e005a131c4dd0aa1098629a801684a314ac00b424f8a62005a125c4fb002d092627b8016845f13742c441b589ba0e4a0bbc527002d05b626e855282b7242c00b40d5801a000c00580d482b3003400580030de6035601b812a810f00dc00680030016021c37980010ea5021e01b874f0a92010401e82bc806f0f1c006800b0006021c01b848901a9021e01b85db0ea617742f0874b0e56021c2d3871e810f0c4c2e68567078d02160288b18806f169c38f8085010e16b421d803701ae05b2043c07d0b4a1d0c2d3871f008600f400584fd010e0ddc1da83b708c205643a583d30a42127c26a415989fa158c5e484db02b6005a043c5a50e86169c38f87331602147c286874b07721d1a01bc00d006e16943a1800300161d943c4844f08b21cca042c5a50e86187c377893902b21cac1178747010a17542ba8176810b013c043808500fa06d2117c8f500fa021c04285a50e86169c38f804f12f61c6452981b5866e2bf20acc1590ddd05de021804109f5056649c804f065a17542ba80430082056427d874682b324e402788f50b4a1d0c2d3871f0016294c5a98719093e30743a5412b80021aea06ac7030bbe1aea060c00d0006002c35d404f99661c8a00bc0170fe6013c095405782ee1292027c04f0b1e229a029c345003d013e0278057117209d406a88b70496005c3f982610ee6092402b88b9049e119c117884101821e5c05d8875075209440ac8052818303040da426180ae22e4124846b083109662f78c391125094612c82510ee5096602b88b9049211041d44253935e007a128c4a7003e10ec02b89cf1171093e124841883d307a45e0424980ae22e413a82490876015c2da88b88493035445b82490497178c45d424980ae22e400b87f30492227422a85a90495092602b8263049221d402b88b9049b119c4e74053802e014c3f94249802e1fcc0298057117202cc12481590f2e098c060c3190bea03020acc8b904c61dcc0c180d5116e17d40ac8c3b0d8e18643328c4f0f6d092602b88b908d62e1206ac0170fe6)) (q (ReplayFast.packedGroup 6 0x9540bc81890ed21e3418f80cf142e054c4dc82d300561a1a0a3c0cd00aa007402983bf077a0eec03c807700ea16b42d2850d17c20fb443540cd891a0d1a02ac08300a6007412987e9077e0ef41dd807900ee01d41f383e3089a1da463280d700aa1c4c1158805031211ec40f84b10de2350a041c0cd046e1eb4041832301cb0074384862103a103363d6805307ca2244066888d067620dc2fa8a7f042a1da44358a590d3e24e407285e31129039614b801c819b224406680528107014c00e850f0a22142c448886b01ca2232029c08310fa00740a38235040a223402988910a9a0912041c01d01060afc0e888fb0dbe08d4102888d028e1eb414682c1106e17bc19442c180a6093444842bf846a081444680531122051c43e801d0a8209164358cc5112908d60298891112a00044eb8836840b014c44885f1028e007443e82050a8e152443587ad087a0ce447e8768840b014c4ef88908107014c448801d01062234284850b10d631343d6408389fa014c448801d01062214281850510d6261c3d6408380a622442f8801d04a61fa40568083000220da029c01d04a61fa41df83bd077601e403b807500a613f4287850d0a0e14043d6886b111a27cc5f04053828e081441b85ed10fa10fc029420590fa051c21f801d07ce0f941028161803a141c446801d04a61fa41df83bd077601e403b80750489051e43e8161106e08d40a38890848b13f4280808317c1051e1b0801d04a61fa41898717028e173405683470bba159c446423590fa05841b2883704270d842da41618676084c0a3405380a609120a3c01d07ce079c43588970645014e1f383e51981007644a814710d60b043f483e707ca0f8c00e8891000220dc18985f5056616d44eb80170f5a10ec27e888d06ca178c47e876900a224c40b0828f02f20d7200ec5a5077e01d403c83bb077a01dc5f082c10fd200743d6827503da135c19083d7068d00761df807500f20eec1de807717c200740298836803b051c1df807500f20eec1de807717c221ac16087e9003a149415f823511190afe0a382c10fd200742f082be80a7051c43582c10fd2014c446852305ba08e414e8be50f950c1e2fa815a85bb176c2ee815b11210afe11c82a705421eb418387ca846b26f415f4147828e0b043f44147867a051c1288234828f051c1dc8837067a0f1c0fe841a828f225419e83b9106e084c06f80cb006e0b740a3823485bb0f9c16e8249100a080c368881e8797035c11583ab0e2d0f1e1f383e5087611a4229834f0ed221f412a8cc10d790cf619e83b9877222441e2c26113ad081e1a3838d040d0ee61a382a9046b16944424141860a0502099c48f026502162888084833f067c11a43b78bde133a0bdc5f902f506c625381b0876b129c23943af894e180a1d5c4a70945007e260801e875312fc00f43a78976007a1d1c4c5003d06a60d4801e835b06b400f41998332007a0cdc19b003d0e66228801e872b12e400f4393880e007a1c8c4a1003d0e3e202801e871b122400f4389890e007a0d0c1a1003d0e06232801e86fb11bc00f437b8bee007a1bbc601003d0dd622d801e86cb118c00f41a5834a007a1b1c5f3003d0d862fd801e869f118400f41e7803e11840f342a98ad60aa21a4c48d00210d1e009801100121a1a1a1c29f04910cfe1bd839a85830b042d3889086530a9c5d842c185820ca2197c46d003d0ca6129815b06510af64eb817a84a7169c44882bd04a621ac19787690896111400f869d10f90cbe19785a707ea224219ec8370677000444a432f84a621ac15e85a71122007c160843d124e21f2129c5a711220cbc19e833b04a50cf62d38891057a10ec2f9833b0b622242197c2bd0876169c4488769065e17cc2d885a711220cee2a08328865f0af42d38891003e0b04220887d169e0ca62d48884857b225415e85db0652007c2d388910bc62234197846b08ce11543b4886b10fa0ce447787ac86730f9c1f283e300a2144457b839e865f169c2da88908653169c1944205840a074215ec5a7057a007c194c8951122118c00086a1106d0af615e86bd12720c8e5d58894857b169c44882c10b520af444242c18bea05ea15ec3e707c612b423d85a7112202b45c2863508aa21f214bc3e7173e225212ac44d031e17b432742378bbe2252109c5e1112907461f283e909c9061e521887a82f705bc2d380010c8505be0a680bd937a02f2069c135009e02740a74007801e001c07040a9861e0b5a035cc890579013632e82ce803f007c026883d000222b2026c71700d61e4c0b787ef003e22ac18985f50e7a214c44085cd008e275c2ad895505aa16d41608a37099a02cc0e187d1009a2294069880b02f61dbc30a8467172a21c43d98051053a02a4419417b803e274445540d382de1fbc189801f115617d42e68a370ace0b544eb84cd0b6a25540bd8187022e084c17d80d282f705bc3f78313003e22ac2fa85cd05aa275c26682c102261c5414b411386260b544aa802f0bea23c40fd81bd124e0e42035c16f1a721fba029c177010501364548ba9040d007e00f883d02de1fbc18982d704aa248c597401f803e1ecc0b787ef009a01ac43880530ede1cd402881d1016603745bc81130c7a1a340bd882483a305bc3f7804d0fa20c7416d85a5177106460fe841c82f705bc3f787d1063a037412a879302f6) (ReplayFast.packedGroup 6 0x1f9c03b81d3106900964de84d9014a008c128853d0a82079c01a800f03ca004c2468b85083a11a41d680e102660092052c02f0012123420e403583ce150429e8251137a136427e8023001612340608b85083a0eb406583e103ee09b4012c5cd075e01e404f400b8c3e008c0088c290ca22eec51e803506be00dc2bc85e30de601e459f895703e6002c594829d004a1bbc37a89390c4a2e7c5d18ba70b22164c24c83f880db008c30f84c70ab615ac5a3856d0b86004400980090ca22ca45c286a7053a09442a081e708a62e6c2ef86e7093613ba011c9bd098e008c0368545014a26143f384d912f615ac079cb3d0022004c0048036814b26f40f4802300da15143e48229098e25c440e82750c3e0c0403b813b106901b601189bd09a6135c525856b0ac6170c68d81ed00222e143538b8308ce051a011c9bd0046134c26b8a4b0ad6158c2e18d1b03da004420e8367170600dc1638049014a01b2011c9bd04ea14fc01184d90ad617142e180110026002420e80a5006e1bcc4bc8b8300db038409b806c804714fc13a8543137a07a40f781df047a07b401180f30149008e01180f3891a1cdc055c5a7167d008e0e184fd137a187c20e80230b4e1f7c3fa86ed0eb615e42ee80ab05e21f745f18b1714ad008e00e89bd083a02cc5c2843b0c3e218c3fb8001008e21143bb86fd0fb201b4055830505e2204c16783370cd223d44a08023114208941cc40a5937a187c5c2841d0702115c0628b870dcd01e603689bd0592039403b80a502c203ca036c9bd059201e407280a502ee04e418c89bd011a107406882c900f2039403b80a500da02cc30f81c3099a17342d380470f761ddc5068027033a0c0414e86bf059d04e64de813880f326f403c8139948a15ac26980a50b4e1e6a03cc9bd00da162c046841d0272134c26b856b0b7a346c6278078827326f4046841d014a04e40bbc14709b104e60ef80798b4e2832036c9bd011a10742638b4709b2134c017806d0a7e077c3cc8bbb01920302036c4c7168e26f426980a500da0424091813900f101b64de84c7168e134c046841d059201b40bb877501a21e62079c9bd059203940368177026e05b4079812282db1c5c0b68381170903ce4c0861f0bc6011c4de861f0606169c39b8b9b170a107426c8457022e02cc07981c311420bec16788130cd224e46544161826e0b24084816d02c226520b6c9bd0e2e0d8420e886d000e15ac26c85cd005e0c5c0fb4161937a060c0a384d903861dac04c41238b4e22f203cc9bd0592158c26c8079083a27bc017800703ed029603b8397137a187c164853b0a8609f4066806d014a1ee43288cc5091a06e43d84077937a187c1648077026e048c26c81c302c214ec02385f50a8209f40668877060623f43b385e30af202ec16786691272249c600886e82c326f40b08079083905864de82c900ee04dc09184d9005e05b407081610212077c036825113a505b60598011091a2e144e989bd059201dc09b812309b2070c30f82510a7a079c22985a7008e22f445083030bc615e46008701059d05864de82c900ee04dc09184d9005e0384353810904a215140364123937a15ac2e18011002600245c2841d0d4e11a407040778246051c09189d3137a13640e1808d083a02cc5c2861f04a214f40f383ed075a01dc1f085a7008e22f43cd88a10af2178c663806f1802067438683010739051e2d38b9a824726f4046841d0bea15043c580db01920c643538cd90b99029606685f5008e26f430f84c700a20294091808d0372046c01f8319198a2a342e64123889601441818aa9044a18fc0e181cb0c4a13643eb855b0e35033638b83651709029602389bd0ada29dc26c808d0e2e070c181844b0449010614e81cb0d7e0102036c61f137a0394036853b0bea150447e877519ea1d9c5c281b90a720d92036c9bd01ca03340bd85630a7a1364052806d0b4e0832036c9bd0c3e0c5c2e38b85083a115c08b8381005e07dc0de82f10b4e01b440980470f7621e424d820b066e048c17140a5937a029407240cd937a039406680a58eee33d40db80a4819b26f4072816d019a11a42e388ca81cb134c26b856b0ada004c4e240cd80f20296052856b0ac616f45918b8511fa0ac2052c5cd0bea17e40b68b8508d2260204fc61f09fa0d1459f848d170a173421d85af0bb60d842fc896d0fea05b42bc83ed0fda020e2548c0080f3123403bc5a7147901d613085b680a70e4c1a7829f03fa0ec2015c38f071a0e9a00ec083106e0cec0668083106e00ac0298075112a17841c88077003a094c3f4841507960da43b481e710d614341f283e314ae113c19f4075805601d45ce888d00ee020c029801d04a61fa41d483a7013e0e4c0da843302ce28ac20c80d7035d01de015839900a501d644a801d0a0e020c41b85eb0056014c12987e90e2e0e640d9807504720a9c4dc87ac80eb020c41b83bf00ea01e403b83bb077a007412987e90056014c1cc8a2b0e261c5c20c80d70ed2060418e87cb014a207a041c01d00560d84041888d112a014c0a388910bba05841f380e5173d051e1ba85b4810700ac1b0801d04a61fa4189820680ab0e342e6402b803a094c3f48083005620dc38a831300aa18543434055803a094c3f4802b106e0c4c092808280570cec2f680550106007412987e9019a051c37b86c30c9e)))) (q (q (ReplayFast.packedGroup 6 0x8e0118007033906a610f824f068506762d287d283370a7c1528199086101d62338074833305d41d54023833206cc3df831300461e7c38a82d70c2a037c35b40238fb2093411481b30f7e1f64003819b0352067408487c9004616d405681130f86178c3e08bf508aa1f3a011c7d90fae005c11481b30f7e0c4c3ec80070336067408480ad05aa044c3e181c300461f020d9c007137506b61b285b483531f641b2819904261f620cec759033623f43ec419b833a1f6a0ccc7db00021f12034c1a107020e241d4404380d2019c021417b873210da0bbc1990f7605ec0bb41998fee065e2d4818b800e22ca0bdc313052905de0bb8844827b0e04094813c81df17ac077413d806604f20bcc0010ff105de00088c082e3001c41f416d916a3314458411b82361e72021c8550085058645985dd1169055e0d48199009d05160a281ae828f129400f4141869e0e4c1d14057871e015c00f413d8e2e105a094c3810e2e242207acd4101e90466003882681eb177c07a86ef14421c3433e82e309361c2c316843f0b5a109c2708385040613f412440f58bbe30d2060c0cb01be030205fc9f50c2a1b4c0f880fc8043008454f40a386ca11da010c0210f7a040c05f87f8804317c445f8a830bb602fc07a87f902521f6c01082a707f6145456b877900a2112c051859502321aa43638a59074224642598369099211ec0dc8a99084a228a08cc6190cbe325461980b303860b62051c44b00a20a9c1fd85150dd61b8c37488e70c32197c35186c3121a0d4c64a811103aa2964259811905c204f421280a282530edc0e786eb15ae197c619877881eb02fc3fc8a830bb60c742e587db028225343bc40bf91160af200bc5ff002d028e05180f50c6218bc05f40e7832e04a2010c02101ce1de40c0879d0712051a073c0e70043063c0c4877900421e720a3c3651a12055a0a0c1030f7a0a64028844b031e051c3ce80dd18c2228c0a082fd105d050608187bd06a62b9434680e301da2a9c0a04147831e112c08187bd05320144185817d15ca1a34071863d154e32540598c61114603b40a0c28b1029049e0258126827705ec1d7410382761de40818147068a050445a8a2901be032c464803c8283187409d8779028e040c0b682d9195a05844f087db02820be45508c4d117e21ec10085150542157c22a8365019a32d445186df064a0e1c47d8cc305d905b608189e10fb604ec3bc814702820be406f80cb007a18745508c4d136229b445f887b124e0c9428a82a10abe32d454f416182060b3430e4147828e211a081c13b0ef2051c42380ad0bb620540a0831f0b961724417879d064e2a44344868d11ea24dc4a088a302c222d4081861c82c3205409d87791282228c05685db03da0c841f6887b05ca038c11688c10a1a295a0a3c313028318544dc8cad01fa1aea09dc59d01ae34c40f58d330316230209cc32702be23dc534412f8af230145a9409f825e04c404f413785260d02099c19b035a013a001c3150005045e1c680f280a7093c02940e183960a74070404181760102073c37d153e16d2072c311142d03861798b3b14b101561b8869900a903362f78afe818b05c41d540bd810208bc2cf401d803a0502021c01d0085029600e81c4813f0074471408f803a039a042c01d041101ee00e892880f300743134077803a01ea036c01d10d1015600e86ac806b0e3c1d1402786c20152012c1ad011d008e48e88dd0109006e14e8024801702244254007937a008c00384d90ad617140088013001200dc59e807905aa2e0a003c023137a0294036848d083a006c066807713ee00d4266806d091a001c2e685db137a029420e80cd0166002c01180bd00f20d8401380c119ae03143bf875b0ba205fa013c9bd014a01b4246841d019a008c05e8079006a133400385cd0bf21fd404f87df06c2176c5c281c300160e5c30f8027037a1efc14e89e70eb6115c08b82470fda0bec125849b0fba15d419b8c2e819b079406580c0817b01b42468b85087600d427e84cd000e17342ed89bd083a071c2d686f911ce169c01a84cd00da123400385cd0bb626f420e80a50c3e1f7c5db87bf004e030466b80c50efe2e443ad4007803626f4036848d083a02cc5c2843b006a13340e184fd0c3e0be42e082d100ee001c05e85e10b5a1bbc37c893911ce19ac16787df06562edc077834d0baa0d2c4a187f50aea0a3c3bf859f03120e3a003c01b137a01b4246841d05a201dc5c2843b014a00d427e80230c3e01e418c831702da1f7c0fb85df037a001c22b81170fda0bc424d87dd095225a203bc0230c3e1fdc00080791089006e036848d170a00d4266800b072e008c4de861f0b56006c29d827d0b5e03340dc80bd0b9a01e41898c8280db26f40528035099a070c00580230c3e00440098651006e1bcc03c8b3f03e60c4c4ab8b29164601b42e6808d0e2e01dc39b8955081e16d203bc5df02fe1be430c89010cc901b62ed85f50bf228f45dd829d13cd00d60058023137a187c26384d309ae03942b58b470ada170c2de81c30ca22ca414e841d01ae16cc5918b9b004b17744f3400b804626f4263802509a6135c072856b0ac62d1c2e180a503ca00443288b8506ce1a9c163846703ce142c0054025937a187c03684d9014a009403b86a70022123420e80cb006901de0368025137a136430f81e5006b) (q (ReplayFast.packedGroup 6 0x22e00b83450015020e2f182b30b6613fc097854d07f61d9a00bc0070ee22c8c2b880830eea005c3ab82b5011629dc4cc408b964615c418b819f0b7e03e41ee8271037e0204044828503620d6a041c571062e17e415d828713dd005e04180170ecd020e0cf8b230ae2000c3ae818b01061ddc67a8a76802f000c3ae8017033e1de42f18b230ae21d7c3b6808319521ddc3858a770d86089a00bc0070ee2005c2d2877702da16d200bc0070ee2005c4eb8998802f0e5c2c5822908aa1552001c1790eee06843ab816d02aa06544e785b3002e0c1c21d82610eea1dc40ae876716461d7c1e4877902da16cc27e8345033e1c3c3b1892719ea000c3b68755093601e4543802280f3178c1fd855f060a01ec60386df0dd61ba42bb857d0cfe199c361808b169201e20b6c5f5032905560aa876102da05e43bb89cf036a1d6c35889aa836b2554207806482db05b40bc87770b6a16cc0d084c708ce0a32053c091014d068e18e802283431de40bc877715421dd40cf816f0ec217d44e785b3056615343b38cc508aa1db20c9c29d123505760e186db136e1d6a03dc55f10c901e61fd8079066601ec3268c3b18d6064a098c3050d921b3433f89390cce31d40ae8043026227ac1518266833f06440bc8776832f05bc3b0419582aa1d820c8c36506c616d2032c31300c905560aa816c83172c8c67a8a6482f3001c4ed414188760e8c0a0838f181d05de4fa802282e727c4011416f816e05b6003877082ab02dc3bc41518ace03ca024c2d500920b5a0a6c00703c5052e0a5814d0a36001c45a80f503ce28720a6c14b0416080c003851b09fa0532029c19b00a5053650e83431135052e105812d09fa080c68c8248827722fc0008072826b22d4000883e825b23040cb87f7000e22cc28b88bd000221142fc83130419038628b80e0818b073c28e829d0bc60fec0624129981a10a208ec44b031e0472091c1550ec10476153825881fb2b5c30a86ff007a1bca047c33705e901f600987f7089a113c0f387e6802716ac3fc80010fc2023c3fa8017011e1fd407e81ad002604d43f6401380261d6c091844b0ff2126c08e80130246023c3fa85ab0ff200043f0875b025215243d0842b0fba001c3f886b50c4224bc101812d197201f2096c12300261d6c04787f5025215243d080070fe21ad431083870a0613942ba80510896186c1cf83f301fa2f4c2cf401388d6004a047c5ab0ff200043f0808f024f0ddc0d6408f8b561fe4000808f0eb625b447e408f8ff2048c22585e307f60e5c2d580010fc21f8c09a87ed19ce126c09d87dd025a056c2d982b30fe213f43d0805100061dfc0c184b30d7a1b1c49c86190cbe09ec2eb811101720c9407182eb0406049c11981c9011d000e001800a827704d43f6898b0ff104d622a8012825b1fe42d5800112d904a63fc85ab000225b42d941238026119c3f340fd8b5617fc07e40138b56004c07ec1790fc103864b587a480270d1400940db81b60d141148715176a038206dc0db0f29039e18b802281c3185426180fd0da5036e2d4877e81a7064443d40d182061fe41a282290b4e2d140bb403f907e22c43ca85f9007d032625a84750965027e1cc810480c30c1463a8855013d002e005806106320c7c1fe406180160014030800700d31694439406180d20184055800a80d334e403440838ef203d43b64069967a0186005837300c201a40f380c901061f82064c49101cd020e2d5813a80d312442e6873101ba0ff2030c21914fa079c466837300d217e40308acf01ba176c2d387ed0fea1fe42838579010501861b984910552018420e40698922001c2e6873100c303740f1400b8016065c00580050922001c4e6805f88ce017a016cbf5102d002e002800b092200143fb887901ba0ecc20e400b805a119c1b288350632002a016ca2b0027273c3f0400981a2124403481a1070204a455f814b18a900160028319063e0042002c39700120534002800b0026001c1cb80d1092209bc0cf400b805a12442fa80070b9a02b406980dd0192335c2b983d70372320c0054013829a00140118007002500ce22584490eed004e009803311aa34e403040c58abe02be43082f280c31d6c3fb87f10f42073c00d4033892200cc49f4013872e00b400940338066039a016c4910bf22d0406e80d2802722f4007c5a5116100160a6800909220e5c01182c90026034c2ed85f50bf2001c20c841d08760da4016815302a2067c0ca812d03460d5406280af076a04d421c8005001e0e140da806103fe038406d812281c3086c12140db87f60f641cd862b0dee16b43bb80e10f75034e248800702e5004e164814d00121244064816f0bea001c2e680db00260f5c2b381b9001616a40b6889a801712442fa85cd0026159c1ef8007056607e40c5825b0016070413f80d283170d741ab8c790259036e06480db066905be2d485a703150536568801182de1f82004c0090021039e06e841c802312441cb8007029a1f8406e8419036e06cc0a983950b9900262488361034a039c009801103b600241b286fd04e603742d38cd681cf12442e68aab0e620f7c00f80c9157e053a02cc0d700b2039a0e3c37901be106a0e2c399083106de0f3800704dd03962f68d428067037411182d301ca00ca0d9c41d0e62139c16d419d8b9a12ac20a404f82ce013a0cdc4530335) (ReplayFast.packedGroup 6 0x512004c057006a02ac0a8837b0e2e17340f38007070200240ab841902da035c577404f806a015c04e808700560bb41778221009d015e01a80ab02a20dec38b80f3071e079c003802b0746007c1c08399092a07d4252819f00ae022403f817505de173417c8021007e034c040859b04ee04ec041c17303c502061478021007e034c2ba85970492080c04085e119761632040c81710761ff40458c0a806b00840558007007e034c0f1802b06f60084055815101e60e3c2d18277007e034c38b859f052600d40cf8289052213f42e682f903ce001c052831f0146036c04180bd05da03ec0bd808081f7059c08a81c5020d02063388080817b05a409b408386f6008405581510e2e173418f80db005603cc1c785a304ee028c052803f01a6167c1498035033e13f417c80070282020646885e117ad00d61c080828057001c0f38021007e02ac06981e3015603cc2b3837b007e0e3c1418263022e1734052831f017a167c1178081011200ac15c8399006900ae055837b00560e040d78146817b090411f819505b207040604035871e159c08b837b006a0e9c0b580fb017a06ba07ec5010a1e1ed2055c03f01562c9451e803f000e22cc013831301d716a400940ab81d602ac0aa8026815703ac1bd87170b9a0c4c05540eb8b1634a2009c0130fed03a614c81b51085034e0008844819b037406d40b5808e16ac01080010f4e028c56b8757007e008c00a800b0bea036c49387b1000e273c0d681130876119c24d85e303061e8c3d583c31951028e0518313016a1e9a02cc05901d5028e2d280a281930c7c06d40b580020082051c0070f69025609c8c1480ef00842d58001021201dc2d4846b13a200842d5800101ee04d203bc01312ae048a02ac129182d008600388b5158a001c45a85a5004100c60d280da8043230401080950ef1008646080a3118200c406d80dd000e22d405684910042034a018c0fd108e063c08187bd118200fc45f85ef002a0a744338751061605f4346868f0d2218f455386250d86015409a807710f6148c1fd811d089603343328c33019211fc2ae803080ef15044ec4055853a17bc0be868f0c4a1a34553868b0d962694325830b039e145c2af83b703aa075c26580e9032609945a4837104f206ec2ac86970c0a01543308077016a11f40a1825681fb1e1c46040598102016206cc469018500f606b80cb01be00f406c40db800e1e5406d85a50f35036e01f879d01b616ac0008785021e03f4493824d0235036e08780fd01b600fc2d985b5065e001c146410f81fa056c3ca80db0ef600fc3cc85ab00ea1e2c0d688fd0eaa1e7400080c50f0a023408740fd8b5617d407e410f82fe04e452240db8b5603f408780da827f2c4c36f410f92ce16ac07ec78500021e72052c1a3000e05cc01f848d041a02662d28c14806302d4052402b882a00c41c1838f0056043c1d1403f8b1604fc03989cf06ca162c09f80730bfe16d40ae8aa102ee162c09f80730bfe03f4233818703422d1c03985cd0626001c0018013007e0264439418782ba162c09f8073091a1ac460a4099839602620bbc58b027e01cc2ff8a390f6905760ae8aa10ca2162c09f8073091a2f742d4801282bb162c09f80730b52004c00a8229098e17fc189895505aa16d406f840f066204f204cc183061a026209fc5ab00022a2c43d8345151204d401080ac81fb17c447e4023801e1ee200ac015034605dc07e80df01f20b4a00ac5f5002a16d420780a8802b061c0d18b45032217d40bb8615027e00542f1892715ae05fc0d882730272000c37380dd0316017c24d84410046057433c818306ae30dc61d4015802a0a040d8413f8346068409f89ce830f16ac0008345000e02b409a8021030d03b60768672833b0f5c1ed8414817f097c0ce400b84be002a002c25f0009008e05f8022815302a4011411384be044a0e4cb35004506fe4fc8022836f2784011412b8256008a0dac25f178906c64038022834327bc011419584be096a0c5c989004505fe53b802282f327ec011417184d6008a0b6c2af0045057e156802282bb09a4011414d84be15ca09ec25f03f501c612f80708277097c161406f80de008a09cc571004504c60f0802281f307c401140e5861e008a025c04b0535003e03e88bd000e003a03ec5ab02760d1464e8c4f116216a43fa8715062618540a4836d15d9019603e81310b4a01940a680e5004604e40b840e581ae0c744fd813d05b5019603e81310a1e03e42d385ad089201943f081e30fce057c193823b11ea32f426840658a1e03e42d6844900fa04c421d85a501ae019441f8ce91069019603e80d70a1e03e42d6843f0b4a057c47a86891a861344552806480fb04c428780f90b5a10ec2d3807d02ba1d840af8a2b033e23d43aa868901c9057628780f90b5a11340bf80070b4a005a098c50f01f216942d68131000e1dc4226817f002d01f603e875a826304c40aac313029904c60038ad703c504be0e386c481f3082c37788f519f61b3a045c3271445020e0ab803480f3001c44d4065913631943ca401783ce21ca001c0070ee22664032877519ea001c3b880170046157c0cf87790bc6022c3aa80030eba1d7c19b8b2307920d14387876302da020c3ab8517039e0a740988b9909960b141b48767037210543b6843b093601e2032c0070ee217e467a8065132d))) (q (q (ReplayFast.packedGroup 6 0xc4c2e68955081e273a02cc3fb015d014e01b883f009f03344aa4049806e20fc2fa83130086005200fc031017e007c55f80d2808b00dc41f85f5062600fc458801501b6010e01f871706ca02c201ec077116500ee0f581dd0d8900de0068020805b02e452f85ac80572a6c04d88b30a2a21e2006c001001a078a00cc3990059003600680cd01920b5a006c019001a022c0008037143a00ec0d1802b0b5a1be44738619008600f416b4043903a254417f800901de21da015c001068a10ec015819701ae106438b844900d100ee0008a1d01160d144c8868d0c7a24dc2d285ad10e6010c015803d0886065c049889a806f022c0008345006e011434689370076002438b8a9b0b5a02dc0158873032e110c15c889a8077022c01b80450d1a24dc34489390cfe00041a2803b087600ac224843f032e20743d5886f01860414401403b8002022c050830b068a16b42d280470a2600ec2ea885705ea07642ac804f078100de00081a30b4a00dc3da4045861603c41a580090542008a01ec00101ae01cc0b740198656021c000400d80a6079c00c803d006e0be4652800101b205bc226809d01160974344868d0b4a24e449b8a2116a6175c2d6889b1162125422980ff010a003408081dd00b500f602980010b4a00640f380010116203419680f51136114c0e38045007a062402e803712de0be408f403d901a00040b7844d007a0122022c08d019a2b8a01ec32d0002022c344868d11ea24e449b84df0b5900660f38001003202dc03740379372185401e8ca3006d006600085a505d20c9418d80e301b205bc10e8cb903ce006445881ab00e2011442e889a8033215c3a0818f000211340db808b05420d441c586890d1a1a44059867f127218f436182d714a2044406488270032234c030405380021694031816f00a61be447381e700b2226c22981c70093046419580a5009202340ac405980a61bbc49c81e717020462029c1e70f6a018c0b78001011611342d6852101fa014c02c40638002022c1a2846901ae01d403d8ad70192028c0c480630d1224e42d28043104e025c1958a211135021e2d2882680f71c5c0fe808680eb11a406b8179038e10641a4803680e702cc06681810155010e4068043107d01ae03580730b1634a42fc806b00ea01cc00385cd091a026203ac06b02aa01ce2fc80130626027a035c5a7000e00fc4e34055819e02ec2e6404981162a4412e80cd05f20bf40df402d833a303a008c011000e0084039803f00920d8c03a8397005a331441d845500aa0a342db402d80ea0e5c02483630bb6048c010807b1076091c06a87a700d600b43fe406b807e087403540d580ea01241b1883f0246005401080c500e501ee091804906c601d4225807307f620fc10885db002a157c01f845506121e9c074805116a20da444381b880eb20d403a846700920d8c2ed883f002a0084039803f00f603542af80e9149901ee039857908ce005441d86370f4e04fc0564049809234dc41a4049907e00840398049124e20ec66281ac80930124493883a80930acc3d38123088a0054010807303220fec2f1849b00f61ba436180491876060c064405580e618dc41a8cc5107601540cc822c81b7178c01040a785ae029c16a40d58c6e1e9a069c14f01b5033e18c80da818f0c4406d40bf818e036a05ec0cf01b502ee24980da810b114c21a403980720212058c007017d01ee28b807a815b145c0c940ab889e29ea052c08b1721027e01f820c813b037c675409b801e345a015c44f005501f601f807c81171784000408981821cc2043c38112e5020e3a6803f0e9102063bb803f0ee90196431803f10bd013e1e480f2806b0c0441340058176001406d400b808620fc18980350016036a021c2990136010c00488b10bd6209c2d083270d1203bc47a893908760b94027889b013e11da027c42312d20082021c299104e17b403285a1064e1a2434688f5126e0b94171873b01c6052c43985ad087e0b9c44d403586c2002436c88b10b561d0442b80ad0232058460a83370792009c2ad8139053a2e5c2bb80350b5a10ec0ce4035866e1bbc37c867f0cce010c03081cd04cd002e010804f05be002c0048299190e178445880810d121a3447a8939126e16b40f185d705ca00d4211889a8103002c487809b001501e60a980da809f013c03c812c809f0204233804f09fa16c464e84fd0102119c2d8804f0a2e17d423380f7107d020603c80071a0a00fc43c851d116501fe004884280f3001c290851b11620024027851b107e1484458852510e6143c11481e30bf20c4c052807f00ae01c416b82d505ee01e203fc06f004101e606f813c80e306a422982ab025d01be40680f500b3066c44d405788d20162027c0210002149428d8521009e001c439802100a722c41a28151001200042f080f303fa123420188271702061438680db11ce2edc037404f8042000428d80790042000428785210a361494003887300a622c2015c02b089a10ec38b8007181d00ae226843b005601a201ac0dd038900ae1c6878e8053032c06f86e6801300841bd803f0156034c015800702a21c5c07985cd071e00d402b809d009e002407d807f00520c7c0f14029813a173401f80d3035e02240b28029083a02c41bf80d501062bbc0ca813b03ba085c0e0402988220f840b8802900e101fe1d3841902d6) (ReplayFast.packedGroup 5 0x178c0028517053a157c2bc80ad0dbe1ba452684ef173223ec24a8163188600e41c28067182e06343b6401d80420004005801708ce00bc00f854d12fd005e0108001001600bc0f3801d002e204c4aa8057056e066c17b4017808e0074010800903ce178c011877717ea005a011c0210002002c4ab802e803b008400481e70bc6006c14e80050abe15e407080ad1026069c36f401b80420004005802f0626048200bc19b1141003e01080010016013c017400d8bea0aca004c0050b4a003c010800d00fe00d4189800906c2010c45e4011860a0cdc047803717c5003e018801b010200f40c180050076008c0e780210002083c01a88bd001e020c0328c9d0626016c493855b1056227c2208011002e255405382f702910046182802305be0cdc00886750cf626943408641169202e400e403d806a0084000804f041d006e00d803b80420004035820e806f15640304035805e00c62d28004805f004c016c5a90009009e3bb805910f1009606380bd05ad007e05a87ba803701dc45e4017902600fc40840119022250444f400b80222112002c005006e20fa002c00b000a17d425e4005802e001445989271136006c159807d0b6a03442338cc510e5001600587f10b4e1ed400587f1004e1dc400f8b05004a0d14459803f11620a742da846710e60bcc002804c8037007c459801b0b8a010a013c0170079009600587f1006a007e04a801b80161fc460a8055091a17340738021002e22cc01f807700be22c43b8887300821ed41598191124e338a00bc481001700dc41f8313005a002c0138c148017305401d800b0f6a00dc41f87150111002e00b880d006e20fc016836100120c4c02288b30036002c2e68119029a0c1455583df0062007c03c401b805a1c5a00bc037107e00bc01b883f062600b41b08025008a22cc00488b1004226dc0e1801b002d00960958025009100b6029802d007700dc41f803b026203e436280cb12a900ee01b89b7107d00b601b883f00d601144598037107e00b4226802e805b00b402288b3116217a401b883f0626185416a803b00ba16b2017c9570ee100b637c865f0c321bbc49c8045116622c42f48037107e0c4c42b861505aa070c01d87b50db20a744ab8771089a060c01682310096080c017895501660434071806d101a0bac17d832518d20082017c13d005e255202ec6d90f6901261ab835902be04ca022c03f116200dc41f80150626011414e87b505aa185401d4045806e20fc18980450e2a185401d86c501be2bb2022c037107e17d4493889b007e01dc02d855b0f6a1dc402480451162008408c895517ea126c60a880d09de0bdc060405b8bea)) (q (ReplayFast.packedGroup 3 0x5c66283130e2a185401483a4802f0c4c38a8615024a1a9a008c00f10f20084000800b0012162c00d801106c21c5c01783130b9a02c40a68047003206cc21d838101122284059877700a203b44098091136d0046004801b053a003c43c858b00560084000800b000a157c2f183fb0b2a1bac30c802d0026004440989b712aa255c06682b70eee00cc0de80510306042a008c0210002002c0168013000a003c43c80090b1600ac00d81cf0abe0fec14e85e30b2a1b8436584cb06de0dac36f89390cfe1d344318027004a0044023400f802e01dc0078397003a00d401181e6806b005c0108001078a002a011c0210012) (ReplayFast.packedGroup 2 0x7000a00840188003000203ac07280150152072415b40018002002a001c031004200040058011024e008400680110002002c03b800f0006002401080c50009003e008802d0026003c165400d804200040058011024e00bc00f801100420004005800d00420004005800f005e004400f8009199e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h92 h106 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z916,Z2031,Z3309⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R (R Z2354 u42 42) u62 62),Z3591⟩,⟨Z538,Z1505,Z2649,Z3880⟩,⟨Z770,(R u106 Z1758 106),Z2824,Z3963⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4055 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,Z961,Z2170,Z3382⟩,⟨⟨(R u71 Z370 71),Z4144,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1197,Z2415,Z3653⟩,⟨Z594,(R u126 Z1546 126),Z2665,Z3905⟩,⟨Z797,Z1844,Z2910,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1009,Z2230,Z3437⟩,⟨⟨Z467,(R Z4166 u127 127),Z467,Z467⟩,Z1228,Z2485,Z3761⟩,⟨Z671,(R (R Z1603 u93 93) u127 127),Z2687,Z3927⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R Z1888 u5 5) 37),(R u126 (R u125 Z3188 125) 126),Z4000⟩⟩,⟨⟨⟨Z189,Z4096,Z189,Z189⟩,Z1077,(R u106 Z2260 106),Z3517⟩,⟨Z487,Z1358,Z2604,Z3827⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z2772,Z3945⟩,⟨Z895,Z1957,Z3271,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z2060,Z3321⟩,⟨⟨(R u71 Z330 71),Z4122,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),(R u126 Z2369 126),Z3614⟩,⟨Z546,Z1512,Z2653,Z3884⟩,⟨Z774,Z1787,(R (R Z2858 u117 117) u127 127),Z3967⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R (R Z2193 u41 41) u59 59),Z3390⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4149,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1201,Z2442,Z3660⟩,⟨(R Z598 u92 92),Z1556,Z2675,Z3909⟩,⟨Z802,Z1858,(R u58 (R u57 Z2955 57) 58),Z3986⟩⟩,⟨⟨⟨Z156,Z4080,Z156,Z156⟩,(R Z1021 u92 92),Z2240,Z3446⟩,⟨(R u106 Z473 106),Z1288,Z2560,Z3775⟩,⟨Z699,(R Z1627 u28 28),Z2691,Z3931⟩,⟨Z868,Z1905,(R u126 Z3199 126),Z4005⟩⟩,⟨⟨⟨Z264,(R Z4102 u127 127),Z264,Z264⟩,Z1115,(R u106 Z2264 106),Z3563⟩,⟨Z499,(R (R Z1366 u28 28) u59 59),(R (R Z2618 u49 49) u59 59),Z3831⟩,⟨(R u71 Z739 71),Z1712,(R u126 Z2794 126),Z3949⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),Z3281,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R u106 Z2158 106),Z3327⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,Z1184,(R u126 (R u106 Z2374 106) 126),Z3618⟩,⟨(R Z571 u28 28),Z1538,Z2657,Z3896⟩,⟨Z778,Z1813,Z2881,Z3972⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z992 u28 28),(R (R Z2217 u105 105) u123 123),Z3424⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4154,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1215,Z2459,Z3716⟩,⟨Z609,Z1563,Z2679,Z3914⟩,⟨Z806,Z1865,(R (R Z3099 u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,Z1028,(R u106 Z2250 106),Z3503⟩,⟨(R u106 Z479 106),Z1331,Z2586,Z3787⟩,⟨Z703,(R Z1631 u28 28),Z2697,(R Z3937 u127 127)⟩,⟨Z878,(R u101 Z1933 101),Z3231,Z4010⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4107,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1126,Z2269,Z3570⟩,⟨Z512,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2641 u113 113) u123 123),Z3860⟩,⟨(R u71 Z746 71),(R Z1734 u42 42),(R u126 Z2799 126),Z3954⟩,⟨Z907,(R u101 (R u71 Z2000 71) 101),(R u126 Z3301 126),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4051 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,Z948,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3335⟩,⟨⟨(R u71 Z366 71),Z4140,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1193,Z2385,Z3635⟩,⟨Z579,(R u126 Z1542 126),Z2661,Z3900⟩,⟨Z791,Z1831,Z2898,Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨⟨Z451,Z4159,Z451,Z451⟩,Z1222,Z2480,Z3743⟩,⟨Z653,Z1568,Z2683,Z3923⟩,⟨(R u1 Z817 1),Z1869,(R (R Z3103 u92 92) u123 123),Z3995⟩⟩,⟨⟨⟨Z185,Z4092,Z185,Z185⟩,Z1050,Z2254,Z3509⟩,⟨Z483,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2592 u113 113) u122 122),Z3820⟩,⟨(R u7 Z713 7),(R Z1655 u92 92),(R u37 Z2716 37),Z3941⟩,⟨Z882,(R u101 Z1938 101),(R Z3235 u61 61),Z4014⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4111,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R u37 Z2291 37),Z3577⟩,⟨Z523,Z1500,(R Z2645 u123 123),Z3864⟩,⟨Z758,(R u106 Z1753 106),Z2811,(R Z3959 u127 127)⟩,⟨Z912,Z2025,(R u126 Z3305 126),(R Z4033 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,Z2049,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),(R u106 Z2366 106),Z3593⟩,⟨Z540,Z1506,Z2650,Z3881⟩,⟨Z771,Z1761,Z2829,(R Z3964 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4057 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,Z964,Z2177,Z3384⟩,⟨⟨(R u1 Z389 1),(R Z4146 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1198,(R (R Z2432 u109 109) u127 127),Z3654⟩,⟨(R Z595 u92 92),(R Z1547 u93 93),Z2666,Z3906⟩,⟨Z798,Z1847,Z2911,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1017 u92 92),Z2231,Z3439⟩,⟨Z469,Z1229,Z2486,Z3762⟩,⟨Z675,(R (R Z1605 u93 93) u127 127),Z2688,Z3928⟩,⟨Z864,(R u101 Z1889 101),(R u126 (R u125 Z3192 125) 126),(R Z4001 u93 93)⟩⟩,⟨⟨⟨Z190,Z4097,Z190,Z190⟩,Z1079,(R u106 Z2261 106),Z3521⟩,⟨Z493,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2613,Z3828⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),(R u126 Z2790 126),Z3946⟩,⟨Z897,(R u37 (R u7 Z1962 7) 37),Z3272,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z2061,Z3322⟩,⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),(R u126 Z2371 126),Z3615⟩,⟨Z568,Z1514,Z2654,Z3885⟩,⟨Z775,Z1788,Z2859,Z3968⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4061 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,Z976,(R (R Z2194 u41 41) u59 59),Z3397⟩,⟨⟨(R u65 Z415 65),Z4150,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1202,Z2444,Z3663⟩,⟨Z599,Z1557,Z2676,Z3910⟩,⟨Z803,Z1859,Z3052,Z3987⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R Z1022 u92 92),Z2241,Z3452⟩,⟨(R u106 Z476 106),(R u58 Z1306 58),(R Z2564 u49 49),Z3776⟩,⟨Z700,(R Z1628 u28 28),Z2692,Z3932⟩,⟨Z875,(R u37 Z1907 37),(R u126 Z3200 126),Z4006⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1116,(R u106 Z2265 106),Z3564⟩,⟨Z500,(R (R Z1388 u89 89) u92 92),Z2626,Z3832⟩,⟨(R u71 Z740 71),Z1724,(R u126 Z2796 126),Z3950⟩,⟨Z904,(R u101 (R u71 Z1988 71) 101),Z3282,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4047,(R u65 Z33 65),(R u65 Z33 65)⟩,Z943,(R u106 Z2161 106),Z3328⟩,⟨⟨Z360,Z4127,Z360,Z360⟩,Z1187,(R u126 Z2375 126),Z3619⟩,⟨(R Z572 u28 28),(R u126 Z1539 126),Z2658,Z3897⟩,⟨Z779,Z1814,Z2884,Z3973⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z994 u28 28),(R Z2218 u105 105),Z3425⟩,⟨⟨Z440,Z4155,Z440,Z440⟩,Z1217,Z2460,Z3719⟩,⟨(R Z621 u5 5),Z1564,Z2680,Z3916⟩,⟨Z808,Z1866,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨Z181,Z4089,Z181,Z181⟩,Z1032,(R u106 Z2251 106),Z3505⟩,⟨Z480,(R (R Z1335 u89 89) u92 92),(R (R Z2588 u113 113) u122 122),Z3789⟩,⟨Z704,(R Z1632 u28 28),Z2698,(R Z3938 u127 127)⟩,⟨Z879,(R u101 Z1934 101),(R (R Z3232 u59 59) u61 61),Z4011⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4108,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1127,Z2274,Z3572⟩,⟨Z515,Z1461,(R (R Z2642 u113 113) u123 123),Z3861⟩,⟨(R u71 Z748 71),(R u106 Z1749 106),(R Z2802 u117 117),Z3955⟩,⟨Z908,Z2011,(R u126 Z3302 126),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4052 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3338⟩,⟨⟨(R u71 Z367 71),Z4141,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1194,Z2388,Z3645⟩,⟨Z581,Z1543,Z2662,Z3902⟩,⟨Z794,Z1839,Z2906,Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,Z2223,Z3433⟩,⟨⟨Z452,(R Z4161 u127 127),Z452,Z452⟩,Z1223,Z2482,Z3756⟩,⟨Z656,Z1569,Z2684,Z3924⟩,⟨(R u1 Z823 1),(R u37 Z1873 37),(R (R Z3104 u92 92) u122 122),Z3996⟩⟩,⟨⟨⟨Z186,Z4093,Z186,Z186⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2255,Z3510⟩,⟨(R u106 Z484 106),(R (R Z1339 u89 89) u122 122),(R Z2593 u122 122),Z3823⟩,⟨(R u7 Z716 7),Z1656,Z2753,Z3942⟩,⟨Z891,(R u101 Z1939 101),Z3264,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4113 u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),Z2329,Z3578⟩,⟨Z525,Z1501,(R (R Z2646 u113 113) u123 123),Z3866⟩,⟨Z759,Z1754,Z2813,Z3960⟩,⟨Z913,Z2028,(R u126 Z3306 126),(R Z4034 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,Z2051,Z3317⟩,⟨⟨(R u71 Z327 71),Z4120,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1169 71),(R u126 (R u106 Z2367 106) 126),Z3596⟩,⟨Z541,Z1508,Z2651,Z3882⟩,⟨Z772,Z1765,Z2839,Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,Z966,Z2188,Z3385⟩,⟨⟨(R u1 Z392 1),Z4147,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1199,(R (R Z2434 u109 109) u127 127),Z3656⟩,⟨(R Z596 u92 92),Z1553,Z2667,(R Z3907 u93 93)⟩,⟨Z800,Z1848,(R u58 (R u57 Z2948 57) 58),(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,(R Z1018 u92 92),Z2232,Z3443⟩,⟨(R u106 Z470 106),Z1231,Z2487,Z3763⟩,⟨Z690,Z1606,Z2689,Z3929⟩,⟨Z865,(R u101 Z1890 101),(R u126 (R u125 Z3193 125) 126),Z4002⟩⟩,⟨⟨⟨Z247,Z4098,Z247,Z247⟩,Z1098,(R u106 Z2262 106),Z3528⟩,⟨Z496,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2615 u49 49) u59 59),Z3829⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),Z2791,Z3947⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),Z3273,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u106 Z2154 106),Z3325⟩,⟨⟨(R u71 Z332 71),Z4124,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1175 71),(R u126 (R u106 Z2372 106) 126),Z3616⟩,⟨(R Z569 u28 28),Z1517,Z2655,Z3886⟩,⟨Z776,Z1791,Z2869,Z3969⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4062 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,Z977,(R Z2195 u59 59),Z3401⟩,⟨⟨(R u65 Z418 65),(R Z4152 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1210,Z2456,Z3665⟩,⟨Z602,Z1560,Z2677,Z3912⟩,⟨Z804,Z1861,(R (R Z3077 u28 28) u59 59),Z3988⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,Z1023,Z2242,Z3472⟩,⟨Z477,(R u58 Z1307 58),Z2580,Z3783⟩,⟨Z701,(R Z1629 u28 28),Z2693,Z3933⟩,⟨Z876,(R u37 Z1912 37),(R u126 (R Z3210 u122 122) 126),Z4007⟩⟩,⟨⟨⟨Z290,Z4104,Z290,Z290⟩,Z1119,Z2266,Z3568⟩,⟨Z503,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2627,Z3854⟩,⟨(R u71 Z742 71),Z1725,(R u126 Z2797 126),Z3952⟩,⟨Z905,(R u101 (R u71 Z1997 71) 101),Z3283,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4049 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3331⟩,⟨⟨(R u71 Z361 71),(R Z4130 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1189,Z2382,Z3620⟩,⟨Z573,Z1540,Z2659,Z3898⟩,⟨Z787,Z1817,Z2885,Z3974⟩⟩,⟨⟨⟨Z88,Z4067,Z88,Z88⟩,(R Z995 u28 28),(R (R Z2219 u105 105) u123 123),Z3427⟩,⟨⟨Z441,(R Z4157 u127 127),Z441,Z441⟩,Z1219,Z2461,Z3721⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1565,Z2681,Z3919⟩,⟨Z811,Z1867,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3993⟩⟩,⟨⟨⟨Z182,Z4090,Z182,Z182⟩,(R Z1046 u5 5),(R u106 Z2252 106),Z3506⟩,⟨(R u106 Z481 106),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2589 u113 113) u122 122),Z3791⟩,⟨Z705,Z1652,Z2699,Z3939⟩,⟨Z880,(R u101 Z1936 101),(R (R Z3233 u59 59) u61 61),Z4012⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4109,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1128,(R u37 Z2278 37),Z3574⟩,⟨Z519,(R (R Z1469 u25 25) u61 61),(R Z2643 u113 113),Z3862⟩,⟨(R u71 Z749 71),Z1750,Z2806,Z3956⟩,⟨Z910,Z2022,(R u126 Z3303 126),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4053 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3339⟩,⟨⟨(R u71 Z368 71),Z4142,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1195,Z2389,Z3651⟩,⟨Z583,(R u126 Z1544 126),Z2663,Z3903⟩,⟨Z795,Z1842,Z2908,(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z2228,Z3434⟩,⟨⟨Z454,Z4162,Z454,Z454⟩,Z1226,Z2483,Z3758⟩,⟨Z664,Z1584,Z2685,Z3925⟩,⟨(R u65 Z840 65),(R u37 Z1879 37),(R u126 (R u125 Z3186 125) 126),(R Z3998 u127 127)⟩⟩,⟨⟨⟨Z187,Z4094,Z187,Z187⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2257,Z3512⟩,⟨(R u106 Z485 106),(R (R Z1340 u92 92) u122 122),Z2594,Z3825⟩,⟨(R u7 Z720 7),(R Z1658 u92 92),Z2757,Z3943⟩,⟨Z892,(R u101 Z1940 101),Z3269,Z4017⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),Z2333,Z3579⟩,⟨Z529,Z1502,Z2647,Z3868⟩,⟨Z761,(R u106 Z1755 106),Z2815,Z3961⟩,⟨Z914,Z2029,Z3307,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,Z2054,Z3319⟩,⟨⟨(R u71 Z328 71),Z4121,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1171 71),(R u106 Z2368 106),Z3613⟩,⟨Z544,Z1511,Z2652,Z3883⟩,⟨Z773,Z1773,(R (R Z2856 u117 117) u127 127),Z3966⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4059 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R (R Z2191 u41 41) u59 59),Z3386⟩,⟨⟨(R u1 Z398 1),Z4148,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1200,Z2435,Z3658⟩,⟨(R Z597 u92 92),Z1554,Z2674,(R Z3908 u93 93)⟩,⟨Z801,Z1853,(R u58 (R u57 Z2950 57) 58),Z3984⟩⟩,⟨⟨⟨Z155,(R Z4078 u127 127),Z155,Z155⟩,(R Z1020 u92 92),Z2233,Z3445⟩,⟨Z472,Z1233,Z2541,Z3764⟩,⟨Z695,Z1626,Z2690,Z3930⟩,⟨Z866,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 (R u125 Z3194 125) 126),Z4004⟩⟩,⟨⟨⟨Z261,(R Z4101 u127 127),Z261,Z261⟩,Z1102,(R u106 Z2263 106),Z3534⟩,⟨Z497,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2616 u49 49) u59 59),Z3830⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),(R u126 Z2793 126),Z3948⟩,⟨Z901,(R u37 (R u7 Z1973 7) 37),Z3274,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u106 Z2156 106),Z3326⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4125,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,(R u106 Z2373 106),Z3617⟩,⟨(R Z570 u28 28),Z1537,Z2656,Z3895⟩,⟨Z777,Z1799,Z2880,Z3970⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4064 u93 93) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z991 u28 28),Z2201,Z3413⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1212,Z2458,Z3670⟩,⟨Z605,Z1562,Z2678,Z3913⟩,⟨Z805,Z1864,Z3095,Z3989⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,Z1025,Z2243,Z3500⟩,⟨Z478,(R (R Z1309 u25 25) u28 28),Z2583,Z3784⟩,⟨Z702,Z1630,Z2696,Z3934⟩,⟨Z877,(R u101 Z1932 101),Z3219,Z4009⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,Z1125,Z2268,Z3569⟩,⟨Z509,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2630,Z3858⟩,⟨(R u71 Z745 71),Z1728,Z2798,Z3953⟩,⟨Z906,(R u101 (R u71 Z1999 71) 101),Z3284,Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4050 u93 93),Z35,Z35⟩,Z947,(R u106 (R Z2165 u105 105) 106),Z3333⟩,⟨⟨(R u71 Z365 71),(R Z4131 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1191,Z2383,Z3632⟩,⟨Z576,(R u126 Z1541 126),Z2660,Z3899⟩,⟨Z790,Z1818,Z2892,Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z996 u28 28),(R (R Z2220 u105 105) u123 123),Z3428⟩,⟨⟨Z443,Z4158,Z443,Z443⟩,Z1221,Z2478,Z3722⟩,⟨Z652,Z1566,Z2682,Z3920⟩,⟨(R u1 Z814 1),Z1868,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,(R Z1049 u5 5),(R u106 Z2253 106),Z3508⟩,⟨(R u106 Z482 106),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2591 u113 113) u122 122),Z3792⟩,⟨(R u7 Z707 7),(R Z1654 u92 92),(R u37 Z2703 37),Z3940⟩,⟨Z881,(R u101 Z1937 101),(R (R Z3234 u59 59) u61 61),Z4013⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4110,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1145 7),(R u37 Z2285 37),Z3575⟩,⟨Z522,(R (R Z1470 u25 25) u61 61),(R (R Z2644 u113 113) u123 123),Z3863⟩,⟨(R u71 Z751 71),(R u106 Z1752 106),Z2808,Z3957⟩,⟨Z911,Z2023,(R u126 Z3304 126),Z4031⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4054 u93 93),Z61,Z61⟩,Z958,(R (R u106 Z2169 106) u122 122),Z3341⟩,⟨⟨(R u71 Z369 71),Z4143,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1196,Z2392,Z3652⟩,⟨(R Z593 u92 92),(R u126 Z1545 126),Z2664,Z3904⟩,⟨Z796,Z1843,Z2909,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1003,Z2229,Z3436⟩,⟨⟨(R Z465 u42 42),(R Z4164 u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,Z1227,Z2484,Z3760⟩,⟨Z670,Z1585,Z2686,Z3926⟩,⟨(R u65 Z843 65),(R u37 Z1880 37),(R u126 (R u125 Z3187 125) 126),Z3999⟩⟩,⟨⟨⟨Z188,Z4095,Z188,Z188⟩,Z1076,Z2259,Z3515⟩,⟨(R u106 Z486 106),Z1341,Z2601,Z3826⟩,⟨(R u7 Z722 7),Z1659,Z2766,(R Z3944 u93 93)⟩,⟨Z894,(R u101 Z1941 101),Z3270,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2344,Z3589⟩,⟨Z535,Z1503,Z2648,Z3875⟩,⟨Z768,(R u106 Z1756 106),Z2817,Z3962⟩,⟨Z915,Z2030,Z3308,Z4036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
