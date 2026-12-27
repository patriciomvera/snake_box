import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 138550008840236) (lf 141841429446662) (lf 141841429446662)) (lf 91882494582086001678942224) (lf 123159866687700) (lf 208915598884956)) (node (node (lf 1252030385236402182) (lf 647240) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 9224227824150620029082) (lf 141302345490653) (lf 3211535)) (node (lf 123705863954585) (lf 141300197728433) (lf 16846282987) (lf 3342687)) (node (lf 101716168335497) (lf 1712335) (lf 1153054011731837104) (lf 1736839))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 132504104607889) (lf 16846119067) (lf 2089087)) (node (node (lf 828750302635278472) (lf 15301640271) (lf 828750302635278472) (lf 828750302635278472)) (lf 69823350956091) (lf 15369789603) (lf 3522857)) (node (lf 11476983971) (lf 1728707) (lf 132507057873069) (lf 3482023)) (node (lf 1053937981860438178) (lf 1080987069898670284) (lf 2023635) (lf 11543969836))) (node (node (node (lf 112159850864772) (lf 13087801408) (lf 112159850864772) (lf 112159850864772)) (lf 34638307680295) (lf 139103053717709) (lf 9445881518900173848766)) (node (node (lf 270363) (lf 17047388286) (lf 270363) (lf 270363)) (lf 140200686117051) (lf 7449927719) (lf 3424567)) (node (lf 125905692565667) (lf 876635) (lf 8855504637150434525356) (lf 3473789)) (node (lf 8707709976289488486540) (lf 990910679573217476) (lf 8523800631) (lf 17046896766))) (node (node (node (lf 5436088337) (lf 1736771) (lf 5436088337) (lf 5436088337)) (lf 106115288719513) (lf 123710025162911) (lf 1157563658807279808)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 9371806279240076607646) (lf 925797) (lf 3227975)) (node (lf 127005875314855) (lf 6241755205) (lf 140203773485287) (lf 12214255623)) (node (lf 11745452199) (lf 9076798002144061571270) (lf 8389615675) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 106114751783081) (lf 6241869851) (lf 141304224768221)) (node (node (lf 118207768879251) (lf 15033172040) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187757) (lf 123709890961617) (lf 3326223)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 1941613) (lf 3490145)) (node (lf 828755251310133384) (lf 1712209) (lf 1153054011597390000) (lf 15033491552))) (node (node (node (lf 1237127) (lf 12482838586) (lf 1237127) (lf 1237127)) (lf 450611) (lf 6510321755) (lf 14093884496544365527102)) (node (node (lf 7969822190145161576584) (lf 16107044943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956079) (lf 1876069) (lf 3522861)) (node (lf 15235113123) (lf 117111747289221) (lf 139104396091621) (lf 3375481)) (node (lf 59926672416811) (lf 6107619411) (lf 2056371) (lf 1245251))) (node (node (node (lf 1302673) (lf 14228652096) (lf 1302673) (lf 1302673)) (lf 11437512784544503578646) (lf 1826911) (lf 141304359002305)) (node (node (lf 761889) (lf 131955757547606) (lf 761889) (lf 761889)) (lf 140200686117039) (lf 131407143297191) (lf 3440955)) (node (lf 125905692565637) (lf 1794253) (lf 1957999) (lf 3383707)) (node (lf 3288719403) (lf 120960776315076) (lf 17114783959) (lf 105564391079976))) (node (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 101717040758936) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 12819095703) (lf 139654083887216) (lf 12819095703) (lf 12819095703)) (lf 175926223028256) (lf 925737) (lf 3293515)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 9372026984762097385646) (lf 12885426183)) (node (lf 16040452263) (lf 9076798002144061472918) (lf 17114833147) (lf 105564659515436)))) (node (node (node (node (lf 1597587) (lf 13893025846) (lf 1597587) (lf 1597587)) (lf 97318390276241) (lf 14967087323) (lf 141304224653501)) (node (node (lf 100615985488019) (lf 16912449608) (lf 100615985488019) (lf 100615985488019)) (lf 105565801365676) (lf 8302034753247350751392) (lf 3326231)) (node (lf 1335331) (lf 9445602263833815416992) (lf 68727060930637) (lf 3457383)) (node (lf 10994736874783114616866) (lf 62128917192777) (lf 1007699) (lf 15436144742))) (node (node (node (lf 84122371432581) (lf 117660227125306) (lf 84122371432581) (lf 84122371432581)) (lf 12550856883) (lf 8389402717) (lf 141304358887647)) (node (node (lf 1270064576834289691) (lf 17046683727) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 69823216705567) (lf 130307497435301) (lf 3375413)) (node (lf 3020202019) (lf 1026932878448541828) (lf 139104396091565) (lf 3506553)) (node (lf 11068262641749675245580) (lf 14698602707) (lf 1126035161941164210) (lf 1695896))) (node (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 53332690001951) (lf 141304224686305)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 1108012517094375590) (lf 3350935)) (node (lf 30239724216359) (lf 1794243) (lf 69826438324327) (lf 3506559)) (node (lf 4228243499) (lf 103367511432038939215151174) (lf 16577650871) (lf 11274936360))) (node (node (node (lf 14027202705) (lf 15435874371) (lf 14027202705) (lf 14027202705)) (lf 11585104749883086422042) (lf 53332690051161) (lf 3326211)) (node (lf 1318945) (lf 106115691421873) (lf 7449976939) (lf 3359063)) (node (lf 26940786663461) (lf 15906611405) (lf 62129856946225) (lf 1105987)) (node (lf 35737416622121) (lf 6510288983) (lf 17114816747) (lf 11543371820)))) (node (node (node (node (lf 13221568645) (lf 125356540198966) (lf 13221568645) (lf 13221568645)) (lf 132503030833297) (lf 14967070931) (lf 1153060609606910140)) (node (node (lf 88520954929289) (lf 14362001487) (lf 88520954929289) (lf 88520954929289)) (lf 1564735) (lf 9445746396616225063072) (lf 3178789)) (node (lf 2886000675) (lf 680003) (lf 68726792233005) (lf 3260783)) (node (lf 102816082649251) (lf 132506252353741) (lf 679987) (lf 16912539772))) (node (node (node (lf 684626317392527492) (lf 131953878499386) (lf 684626317392527492) (lf 684626317392527492)) (lf 12550824083) (lf 139103053766869) (lf 9445881521099734106334)) (node (node (lf 120409073868947) (lf 15302557796) (lf 120409073868947) (lf 120409073868947)) (lf 96114251522628260181950494) (lf 125909249589412) (lf 3506485)) (node (lf 6778363941) (lf 963883583311200390) (lf 130307497500845) (lf 3375485)) (node (lf 103915728511141) (lf 121510599237843) (lf 974935) (lf 15302066276))) (node (node (node (lf 1187857) (lf 589891) (lf 1187857) (lf 1187857)) (lf 9076626847213796245654) (lf 123710025195735) (lf 1157564759124345056)) (node (node (lf 6375858207) (lf 126459138850916) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 925799) (lf 3506497)) (node (lf 100616656707747) (lf 1679437) (lf 140203907735787) (lf 11274616839)) (node (lf 11879702699) (lf 122610110881991) (lf 2056315) (lf 123156577386536))) (node (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 103916399583387) (lf 12986944728738600452128) (lf 3547567)) (node (lf 6509830161) (lf 141300197744817) (lf 16040960235) (lf 3211615)) (node (lf 97318121824421) (lf 663631) (lf 132507192107217) (lf 1695751)) (node (lf 62126769446957) (lf 123709622509781) (lf 16846119099) (lf 123156845821996))))) (node (node (node (node (node (lf 1106053) (lf 139649520484396) (lf 1106053) (lf 1106053)) (lf 97318524526761) (lf 1794139) (lf 1711436586065690716)) (node (node (lf 1252047977422446598) (lf 1695816) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 9224227824150619963546) (lf 141302345490649) (lf 3244303)) (node (lf 123708011454623) (lf 106115288670369) (lf 16040943787) (lf 3375457)) (node (lf 6789194545579406164104) (lf 1695943) (lf 1085498367919390896) (lf 14362001415))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 7084346957107568115856) (lf 9224371956933029675162) (lf 14093884496544902529118)) (node (node (lf 972865490711134344) (lf 15302516836) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356211759) (lf 15772475619) (lf 3195179)) (node (lf 12013854883) (lf 1859779) (lf 139104127639781) (lf 3359091)) (node (lf 1053944579064430763) (lf 1008921229322190992) (lf 2023603) (lf 12215058486))) (node (node (node (lf 112161729912964) (lf 12885491776) (lf 112161729912964) (lf 112161729912964)) (lf 34638307680279) (lf 1008927827197329612) (lf 9408965512754617893054)) (node (node (lf 6241394715) (lf 123159664394326) (lf 6241394715) (lf 6241394715)) (lf 106115691372719) (lf 61029808136231) (lf 3522871)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 3506557)) (node (lf 8707709974640019669132) (lf 120960776315090) (lf 7986798647) (lf 94569274638376))) (node (node (node (lf 5436219409) (lf 1736899) (lf 5436219409) (lf 5436219409)) (lf 101717107875993) (lf 140202833862815) (lf 3162371)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 827465) (lf 3195211)) (node (lf 127005338427555) (lf 7315628109) (lf 140203773452463) (lf 12214919222)) (node (lf 12819226795) (lf 8191327264458147414166) (lf 8523833451) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 132503030849705) (lf 6376087635) (lf 141304224768189)) (node (node (lf 100615985504407) (lf 15301640264) (lf 100615985504407) (lf 100615985504407)) (lf 139101174472891) (lf 141302345474257) (lf 3211543)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 68727060930667) (lf 3514795)) (node (lf 828759099802173576) (lf 53331750395977) (lf 1007735) (lf 15301640199))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 483379) (lf 8389369947) (lf 14093884494345342271550)) (node (node (lf 972878685320454280) (lf 16107823216) (lf 972878685320454280) (lf 972878685320454280)) (lf 69823350956063) (lf 7315693605) (lf 3178801)) (node (lf 8338730055520019054755) (lf 125907840311429) (lf 132507057823949) (lf 3408249)) (node (lf 59926403964965) (lf 14430150867) (lf 1859795) (lf 1597592))) (node (node (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (lf 11437512780695877238806) (lf 53332690034775) (lf 141304358904033)) (node (node (lf 1279072873855795212) (lf 138552827412566) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 140200686117023) (lf 1108016365720846534) (lf 3522875)) (node (lf 774711505958748292) (lf 1925325) (lf 69826572574827) (lf 3408255)) (node (lf 3288719399) (lf 1761367) (lf 17114783927) (lf 11274838056))) (node (node (node (lf 14026940553) (lf 15033983072) (lf 14026940553) (lf 14026940553)) (lf 1531963) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 1441187619047604256) (lf 7583899689) (lf 3342667)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 9372022478413690945710) (lf 12886007872)) (node (lf 16040583343) (lf 9076798001593970114710) (lf 16980599019) (lf 11543273516)))) (node (node (node (node (lf 1597603) (lf 14228570166) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 14832853203) (lf 141304224522429)) (node (node (lf 118209782145171) (lf 17046683720) (lf 118209782145171) (lf 118209782145171)) (lf 138551351550138) (lf 9445746397716005191840) (lf 3244315)) (node (lf 2617548835) (lf 1597507) (lf 68727060930605) (lf 3244397)) (node (lf 102816082665643) (lf 53331750363153) (lf 1007667) (lf 16107044871))) (node (node (node (lf 92918464454789) (lf 123157785346106) (lf 92918464454789) (lf 92918464454789)) (lf 12282388643) (lf 8389369933) (lf 141304358756543)) (node (node (lf 102815008776339) (lf 17047347326) (lf 102815008776339) (lf 102815008776339)) (lf 69823216672815) (lf 129757741859012) (lf 3391797)) (node (lf 6778298403) (lf 1630279) (lf 132507057627309) (lf 3539321)) (node (lf 11068532859376786243596) (lf 14430134419) (lf 2023543) (lf 1736856))) (node (node (node (lf 1695903) (lf 131954281152576) (lf 1695903) (lf 1695903)) (lf 7010591510958326464662) (lf 69825498701855) (lf 141304224686273)) (node (node (lf 6375596059) (lf 131956428636256) (lf 6375596059) (lf 6375596059)) (lf 140200551866543) (lf 1108016365720617126) (lf 3375425)) (node (lf 56628540153895) (lf 1925315) (lf 69826438291503) (lf 3539327)) (node (lf 7449468971) (lf 103367511432038939215151126) (lf 1144050110474928310) (lf 13892911144))) (node (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105016045559979) (lf 53332690018385) (lf 3350935)) (node (lf 4362346527) (lf 106115691421857) (lf 8255283307) (lf 3490135)) (node (lf 2751782949) (lf 14832738445) (lf 7584210993) (lf 1597575)) (node (lf 62126769446959) (lf 5973401673) (lf 17114816731) (lf 13892943916)))) (node (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 16846151899) (lf 1153060609606779068)) (node (node (lf 119307817394327) (lf 14362992726) (lf 119307817394327) (lf 119307817394327)) (lf 35738356244535) (lf 1859683) (lf 3227943)) (node (lf 11208532131) (lf 811075) (lf 110016382146554406048989228) (lf 3285391)) (node (lf 129205167055019) (lf 123709085556881) (lf 13651140118577370775602) (lf 17046683655))) (node (node (node (lf 756683911430455428) (lf 138550948364346) (lf 756683911430455428) (lf 756683911430455428)) (lf 837769598262853778) (lf 123709890928845) (lf 9445881521099734106302)) (node (node (lf 102265185853586) (lf 15436775526) (lf 102265185853586) (lf 102265185853586)) (lf 106115691405495) (lf 1062975421309026468) (lf 3522869)) (node (lf 10773348923201055662114) (lf 1035941177349128326) (lf 139104127393965) (lf 3391869)) (node (lf 6936768500368374268044) (lf 119311307530437) (lf 974903) (lf 15436284006))) (node (node (node (lf 2214731785) (lf 1597512) (lf 2214731785) (lf 2214731785)) (lf 9076653869361651826838) (lf 140202833862875) (lf 1157564759124345024)) (node (node (lf 10805829787) (lf 131956697071716) (lf 10805829787) (lf 10805829787)) (lf 7084410014100092207262) (lf 7584145481) (lf 3522881)) (node (lf 127004935774371) (lf 6241787981) (lf 140203907735783) (lf 11275395112)) (node (lf 11879702695) (lf 122610110881943) (lf 8523849851) (lf 125355600674856))) (node (node (node (lf 945853788618670227) (lf 16913031292) (lf 945853788618670227) (lf 945853788618670227)) (lf 138001394393259) (lf 12986944728738332016672) (lf 3383707)) (node (lf 6510092321) (lf 141300197744801) (lf 16846266603) (lf 3277151)) (node (lf 101716168335525) (lf 647239) (lf 132507191877809) (lf 1105999)) (node (lf 35737416572945) (lf 119311441764505) (lf 2072701) (lf 125355869110316))))) (node (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (lf 106114751783085) (lf 6376104027) (lf 208915598770268)) (node (node (lf 87421443301523) (lf 1736776) (lf 87421443301523) (lf 87421443301523)) (lf 9224218816401005428890) (lf 123710025179297) (lf 3260687)) (node (lf 106113677861009) (lf 141300197695649) (lf 15772442795) (lf 3408225)) (node (lf 828759099802173604) (lf 1827023) (lf 9445818464107209818288) (lf 14362402902))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 8855301943827497320592) (lf 1810525) (lf 14093884496544902529086)) (node (node (lf 972878685320454294) (lf 15435874383) (lf 972878685320454294) (lf 972878685320454294)) (lf 35738356211743) (lf 15504007331) (lf 3309867)) (node (lf 15235080355) (lf 1613893) (lf 130307900350637) (lf 3424627)) (node (lf 1053944579064422562) (lf 1080978823360118928) (lf 2056419) (lf 12483493946))) (node (node (node (lf 9961593105864873607174) (lf 12885549120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638307581975) (lf 1135030266232520908) (lf 141304359002353)) (node (node (lf 761883) (lf 125358687682646) (lf 761883) (lf 761883)) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3359035)) (node (lf 125905692598437) (lf 1695949) (lf 9298226494919463764140) (lf 3539325)) (node (lf 8707709976289488437388) (lf 118761551708356) (lf 7986667575) (lf 100066832859176))) (node (node (node (lf 9731940489) (lf 14362001475) (lf 9731940489) (lf 9731940489)) (lf 106115288604825) (lf 140202699612375) (lf 3195139)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 35738356162593) (lf 827433) (lf 3244363)) (node (lf 127005875298467) (lf 14027432133) (lf 8855513644349823500462) (lf 12482723847)) (node (lf 16040452267) (lf 9076798002144061571222) (lf 8523833435) (lf 100067101294636)))) (node (node (node (node (lf 1335431) (lf 12214403126) (lf 1335431) (lf 1335431)) (lf 132504104607919) (lf 8255168603) (lf 139105067180253)) (node (node (lf 118208171548823) (lf 15435874376) (lf 118208171548823) (lf 118208171548823)) (lf 139100906021037) (lf 123709890896033) (lf 3227927)) (node (lf 864779649745617040) (lf 9445602264933595480224) (lf 68726792478821) (lf 3424613)) (node (lf 828759099802157192) (lf 62128917192781) (lf 974899) (lf 15301927012))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 417827) (lf 68725987057741) (lf 141304358985967)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 13134568224772871192612) (lf 3309873)) (node (lf 1351717) (lf 125908377182341) (lf 132507057823917) (lf 3424633)) (node (lf 26941055082509) (lf 14698586323) (lf 1859763) (lf 1245256))) (node (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (lf 135802505339063) (lf 69825498701915) (lf 141304358904001)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 1108016365720846502) (lf 3244351)) (node (lf 1026915284114751620) (lf 1794255) (lf 69826572574823) (lf 3441023)) (node (lf 4228259887) (lf 52232775720983) (lf 16577781975) (lf 13087604776))) (node (node (node (lf 11879587985) (lf 15301640259) (lf 11879587985) (lf 11879587985)) (lf 11585104751532957909034) (lf 9371950412022486253726) (lf 3285391)) (node (lf 14966841503) (lf 175926222913568) (lf 598057) (lf 3178833)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 1974385) (lf 548871)) (node (lf 1450033) (lf 1777753) (lf 16980599003) (lf 13087637548)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751766673) (lf 16846135515) (lf 139104127525053)) (node (node (lf 118209782210711) (lf 1736783) (lf 118209782210711) (lf 118209782210711)) (lf 138551150198956) (lf 9445746397716005126304) (lf 3277083)) (node (lf 2885984291) (lf 565315) (lf 68726792429645) (lf 3309933)) (node (lf 102815948431523) (lf 62128917192721) (lf 811091) (lf 16107233392))) (node (node (node (lf 92919001325701) (lf 125356808634426) (lf 92919001325701) (lf 92919001325701)) (lf 12282388627) (lf 123709890978005) (lf 140204578693311)) (node (node (lf 120407194820755) (lf 14363033686) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672799) (lf 129757741858980) (lf 3424565)) (node (lf 3020234789) (lf 56630687899719) (lf 139104127590605) (lf 3187075)) (node (lf 103915728511147) (lf 14698569875) (lf 1040503) (lf 14362542166))) (node (node (node (lf 1695919) (lf 138551351017536) (lf 1695919) (lf 1695919)) (lf 9076653869361651925158) (lf 105784551419033653416149022) (lf 141304224555201)) (node (node (lf 4228112407) (lf 138553498501216) (lf 4228112407) (lf 4228112407)) (lf 140200551866527) (lf 9076870067985174806694) (lf 3408193)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 110620845065368920025317422) (lf 1245191)) (node (lf 7449468967) (lf 103367511405016791359471638) (lf 974937) (lf 14228455464))) (node (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 105016045559963) (lf 12986944728738600517712) (lf 3416479)) (node (lf 53330676293663) (lf 141300197744829) (lf 7315742763) (lf 3277145)) (node (lf 3288670247) (lf 15906480269) (lf 7584194609) (lf 589831)) (node (lf 35737416605737) (lf 6510288969) (lf 17114816699) (lf 14228488236)))) (node (node (node (node (lf 13221798021) (lf 131953610063926) (lf 13221798021) (lf 13221798021)) (lf 132504104607913) (lf 14967070875) (lf 1139548160517701820)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 35738356244527) (lf 15504023779) (lf 3309863)) (node (lf 11476967587) (lf 1614019) (lf 132507057873125) (lf 3309935)) (node (lf 129205167022243) (lf 132505178579089) (lf 2056439) (lf 17046757502))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (lf 20669939748) (lf 139103322218709) (lf 9445881521099733975230)) (node (node (lf 119857371898002) (lf 16107864176) (lf 119857371898002) (lf 119857371898002)) (lf 106115691405487) (lf 129757741613220) (lf 3359031)) (node (lf 95119098552483) (lf 5436416071) (lf 9298240007368016167116) (lf 3416479)) (node (lf 8707709976289488486564) (lf 121510330785989) (lf 8523800679) (lf 16107372656))) (node (node (node (lf 5435957257) (lf 1695811) (lf 5435957257) (lf 5435957257)) (lf 9076653868811560468630) (lf 123710025195679) (lf 1157564759124213952)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (lf 9371810785588751483038) (lf 843849) (lf 3547567)) (node (lf 100617059377319) (lf 7315529805) (lf 132507192058031) (lf 11543085063)) (node (lf 12819243183) (lf 122609976631495) (lf 8389615723) (lf 126455112319016))) (node (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 7010609527555859234970) (lf 12986944727638820388896) (lf 3178765)) (node (lf 53330676293649) (lf 106115557171361) (lf 15906726059) (lf 3293535)) (node (lf 92919941079177) (lf 778319) (lf 141303419347153) (lf 1695879)) (node (lf 62126769446953) (lf 123709622509721) (lf 1711436586065690716) (lf 126455380754476))))) (node (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 132503030849709) (lf 6241869907) (lf 141304224768237)) (node (node (lf 100615582834835) (lf 14362001480) (lf 100615582834835) (lf 100615582834835)) (lf 9224227823600260169882) (lf 141302345490593) (lf 3293455)) (node (lf 123705863905425) (lf 7121298999747529801888) (lf 9224444023324234498218) (lf 3440993)) (node (lf 792726454291169416) (lf 1958095) (lf 1153054011731607728) (lf 15033171975))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 1466419) (lf 68725987057755) (lf 14093884496544902398014)) (node (node (lf 972878684850667656) (lf 15436734566) (lf 972878684850667656) (lf 972878684850667656)) (lf 69823350956087) (lf 8634112179769926238370) (lf 3457325)) (node (lf 12013887651) (lf 125908377247941) (lf 139104127639725) (lf 3252619)) (node (lf 1417261) (lf 1728595) (lf 2056403) (lf 12886147136))) (node (node (node (lf 1187975) (lf 13893107776) (lf 1187975) (lf 1187975)) (lf 11437512784544503578662) (lf 1135028616763703500) (lf 141304359002337)) (node (node (lf 270349) (lf 126458199326806) (lf 270349) (lf 270349)) (lf 140200686117047) (lf 127008828350631) (lf 3391803)) (node (lf 125905424130181) (lf 1679555) (lf 9298240007367613317292) (lf 3359103)) (node (lf 1433647) (lf 120960574963908) (lf 17114783975) (lf 102265856147496))) (node (node (node (lf 10805715081) (lf 14362894422) (lf 10805715081) (lf 10805715081)) (lf 105565532897448) (lf 140202699612319) (lf 3219847)) (node (node (lf 14966579355) (lf 138554572243056) (lf 14966579355) (lf 14966579355)) (lf 175926223028272) (lf 925769) (lf 3260747)) (node (lf 127005875364007) (lf 14832771277) (lf 9372026984762365821102) (lf 12483354682)) (node (lf 12819226791) (lf 9076770979996205891734) (lf 8523833403) (lf 102266124582956)))) (node (node (node (node (lf 1335443) (lf 12214460470) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 6376087579) (lf 141304224653533)) (node (node (lf 118209782161559) (lf 16107044936) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472877) (lf 9445746397716005191888) (lf 3277079)) (node (lf 1008911880453079184) (lf 9445602264933327044768) (lf 68726792478765) (lf 3457381)) (node (lf 1400875) (lf 53331750395921) (lf 1007715) (lf 15435874311))) (node (node (node (lf 1122313) (lf 14228602938) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 6510321741) (lf 141304358985951)) (node (node (lf 3959676955) (lf 16913129596) (lf 3959676955) (lf 3959676955)) (lf 69823216705583) (lf 130307497681093) (lf 3326257)) (node (lf 2751766563) (lf 954875284410613892) (lf 139104396091597) (lf 3449251)) (node (lf 59926672416805) (lf 14295916691) (lf 1728691) (lf 1245263))) (node (node (node (lf 1433735) (lf 125357211287616) (lf 1433735) (lf 1433735)) (lf 100617327796375) (lf 69825498701911) (lf 141304358772929)) (node (node (lf 2214846491) (lf 125359358771296) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 1071983720075411622) (lf 3277119)) (node (lf 1368103) (lf 1925327) (lf 69826572574767) (lf 3473791)) (node (lf 7449485359) (lf 52232641470487) (lf 16577781943) (lf 11274879016))) (node (node (node (lf 14027071633) (lf 15302418532) (lf 14027071633) (lf 14027071633)) (lf 11585104751532957909018) (lf 1843297) (lf 3293443)) (node (lf 8191210140627843104918) (lf 106115691421881) (lf 1925227) (lf 3342673)) (node (lf 1384489) (lf 13758931085) (lf 7584211053) (lf 1597447)) (node (lf 35737416622125) (lf 53332287348809) (lf 16980598971) (lf 11543314476)))) (node (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (lf 132504104607917) (lf 14832853147) (lf 1153060609606910172)) (node (node (lf 7896026205551422750854) (lf 1736911) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 138551351550124) (lf 9445746397715736690848) (lf 3522845)) (node (lf 6644080675) (lf 581699) (lf 68726792429613) (lf 3211631)) (node (lf 129205167038635) (lf 101553901283135817486237712) (lf 811059) (lf 16912449543))) (node (node (node (lf 92919001391241) (lf 126456320278586) (lf 92919001391241) (lf 92919001391241)) (lf 12550824099) (lf 139103322218715) (lf 140203773386943)) (node (node (lf 120409073901723) (lf 15034122336) (lf 120409073901723) (lf 120409073901723)) (lf 96111964126363120197550110) (lf 1062975421309026468) (lf 3473717)) (node (lf 6778331173) (lf 98531217785703672605851654) (lf 139104127590573) (lf 3219847)) (node (lf 130304007577771) (lf 8043744303020015894674) (lf 974951) (lf 15033630816))) (node (node (node (lf 927837191354318982) (lf 139650862661696) (lf 927837191354318982) (lf 927837191354318982)) (lf 9076653869361651925142) (lf 105785658223678075989245982) (lf 141303419248833)) (node (node (lf 6375596055) (lf 139653010145376) (lf 6375596055) (lf 6375596055)) (lf 140200551833775) (lf 843877) (lf 3440961)) (node (lf 96218610196643) (lf 1053962173398220994) (lf 132507192090855) (lf 1245319)) (node (lf 7449600047) (lf 103367511432038939215052822) (lf 25233899608) (lf 117659019165736))) (node (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (lf 103916399648939) (lf 12986944728738600517664) (lf 3449251)) (node (lf 4362346513) (lf 141300197744825) (lf 7449960491) (lf 3342681)) (node (lf 10920688686960707141640) (lf 1695823) (lf 141303419363565) (lf 1105992)) (node (lf 35737416605713) (lf 1549291054346977352) (lf 16846250171) (lf 117659287601196)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 14698569883) (lf 1153060608667254972)) (node (node (lf 119307817394313) (lf 15034081376) (lf 119307817394313) (lf 119307817394313)) (lf 35738356244511) (lf 15772459235) (lf 3326247)) (node (lf 12013838499) (lf 1630403) (lf 139104396091627) (lf 3342703)) (node (lf 837765199746654370) (lf 132506252353681) (lf 2023651) (lf 11275534376))) (node (node (node (lf 1207006484530069517) (lf 12885450816) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1499191) (lf 139103322218701) (lf 9445881521099197104318)) (node (node (lf 119859250970779) (lf 16913170556) (lf 119859250970779) (lf 119859250970779)) (lf 106115691405471) (lf 1892455) (lf 3408183)) (node (lf 125905424130211) (lf 876621) (lf 9298240007368016167084) (lf 3441021)) (node (lf 8707655931444491223180) (lf 121510599237829) (lf 8523800663) (lf 16912679036))) (node (node (node (lf 3288604689) (lf 1597519) (lf 3288604689) (lf 3288604689)) (lf 106115288719529) (lf 140202833862871) (lf 1157564758318907584)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 9371810785588483047582) (lf 843817) (lf 3211591)) (node (lf 127005338443943) (lf 5436448781) (lf 140203907735727) (lf 11543830572)) (node (lf 16040468655) (lf 118211661586583) (lf 8389615707) (lf 131952670539816))) (node (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (lf 9224227824150620029098) (lf 123710025212113) (lf 3162383)) (node (lf 106113677910169) (lf 141300197728441) (lf 16040943843) (lf 3318163)) (node (lf 97318121824393) (lf 909391) (lf 1153054011731837136) (lf 1736711)) (node (lf 62126769446929) (lf 123709622493337) (lf 208915598884972) (lf 131952938975276))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246c4f14a8380fa11241f2496d88921ad44b686229503140c0d04a7f828e12d253ec195025529ee2ad84cc94f3176c3134a778e6a198c00043d580fa0f5253ac5c70ab6132a539c5c7094a16c2511c5a70642186c30c8413144529c62ce8a6f8a5e185a3a0c25f0e8129b61f383e9076211aa535c373008129a62f08a6788621802375c6eb0685299649982e894c7053c12e4a618452092a52fc2570302097252ec4390845265612c825703ce265252dc5ab09a91cb62d783c48cef19dc3964a59825a060a52bc215040a015a340c6810089271e1b28588925317a445985eb10fe230449489c70b4e295a52ac5e914a9295e19383c694ab224c2f488c110fe22cc4e384e314aa0c9c46f4a558bd221fc45989c70b4a139c27188e911be14bc2594a53811201ea528c16104a9293e0498258949b16ec41046e58dca0d0a525c08f07cd29260478256948f0a6412a4a458b6e2392521c08f04c6095a520c21d0b1128fe04c8182947b14d425a46e782b20952336c3430cda1b9a51dc1e102420692493c5a5093e249c30b4a39851a065c0e14a378456254251ac49d140928ce50e8147031212d425c836d00320cba4acc10112b128c604782588b87170c0a98246945f07e428985e1053617fc516c93905cd28ae0108023049528a62c785fe8e7708a439d49c5938a18641b589c6944f242411e4a1f8872287a378c7490de1289611882bb0501288e1b884fd06ad288620b80bc8d9f041410d8265061d0ae602282b90d0a1c6c3674a1f875a0f1a50ec147065a12e250dc5b50bad286604683e4942f17a424e85610a46133431d8507096a056c0af82c1028a067a50ac5591427147c2bf4a118aae128c2654a0f88b20ec41f04a0d8116015a505c65702121262504c0f105d1281e15382e692bb25743624a05827e12d2501c6bd0e71082e10580569403147424f84b293ff156c0b084cc93fb0884106805693f70e7c24b46658e6e19924fcc281083a190a4fbc5db0bfd27d649f85fe93e71cbc39f49f189f2159c0f581e504fd271630f861b0a3e14bc4e2462b81ce107423546298c56162c31449ef8bce09b24f6c58d0b26189a4f5c8bd0ca222da4f4c55f0416161a4f3c5c1055a09224f2c5510c45278e2c9860093b3064c4ec49e1884a0f1a4efc5a50c3925d6324897493bb128425a49db8dc60d0a4ecc2cd04fd275e2e5825693ab16ec335c66b0bad274e16982d500ad2746427852910a51a4622f85c90c7919ce34883430ce61baa4cec2bd1339273e2278626939b0b4412b49cb82ba0b3412949c98b560f0a4e3c5eb138b17b41ab49c387e2175a4e0c7470e7126fe16482cb00ad26f60c5811b031926ee15d82569373057402b49b7893a12ca4dac537096926ce29484b49363063c28349af86da0dac30b49ad82c206224d5c5e90c2d26a62fa82868cd719ac17649a78bb6145c2ff49a58bc218024d1c59f09691a9e2ce8280836706cc35385fe9343055c0c3499f82b208cc12c4375837606f41ba8040933b0afc02b474182ba1d04161899b8b46096a4ccc1590466094a4cbc1dd132b037c02b47418586094a34bc20902ba062a33cc6790d2d1a9e3a087210d4d264e1048056829b06340c5811b02991c1e1d683c28cef11f433b870693230424051498f8b560f124c6c5370c31262e48386d48d471cdc35149898b5612e2431c8630029261e3c0889700ad26161d7807a8e1b1cbc3864827904e1d9c00a4983909e04244674981843a16024bfc21d0b0d1c0e3a3870292fb039c05e497b855a189a4bcc04506861a0439b86e292ef16ac1dd84b892eb17a430c4973887a0f0a49ac93905d91cee153893505cd1c2638587088e0b11dc39d873d0e09259e1d583e68db71b6c4b3862692e30cb41e346c38cf21b0a01ec03d038925be07d84768e8f1d243a3496d8e5e1d324b5c72f0e5925a624e84cc92cf19e43a9496587560f92360c72f0d81258e07284228d7719e435d496187560f824afc5090bfd25763a4873892b70ebc1e14959820e015a48bc2c7122d1c8e391859a92af087407f830e8d130114339868892ab10c423b494992921f3a4a9c12d0479254609a823c929f04e411e494d806e1eb24a5c12102d9252613287ac928f040c0858056928b08741328184922f0994165821d00ae00dc48b49438452091a4a0c137047924fe489873e927b07140e0811d034924ee17489398daa19ee39e873a8ceb1ca4395872d0cf619d433b86c50e761b5c13786010187030c1744937876a16c249ac24712671b4c35ec7490d7924c6174866b8e5a1cbc36b4669800219ac334470f8e421c3a497c22b047924b6114823c925719e436d4929887211041ab4927886e10fc1ab49258532248e07d82e892430fb41e1491f887a185a48ec265020a00dc050491b8e7619d448cc72b0bad245e0c5818d023605b248ac6d7045208f4489c6770d6924461cf821f0b0d243e1a186eb0ce300043398670921b17842ff490b8e761cf439549098e56241e39e86b2920b0114100867f0e6a1aaa481c0450d02199e33386650001240626b84e5111a05843e748ff82c2062a47ec11d03420d4e1a9801491f701fc22882a507a6166412448f98852112c23b48f791ea230c1f9888891eb0fc4479c3f5110d23c640a83f1102d23be47788d909b2236a477c4e109ae2382476c1f905cd) (q (ReplayFast.packedGroup 6 0x12d2592c5e716492ca64e78814837306e44e34b27893a26d24e7c5bf139d2c962de854d0c491b8633786e1066d2c4e0048b1288470394076842296470a3c298861e94b7296c1f54b218fe61ffc2978b1780122c5a58fc0110e352c76009801100121c9a58dc6d5120e254258cc5ab07c90e361c689788d4b13dc000c0010d4a064258bc01100261c2a58ac1f505cd2c4e0098011104d1f3600987cc8df71bec22a4b11897212d41b6832e961f17041234b0d8b8e15842654b0b919e13943ec4b0981c601d404b49658b6625945574b078b4e0f0a582c869113a1e1c4814b03873e192c24c4b0183e6142c4bc424b829e092c03e8181814606040524aff8ac2128c2834afd893218cc2484af7875a116c57b4205810e219c05089cb006e015a0b5c2bb0512098457d8307040a295c045816a95f7083c132830682d708c412982570b3a173c13f819502d52b1611c8ac500212bce579889e95f3220c1fa889e95ef17e42114af591ae0fc44664af387e2226a3dac7ad07e61ed253bc7b714bb0fd43d649db87c60f942e6833a9353127c2d8494b84620b444d44917847208dc1a8487f845a19a243dc37106da0f1a43bc5f90fda0a02439c23105a221be2fa827e8d4f168c353486b84722612433c239075e0214059807a90c718142ff842b0866177437244d3882e17e426982370509217e2d383c490b702ac05083fb012d21062d783c6901708a412444d38bf20d443f682390509133e267859f09a51fb605c83508f9b00443be47ab863a0f1a34cc01b008104ee53b86690d321b9428a813a8f030b2448b40158f2a005239ec7890e791cde3cc87368e6b1d5c39a472f8ec61cba393c76b0e4d1df63c088628e4b1e1439247218f221c8238dc78d0e351c663ce87188e231d6c388470b8ebe1c2a37fc7770dfd1dce2f68a5c86af1df41ab46fd8ef61bf2368c01f0da10c7e016831e86271dc4189476f8056252a19cc38306710cee1c1833a866f0dec18b833686af1dcc1ab401380260d5a004c00906ad00460088356802b21dc00a473d90d6005239bc87b00291cd63d580148e5f202c00a472790820052392c86700291c8643980148e3721bc00a471990fe0052388c7cd00291c2e3f680148dff216c00a46fd90be0052368c76f00290d461a88014863f0c7c00a431386260052190c32100290d1e1a38014863b0c7400a432386460052357c6d10d5d1a7e368869e86871bfc1a140458dfe0112000c6ff00011bce37f86fc8dd31c6c38c469b8e4e1a6a346c7270d191b8639386e08dbb1cdc4ed467f8e6a19fa350c6dd0d411aa636e86a88b371cbc2cd46c78e7a1b1a343c70b0de51a0e39087108b371c942cd43438dd20d0a022c687008919fe33f80448cdf1a0c02240018cde00024dcc263137128ce0048a32942f171c50b473b8b821cea47dc5c511f51b8e1bf86e2938b0c744e249f1870e27c24fcc5f913f1249e191892692af09944ab46b38b8e1aca52ec3ad14b928e62938a38942b191450a49d9846227624e5c2311395279e11789e68d2f097c34b490189c62402040c021010105560118154872f0de41cb455586fe155222bc37d08ad11561be8454866f009419b40838042020a574c2d115d10cbe18e832e8077009c01d4039804e00e21d2c38107490e8e1c083a287430e041d040978052025a4a5c1e1129505ae015816a8acb0e1c2b24169805605a20b6c02b02d911ae1c2846a876f0c841db4331863a0cc22b3c3870acd15a61c38568894f0c8c253446d870a11b2234c38508d10ce618f83388ad70e1c2b5433b863e0cea540c1e5150118ae1c2862a95e30b1c326830e95df20dc576c4dd10510a0e141804495d7020c332c0010cca1a2a574c5cb0bea190a573c4e509d2236a572c73304de1b2e36e86ca8e9309bc35886c58e921b124cbc06d132d2b8e250812a95c316942664adf8bb616d448d85fc95bb024c12b4663800204ec33187350d311c8e3a4872295b70864103805695b3065413f4ad78bee09fa1dac085076a01ea371c3430aaa1b8c39b871695ab0f942d584cc95a71d1c3944ad1806e02aa567c5d1012a095a566c415082218f20e0c37106e60702565c029004e0282564c08f07c51d9e4168766958f08c4562c5f7032e09fa561c5590c752b061b383710b092afe29684bc957717dc27c84fd157618ea092c125157b048c2d84abb8b4609fa55cc5cd12d12ade296814509792ad62b0863a87d30e141c0849687c70f8c2d083e88d0b176c300402f805e028a141c71b0d0909f614185a904f929362da8a4c956704dc3fd4ab1882a105c1404aaf8b7216ec40a4aad8a661612555c55b0b0d2aa61328310954f02241f244b7828a127425b49b984ae095404589b893e7176c4f94aa589b2139c4464aa3853215243124aa181d2015a522c5b514892a7e16282c300ad2a7609c81350fb52a6e2bf847f0c7d2a661148950952f169c31c4a95952a13b426e87dc952b1f3c26f888c95271d6c27687769327086c4c94a9185ae0b6402b4641892e0e1423180570052009c0544073806e01ca31fc6410b3a18fa547c3870702161a35ac5bb0bad1ace0af8563099916362c689510d661ad439e872f0e561cfc2eb858b0c012a3624e84ca9517176c2da8a8992361802543c49d14e92a1610e830e8ecf1d9c02b49f38d6a27cc300458d8b1a) (ReplayFast.packedGroup 6 0x30ea5b2c529136d2d8e2938b6496bf148c5b14b2396aa2d7a57fc5f115fd2c5e3298b22961b128c5864b138fe62c5a416c82d16251a661b78698867700b419d4ba1916600245d04c5181e20292627c59f1621037606e8096989b149c30c4c4b85360ba25b9cb73047929965328942989324fc3024c21814a029c033803a974322cc00980110e3121de1b283a481c70a1c0718ba0817302e411c800f000a0d5443b8c210509311e0b085cf1751311615d823104a9277e19684bb13be127c21c844100111a5e291861880731a5c0ae82090072005c0c24039809600e434b4c43982a00e40c44c418462057416682548067086c019818c987f12940ad84cc987b0cc41e34c3b8766024c1f54393872611ea61cc44f139e16441e84c3784b203a412a4c358bb6188a037c5810b0e0da403783a2867329d42ad833907b218e2619c3c507860dac1984c31805200ac12c4225830a30541124c2f82ba0b5c12a4c2d830a005c0c5414382860632373c2330dcd30ae28989f68aa716f415485530c4930a60a3818c984f109430d4c25909207e43fa46af8d5e1baa611c4250e0530860f181a0983f0e1c1c28638983b015c4df830f01c218f260dc0fd05ca09b408a81c91205271629489c50c32169425d4c198466059412c4c1784660c7a60ac18500d20622609c02d06711c1607d85db08621c12527c235149d304624e8147027e0c7c268499b920e19ec11e85930c05094e4cd825292e70eac1fc89728e931d2411e49758a6e25d25b6c5f30b922db254bc383070a0e1c2e48a9707d5303e009801100120d5c11d8b52981b177428685fe889b10a4226847687230e4423a425b84ca086c1048a9f00ae022c12d4c0b811e17441fd8966981304cc09d4c03811602925f1c5c718052f4e2158be2845b08f42c9822d13c619a42ff842b08662f4a603c1390a2e08f42c985fe980b109430f4a0d8b9e2832601c563059218ea4d6c26313593006131808b0151037605580dd014d2ffe0e6847d08ee018c06c866e8d371a6c3374bfd82c2173c131825497f7138c4144bf98266199a5fbc137027208025fac557094613325f9c45f0c9618e25f4c72b0cf62fc4399892b17e61cac33d896b0c0218142ee851917d12fce213842d17b901762ad85c70c7203b431d405b80ba016c23d4b0184261602355c2a3054a1a2433f86ab1602109c2168bd50dd608045f8c5dd0a1e17fa580c67f0d56180430285dd0bbe2c044bc851904012fbe0ff8b018a222c025f6c33507ad2fae5eb86008e07189c381847682e308a449586bb0d8605c41734be98dae1cfc5f18bdc97cf176c5334be5884e2f8e2ef860097c310b4288860497bf18042ff8363084e1b920b8c24702e208f2017c0f1005d2f7617382ed173e0a8c07e897897b707ec07e82ec97b303ac04b444b88a2112c4bc4bd7884a0f0a5e9c50d0dc9142e2858bd297ab07cc580897917a717742ff454f8a9e152c4bc47058e0a18025e8c87f166127064e089f6979f1a340404bcd85061a3c04042b9889e114415c4acf872211ea536c3e307ce29b42d780ed159d2eee5dd84b297970eac1e14bc78bc62f1a5e4c3ab07812f1e2f28978978b128c2d84bc3878a00640534bc188d62efe21c83c2871b0e541c64bbd86660f5a5ddc01d065d2ee607d8478928308a44a04bb78bda10e430d4bb5889e11d25d9c21b06212ec65838616975f14a430c89c50b4a12ca5d6c36b09792eae0a0814906a52ea624e84d0974f01f422489da974b29545b34ba3878e12c430e4ba1817a0a1a2cdc59b0e7d2e7e1528b9d81ea0ba25cdc1e703d218ea5ccc1e117312b6611b8ad8973304840d0420b843e082a5cbc229054e09224ddc23113752e5622480f109252e4e2d783c2972310ec1cc8498971f10d422d849290bf217c1b58b06941b098454f825504ae059c5064aad846608d418e421984320e745564b8d8b920ffc22f8960958717dc32582d10b962b0a5c5c9350c092e262df844f0c452e1e2ff893f04792cce2df86f10e8e0f445998622970b24fc4d24b8383d205a25c0c67b0c012dfe2248a7896fb2b4c313471781a2035c23b40cf853e033c17446a38d461c5c2aa40cf819e09ba5bdc1cf0dc52de62ac85f10c7107c60f882a905cd2dde2e784a502ca13325bac68116e704bc3334715855a18921a1c51b06861c525b8c79b10fa25e208bc1170e45275e16389d696df28ac3b04b6d876216c25b5c4a109751cde45780130012004439b4b6983fa0b9a3e6c8970f992d9e2948616963f2d8c58f4b658a6214ec5b04b638a5214d45b0c8ab002600240088014963f236c451852f0026002458f4b558a622d525afc7ff0a521fea5aec2990c75298e14c8a6296b70a8458a4b5996ae23a432888d696af191c32288d296ab14dc46d4b5386420c8c2d84b5186f20df423d4b4f8caa194c4694b4d913a19444544b4b83e20a741734b498c92194c4744b478a6e18725a2c6f908a92d0e1bf837d0c452d0618c831b0e452cfe2f382af0a9e18924efc9df09751c463e98710967b15242664b3b8542189a388c009002600443884b2585422c922a6c54d0b7a188a59cc5eb0a46187259bc98b04791f3600487cc963b211c58e4ab3826a2aca59ac3990b112cce199854909952cc615482ab0cdd2cbe2f382a1139d2cb64088013001200443974b2b893a))) (q (ReplayFast.packedGroup 6 0x14c004401180a60042511c05315890816029820493fb014c52b401380a6004a0b5c05302d527ce0298a9e932f014c4cb49d380a62a424dfc05313a526e602989be933b014c4dc499580a62b6a4bfc053132925660298a22928f014c4fe492780a6249a481c05312b122ce0298946915f014c4ce478180a61e0202bc05300ad22ae31583e4914f0ca41e4489f9822061244dc49d182228cc621489780d601c40c54883883616c242ec9f30479211e25185f718b520b659188010a5a239a408c52d16550d6e23b835b08f51fce15082e88fa708c412c47b1851a18723bcc29b05cd00f601e80ca8c0f17441188a4283ff03f40ff82ec8c0703ec176458d8226240a029c05309ce220a1f5cc6107d321fc11e43878a220e1621986048703144c2ff437788f6032423a434f81f211ea1a6c4250d090d16090816885bf031430140538f620d341c3838100a622ac2bf858305be195c3258345069e0ffc44b434f915e22cc303884703da0e041c28a8b0cd610940788490868b225c44183f311362a3426e88a685bf0d3445783870702014c4558583113e0d3c408834505be211c10e87d315f21fcc218858c85bf1fcc2dd889f03da21743bc837717d20b7a1a2c8ab00a60e041c385830afe0d341a7881103da085c10988470cba1f4c1f483450b8e20b21f4c2290b760b9c0b886d30e661af42eb897f15e50d161c28345070e30721c1c08704b10d3e1c183e9069d0e0e1c18385070e16cc2db85b9114e226c265808f07d50d3e457834f113e31c62eb872b0cf6299a1a6c8ab070e0e04029857f0ca619442c1834d113e211c0f680fb15f219aa524c5d11491317614d8922983f018c4bc46078b6a181c32588b295d307b414c82e6952f19ec5f34a8f845e31c2546c383070a173452dc3fb12c125fe1c18385070e170c1238249114e053c03e8a5a914710c454543e987060fa2303c383070a0e1c2d985b50b6e16ec2dc88b3114e204444d863f190e2a5c2d2825109a90d362d985b5183e22ca029c053069a139445143e9912e302c579434d80a614244558383069a0e1c2968b5f0fe622bc1f4884703ea181c4598c8509be204445385cf1519181e1c1860687d30e0c1f488b30c0f2a1c41643e998f60fa432b8607105b137c453460787060e1c24e84cb0b9a2bcc2a3c91b13ed0fa663d8383070e137c453849d099617344fb873f12d6175c1f68af30f6204241f4405583ea3212029c8ab00a614b4451805518f90d3e1a6834f070a0d141c385e10bb620b457488b280ab22ac02987d300aa084c547405591561f4c029852d11460d345b18c5d0a12151c30380551021181e0a78c830cae192c42388b3161e280c4fb45478e5619ec45580530a5a228c1a68b6318ba142463f872b0cf61ccc35d885d0ef20ddc325889f0bfe181460685930bbe10b411e86eb026619c2029c7d30a1222ac42e877906ee0d341a78385068a0e1c3f98547029e25fc644884700a622bc2a28c7b0c0e1ca4399872b0d7a24ac33d89f70bfe2fc430288b30bc2177c325882d113e2ba4216881117ba250c0fb86aa98f70e0c2da85b711662a1c4534607829e320c32588b313ee1ce435e8b0f1919014e455854712fe3224640834d069e2c7c32286510c0e184445980530b6a0b7e57c85d680a71ca435e88b30b6a053c029805582c231ea029c8b3108e0d3402a8053069e0d1440882df054e091c113822f04fe20b2645c1f712f1322632688b30ca622bc32b850913ee1cfc4b58c8395f2320c35a88a702c220424bfc8ab07020e1c644897f108d322645585470a120d341a78c8b11462c7c62f8a8f03da0e0c64788b3150e3222647cc85191b20440b08c8899170d3c1a284a90a8a322c4598c1f0b8e31ea645c14f09ae229c0b08a8f102207b439d4b0f84520a9c5874c1d85320a6c60e86428a8f151c644cc83114d307e2f48645183d321e2e58c1e9903320c6404c85940e24e44fb4c8389ba220a640c8ab114e320c64088a299070d3c2968b990a8d3206271888298ff27dc4594a5b8b9a296a1f5c5ab07d531f62a38c7b89ae229a502c4a1140931e60f58568988330dc620805698ef1f5427288b895072a0c313413d82b604f263ac5db139d2ca65948816966f08a459b8a0698e718641b8861a98e30ab45874bd185da0ba411e81fb17a131be2f78b390c3a14d4596486f858221ba636c365079131ae196884098d3161c1b4858098cf08ac39487330e561b1435d867b04e208f40d585fe98cb147c30f41d78c4e075c31142bd857a066c13f4ad78a3a12d2550c4fd15ad01a60138311061607740348aa0954f0ecc5534c63986e095409581e305b93186097866898bf14ac28e873694fb098412b413d846e129409e8a7c972f17045cb4b3d829e2cf262ec5330a421cda62dc1970a42155c2834c598bee13f41434c578b5612ca62aca55187310e430b42058016081205cc00b017130762fa85f10be620b22a3c383070e133a29fc53f0696151a5eac1ff17a90ce62e3833897ff307c60e45bf96a22ffa2a7c5bf18710ae61be82b8871b0dfc2a7437986f20e32225c37d08950816131820496e322c45b849959862265201cc25f0071314e2dc89c2942f192450b40b98bf202e2617c5cb185d2fce2e48bf2949717445254af7886a2bda529c3b314a52c865b18b20949f17445274c3b8ba2) (q (ReplayFast.packedGroup 6 0x2dce0fe81610b9e2dcc6098ba917a232ce44984e311bd2f462e7816116e60fb42eb87331256304c5d4826301f61fcc174829904aa08c45fd8834973b113c0b085cf139e188c14c854904aa16b42664b7387da175c399892b04c605842e7808f19d6096414c82e703da30b20fec1fd07271f24276884281f303e41c94b478bae1ccc35d87290de2164c2c88b7307a61a2c04041fd87da07f446b889d10d21e1c3ec85d70e6624ac35d81f107d62abc33582e9159b07ec5984aaf81e603dc33747f1851a2d1a370c2ab17390eee1bd86e083fb07f468383ed0776228c3f043bb87da228c62d41fd87761fc414881a71a0e0fb42eb87310e121ccc35d892b01f62d443f9866b0f8e20943b28bfb03fa2f4441a8b23025a2caa3f8c3ed051a341c2eb87330d7624ac3f887d10f961d643e180fb0cd60ba40fb81f916621f7c1f4812d159a2a723f8c7f1149b07d430143bb955e0fb42eb87290e661b1449586bb07761f8c68687c6877733c465980fb0fe613a45fd8839106a2d941dd8a4c9a1b0a844914aaf8b9e08c45574d0b86d632a2683ccf10fc52abe2f78ce5155e186c30e865f0a5234166438d04955f10e422083b9155e16c41ab80090026004419147f18eba1fac3f880fb17a213a40968137153e2c8c5954ce599e61f52657ccaf0c3533164658b2f107532ce44a88610efe20bc11585e705421fcc4978c1b98360b9a657c61d0a62197a60cc5cf183126365b2865f131932a65b28529065e00745954c7b8bde18625f9c26302c2173c26885ad04b230dc04e88fe9747075c37186229317262c4974b5b826a24bc4c58b5a959b14a459548ab846a0ecc04988ab00f52abe2f58bc4949b2d9429483bf16562e8c59c8cb29433129466242d985b216dc45d85b70b760b6440d87bb199a32a20f3c3fd08be156c3258c7b17e6244431f85a703ce286402b496589ce203242fc4e70f5918be273888685b316ec16c8a4d0f462b343e2880d195e2064273881d102616cc2ad896902b6127455785bb07f6217c317846512c932be2dd82d9194b138c406462f8ab625a40ad849d0d660fec1d58ce10e5e20446528ce485b318bc0b08caf0b66341c047826305b233aa683c62f02c2341c67e4d0989c61eb2683ca4d0b6625a43d6855b09ce1ef2317ccaf159a1e7c52685b30faa18bc682c7db1a07138c3e74d018e6624ac4914caf8b722b343eb8161149a16cc6098ba9195e231216cca4f04b216bc1198c951786293416c8c9704c61df445e8003006a23fa5e1c08f07f6302c5e1831e992b16b40b08a33192933fe27387ce99fb1eb427187b899f7110466a462f87f618ba66ac0090026335267bc3fb10912b3667b8acd19de0fec6794cf987f622da67bc5b919eb13b44434acd959a321a630c42508ed2b366308acd19e713b44424acd99de16ec2d98a4d0c5e18d6276880c8c5f0eac670849d011e302c1f28c170b6217c431786351599318652685b90b6e13a46304cef89da1eb265cc4e7112529362da85b9119a1f0452685b3197233cc3f14cb9811e1e741318161197233ba679c5b519e6139446f4cf38b6a1f042dc88cd149a023c3ce85b319da33cc3f14ced84c6058465c8cec99e716d4678c4ed112533be527825904661c62676cba9182e0962675c26302c2094a674c16104b52b361e283c3159a320255ac5f11569339e0b0825b0315339664083c499c717cc232864299c30cb41e24cdf865a052425d4cdd820a03fc02b4cdb811e26ea66cc5f308ca18e266bc1310ccd01c603883a2936b05144da4cd580221cd2669c0a50156023401b805699a30a8c0f982e689d71f2427588428e37002400880130e35333e146861891ff082c47f4ccd8676302a665c57f199301c42c04cc78be63202662c16509a1330e61889d313393306025810e997f26a464043ef916a0fbc4424cbd806202aa65dcc3113a6095412b81670116015a60dc0f5183532e601a826302c2094c12c8c2d132e028265bc035014d298e1738a6302ed32d62788b7a996717b46404cb18bd2191c31c4bf38ab62fca42fc3ab143a1cbc03b85b116da217c2f88b2c995f13844648cad8ab6133a5f9cae117e532ae2b084a309a927d628b89f4995316dc2dc88c6985b16b40b084d1185a305a653c5f1135132962f889a90a3a2bfc11c819e9947127450e8c950b613286322861a993f11046444c9d992e236c64dc4e3111d3266168823104b9325e27384e1111532560b08c171751324e0ae80569923320425c4c8f888210e45d04c17846a305a636cc6d09313236004801100261c92644c0110012004c39e4c8789da139444549e18e5619ec2d389e11349320e004814a99030cb419383570022004c18e4c7f8022004c004872098fb110429a89aa897b0c9c29c84bc98f7156c5f949cd84622732630cc13118e2a1c4644c5b89da2242620c5f51881310e00986fe988308c42d84c1d89da13a44474c0f8c8a2d9a5f4c0cd08d52ebe2af805695f300a4015825295e712740a284b895b7046c0b44ac583da0e242c44ab388822c7254fca9d15661f0a548c5ab077a12ea546c2390e79299e2d58509096920460a288108b17162c533405380a63102034c05300d1264e029899293bf014c4ef425b80a6096a4e2c053138929b60298c0e94af014c5364a4380a62eba506c0531419082e029820a8013) (ReplayFast.packedGroup 6 0x1fbc26d87fe869b23dc50d402f805e0ade3ec81d789da222206ac439156500be017874f10a21f241a681d701aa34542eb87330d76208c51b87e9045608f40968137164e213a06ac85103ae035468a41d787ea210a06ac23104d6173c3b4883f108a038411f84c7109603543f481d709ca213a0ebc28d0bde1274689898d077a1d4206ac3f10bae1cc438487330d761ca43a386f1089e0fac4a889310d9a16644f681d7056e03541e944c78b9e023c1d584c707ca0b3c5e0434d909200be017834d0fae314c39887090e6624ac39486f107e2113c3ac87d101c208fc35680fb08f611dc37082e905da018c21282a905060f0c34783a71a351ab601787d4869b00bc1a685d70d0f0fd43e7434d805e1d3c3ee87590f961f44399872b125619ec0fd87c7069a2f9c3f0434d81c203ec17487d50532131a0fdc7330d760d32017c1fb09da00bc6298886805f00bc070808f0ba213b444283ab07ca20a407d84490bce0a8436d82e883f71ccc35d892b005e03ec49182ed0dc207c415081fb10561d9441283eb0cdd0d36356892e805f1d3c070834d0462314c2eb87030d0e279447b85cf011e22ac017896707563074643852d19c22cac0a0831e93cb22fc4f2874517cd1a1e47b85cf09da08c444283ab0ea21274643434d81f6038439487330e621bc449586bb0e121a1c1a683cb089e0fc4687831716a2262a1a6c7330d7624ac07d82e905320d344f284c711321e0c432898a898f173c118808f04ba259c1d584c70ea1279635d892b112a1dfc430898a869b1aec495878f10e222944c5402f811e13b42e78885075622443f7802f0e8a0d341e14703918e1c0c45d402f8d4224ac017474f8e9e137c3ec49cb92561aec4c5c3eb03e22abc1748acd05d91a1e395867b0e661aec495868692ff03ec5a8870492df137c3ea40678ba2023c05380a500ce25fa3a7c74f09be1f22498c3f1089e16442f185e5168e0f4c372842f0e2d232e54b874a8ea317bc2d8474f89be1f543ac87cb0fa212fc07087050fae1c0e04787028e0b03ec22783f118a619ac39487330e621d1c49587090dc20ba423d835b11f22792381c5d10676259a346c06308f51a1e07d82e905da07ec5f388ad10f21e5c1f58b30805f07d409a81fd005e298a341c1fb0cdd19ce1c4847c8b2b16bc60b8a4a83e7262c3f940e181c207cc2a9c8e509ba224a2a8c21100ad153e06f8cc105b9038607081f30a9b2344262c4dd11110f5e0898b0481c303840f982eb90a202be26e8842810303ec22783350bce0a84597822b0e061d4c3a8874f085e10a449586cb0d0e1c2434182eb04de0f5c1e880f9015e1654040868b0d1e1b741418551039613121d4c147136503860f983ed01c20ea403e808f067a113c45188ca8753038468881f307da345c2008acf047e0ea419e854d0e0a238a2a6c02104c6272c11f854d0bae1ccc49586e101021a342eb87310e121ccc495872904c6153c14c899915f225bc01a80a101e22d4423d866b00c62cc21d4caef16fa175c39487330e561bc43a3892b0cf60c5c66286e113ee1a142ed8c3501020d8c2138b430aa219ca070c1f301c201f404783ed17da0cf61d4888d118e03ec2eb87290e621bc438483d7067a11ea1d4c5d70e521ccc39886f10e8e24ac38483171262343c1e983d70b220ea41bd86270c46154c07d82ab0aa219ac23d835b183d24c644380fb01f21b8417482a912612fb62278a0895df2df42eb87290de21d1c5778627054220a45f6883095df16442f383d3106127961548063178e27944bc40e19a2207cc0708acf889e345c504c8c70ddf137444346ad84560a842f387290e661b144958c1b0fe50386688826303e60fb4070878f10e222944468b7d0462175c399873112561aec38480fb01f219ac56786e105d22cc4470829905520fa412b8045025a167c35689b317ee2362070cd1103e60fb468b84010bae1ccc49580e112460a8457740e187da098c4e580e10a9b175c39486f1062e1cc43848747047e002c102886701e2015c5a8805908f60d6c19482ab055224c46878bc70d122cc42a686ef0d1a0e5c0408bec92630d6c5a88783178e1a2422686230aa21baa194c9310bad03861188263047e175c39487330e621bc44958709062e153c14c82ab0552266457c82570b4225bc01a80a101e22d4423b847b06b610941e3832d065200745048d0f1a32043c07080db0ee619ac004806309de0a0c34486eb0d1e0ea468dc08107a53466036818c9413135c462496f8f5610944b7454f84c6153c392ca090141153e3a386f104c6272c0138035006e015c16789990dfe153c3924d1787da0fec07d85d70e6624ac3f982e9105e0a64303454f866a153a3d5c3210f55324e57c8c9304a52df641b85e705422df42eb4ccf8bde333a68ac8a310a92f3e5e78b30862f0c5c18c8865089e0f42689c61d0c3614a432f4d0d8e6624ac6864d1183e62a52687c021004a0f5a492c92504ad343649182a1105d33e60f584cc97e72f4c5f881fd0dd603cc5e8c0f70d1107f60fa82ec83e7173c0fe816103e633dc5b9c8431826138c5d4884e83e707f40b085cf07da2dcc46b889d10d21e1c3c485d70e521ccc362892b0d7633e46098bf311a607cc419822b0bce0a84060c7f3018209ba0f9c26304621f4c12a809d05320ba417381ed03e6060c557812d07d1)))) (q (q (ReplayFast.packedGroup 6 0x72c2c643cf92561aec17683eb0d050aae3a5874d0cf625ac3428a1b084a2482036c2ab00da182446a884d005e205c34383d7098a23441e786b10da61ce44968a0713ee15d425581af11a6233c40887f8879f08a42ed82a70f121af43a3880b14f21c1446183cf079a1c8c2eb849b0e561a3433d85a117d51c161d588aa8d1b0a9c35e8747161e18ae59e86248c1301b40178817109a08a415582a70d0e2224315883307ae137427184e711a2233c469849d143a14a44d9881116ca28d40968291064e1cf44968a430d620e4434686c5002218244f78557136118ae0368889005e205c15587890d0e137427184e711a2233c469849d0a5226cc50e8a35025a1cf4496862b120e23dc48c43d7854e0fb41fd85d711861ca439986bd12561aec4058b0f00fe0b9c174892d0396017c1eb42ab916e01b603682ab0e0a210a38bc94f127e269a382c8550db70fd445146958e52175a347c4250d170a346574391875a2efa155c06d108601b401788070556212c1f885d70e621c2439986bb0e521d1c35e844f04521da441f88450d1e08f434582ad056a0acc41184dd01f21a0414183910cce213c098868d051a1fa2345c44f1286202c314811300fe075433380f90d010d7e293828d032e28e40de821100810aae017806d0d1e0fec1d583c30872110458e8425100e0f2c1148769107e210c1fa85d70e521ccc39886bd0d761c2411e812d05560ab4411835f13ca30ca33ec49f096918ae1d583fb047202243158a5286bf04b41d583fb0786110421c8b1d078a338400d884f147204e43f442ab9286202c089871715d501b6017806d019a0a9c3778a0907ea2242066c81f019706b4451406d80da23dc155406d8d1e03341d582ab01960a9c1fa80fb1246299436a8023120e24b408983c30872216415389230da61af45cb807d0d1e0eac1e5868700da199c013868b13b62fa404142ab9412032a066c6db019700bc3478a47101e20243b0835f102a23c4066844f18a60aac15487290e621bc438480fb0e0a032c335881b0b560e9c2d0867d067a0eec1e8467d889e0d6c40788090ec203e45e38b3286bf00bc3478a47075606b406542838d0219bc5fc83e8835b0fd440640cb81f6203c40487610bae0ca433587330e6207ec15582a90d7619e4384844d17ae00fe23e85bf00c60fa4141867f0d2a19f405880cb06be06b401f4a47805e203c40487610d1e0fb41fd85d7102a2034399873103f6113c4958709100a17bc37080cd0552291c07d8477084a344c2718818948f175c39887090e661aec40788090ec20a343f280f90d0219bc66b83e8819b175c399892b0dc21cc438487290e8e1bc440a844f101e1d84594862905ce16440e7833d179a0f4a036c2a701f6248c53286d30daa053c35e8907172e24b403e812d0226028c33381870d1601b404180cd021d282615386cc93cb127c29184b48c5718ac4ed437f86fe0df431449ad9a02286a4c6c145134525fe26785cd18251a1e34382b692771af43a38a83101524de5d386268d0f1a1c1c9493190f2176c5a047cb84fe1f2c1424925894a08dc3a848ff889e0fc423b48ab8d7a1d1c1248ba714f11bbe07d84310ddd01c6038858090cb10e46404687805e21943e282a701f61a1c1944865805e18d415380fb14ca0ba436a890702e624b2418c6bf0e96202c4a1862500fa053c2a48ad48f97039405e4783847224da3b2c51f0f991a3e424868f054e03ec194875987ea22123a7c1d5048d1c0e21c8c9e87231da442286890e3e113c41f84250872110423a8391163a0e2c2778bc70aaa2e22377c93b0d091b6e15383ed0d9b34042eb468f805e204a346cd131672169c2f68c81078d154e00d83308a9f2c6c58a454d89a2132c08d8b8289b714dc667433d80be1a32070cc33003a0f12017c02f01c2136c131885711ae03ec2a685cf02c20cf44668af518a619ac39981ed12561aec174829919d61b9c12a80870e32089c01a8a5904791536017855289b700bc683434d83f219aa095cb4b16e902060ac86e70942318c139812a805f00bc13180e101021e241a685cf02c215342a780870116136c47f88d309c2233a2a7c54f015115360b085cf0f12098c01a80370a9a021c045873d00ae1a3c373454d8b9e306412c82350e790d36040854c85d7135c4674081805e038404082eb0b9e058419e8b7281030d3404044db82c2173c60889ac869b0384017833d09b60d32347c4a519f1136e1f884da869b05842e7826301f60d34432878311321ccc0fd892b10620ba41188a4689b7113c070802f04c6173c0b08a1b0e521bc43a38b9d0b220f4c03e868e867b05842e78263011e136c527899f196e0c7a040c0810ba223dc2e8823f14361ccc398892b0e121b343c788a5118e223422780f901f60cf43708bcf05d11b362e88a1b0e521bc418b87310e121b342278d0f12fd1b362e886ee87df009c0534081810200bc13180e10676136c50486db11ee286c68082a117f50206017826301c208fc19d84db14121b6c1f7883511b222843c5886d111623dc04043ef84c60fbc36d86cd18a616bc11a82331a02338415088268db7098c11886cd889e23dc36643ef916a0fbc1188d0d18a50fbe22783ef0d9b314c19e873300fa24ac49246ad805200ac026804f15f21f4c16e468f814a153e12987d30a9d136e0478a56898f) (q (ReplayFast.packedGroup 6 0x7dc1f48b308d1717bc345497f8f6610d421d8cd512fe2dce42f87bc92ff2fd42ab897e946333bc3cf43df846228c2158c5cb184d034e158826f01a6189a1b9c3ed16e61eca12ec28b18f501b63df85b507ea0dcc23787af0f521d5403681390f72175c0fd87a50bde26b414c82a70f4608c426e87bb188e2ca412e83df1825271621c8cfa92fb194c4e24373826a1e7a149cbf10c0a10b4372427b97a60b9c17480f317a907160a282130a5a0dcc55f8581073e268c34c81bf038a140c0f2829304f609cc4be856a98cf08ac4a74ac1915e2a824fcc5cb10e60b445608c6713f11c3622d8cb08b2f145c4d387450e7e1aec386859704790abe13981e3033d074e157826d03a6189253dc5c714f5329e2f7861a985f17dc3e54bf986920d542a2402587a60f4403f802493ff172c4ff458b8daa1b5c33d896b0b16175a06ec0dd014d0fbe01483ee890f190c243863a978b0f1c6538cc70b612bc60fa8bf8894f17c45e2441b88d2106c1aa84a691670874578810b116631042d48c2e995f035c4054cab820e33740174ca3854607bc1734ca18a56162264fc4390e212d8e1468ccf0c3610e45b1467d8a4a19f256ec23515b9115e22b84789933272425a4a47982a291c0c24c95853629a449c8922979f32045e74c8b827e0612642c3710a8531b609c892c981f17a46074c6789422a02631c11f047524ce174893310152c865b18b210a3e1ffa630c3b108ca0f9262fc55b0416225c2c34c438b96015c4e985630c7531062e589d312f920fe297883e986b08a4115880498632d7c58f851f11b530b606f82da984f0b4412a49af935e14d44db49258c8a2b54492863c894f129c2d845658a0607942b24b4186ae00445a04baf81ce1074234497d8c9618f431d8463175d1db620e897c8d5f14643024201920a08043b686ae8e0b2d0c2ed88ac83ab075431242858bee0a121b7c36f0e092cd659a8bbb977612d25dfc5ed086e2efa60fc66910ff21fc098823c983712ac4fb4c09981222e260bc00b00061cd2036c5b50c420b8c0364b4596861b745a28ba297fb135c27284e3111a2ff43e74c0989c622122cbc597095930062f78c2708ed2fe60fc87de924b11246304751924a1d42142c4fd05092dce2d385eb0bda2dca3a8c75117ef08e418f4a67826219c428748ab8452170415388ab14cd2fb64fb868506c6101465a450f8a32143c3754beb873e12425f4c5f713512f3e29584b2979b17e42d84bc38bf23202315c5c10c552dfe19e8904926f1d1c35e85e7126e279a377c2a70ddd20c62ed82d90d62241c3a38b7f10612b5e24f8ad68aa7154c198836d037d1ec62f787b08fe317bc3f84bc1820230025dfc65116cd2e9e19683c896d3176c16c89cb0e8a1d4c4fb860117a618941b184f10dca0fac48986d716d22c541a14b9d893a2cac2598a1916fb007418e4b758b4e17dc2fc8b7399020f025a9ca070da61d1c312856f19092d2e14687a494cf176c3588739125a2fac4fb812d14cd2d1e26e84d711151a7e11786bd0d8a1d1c54789ef0c4a075427b893d0aaa1a7c38f425d8b9e058412e41298a0a04a42534b418012004c5a9493d845e179c49e8a8e95c305842e78ae090631704418468d83de1a32040c13f01012cbe2e78b2e967b17846334b338b9e33b2029c23100a52c6e2e58b1a959b1744566403f839a00fa418c5cd106124ee16c893a810308cc0404b2f84be339a532c2d914c905c616c817086bf0d2c1af4b298b9e328a593c3ab1785079e2e481e680a730c40294b1b84c6330a582c5cf19d12bd62e78cba95df168c6164aeb887631b2519c49d1465102e146840a8777127425c4025804a0eea56ac5e919412b3e2d18c94959b098466d4ac18b9631024bac28f12e9202e16c880a92870b644a14ab582de2a52381c43d0e052ace2e48ce2952f172466c4a838b9632624e6c5cb1399298e2e38ab494b3171c6554a198b9e2862416c4a91059295e2948c5e8aa70dbc2a9434583c20d12528c49d1369292e07b82ec91e31ca439986bd12561aec5cb82e911e224b2523c20300ad28c62e78254945b07e45168c2a9413174451849e58a62333a4d8c0110012310a49ec26d02ab04640aa48f181a20f5a461c5870b12147c2b5483f887e185a40ac2910c351da63288529124e12ca391c5cf14a118ae35e87470c562a3a382c01b065d0dce2968588838307041b98ac103ca24f218ac31b062a12b4436468f83ca15aa346cbf119151a1e5b38d0b16c9102e293819703790ca629d861c80db1ecc017c06d10ae00bc41088d7065223ac21888d70b1a102a341cbd3181118264a78517189110365cf8bf119162f72205c8b110fa1e6c2eb87290e661cac39886bd12561aec33c867b0e122e7c49689a50c02177c1eb82a301f600fc4ea4329805e01b4410885711ae22c443e879b118203ec19482a505460a6c41e85ef0d06102c4668af518a618244ea440b916221f43cd83ab0b1a0a6c15182a501f608a42eb89d50e521ccc39886bb0cf21c241e1892d084a11dc01f85bf0816103408b86688d0701b442b802f10422304194829b107a17bc15182a511ae03ec458887d0f360fb41fd85d713aa2334304c7330e621aec33c8709125a23e424d803f0d1e200a194c8d701f60ca42c6c3f51125126e09886670d0203f40fb89d487af0b9c174894300be) (ReplayFast.packedGroup 6 0x20563348aae8e1b22ec663870d03ea23442f7891f087a1eec1ff883f0a3e1c1c63f470d85c607d44688bb1034e32ec38688bb0b3a10f440a4cbb83ea23445cac651198d1c365d881a705c607d4468870d052222ec21e861e8e1b331c41b8bb10f7607d446882d90f22147c294852f18fe236421b8c6702721ac43a3870d11ca22ec2f382a103e6189c1ff8b948e1b10dc22d870d0abe15e44818494991716041098a9497631ff43dd81f511a222ec1ff843d154a2384328853117610e062f0838097db2fb42eb4b3583d615aa493c529124e2cd220dc0ff083531e62f3838682d70a3c2f7816b13b23372626ccdd02d500062f380008ad30d543e585ad0a0e31e42b4827d00a22882614c2bb046209fa5fec28f18992f6e01b8bdb046a2c6a0fac1f5198d026e66e809b0e812f6e2e582630f2200d401b872113a61b9a5d2c311061608544574b7f86160c4411088ae948b0994525492588722c823c0c2ad0d3d16fe12880a08837022c05041f599ae07d21e7c03518510e9e0ac8c8a85730eac1fd83c2853f04b442e41f591b2223414f8ab50fba07d4428821d06760b641fa82b911c614a412e8581106e15241d385e70bae1ca43a388bb0f7618945c482ad118e302c40d43a7853e2ad43ee83f50572238c29481f510a208742c0858911ca2e942ac836718fe315445d42b983ea214416c8791114610c42eb88e50f761cc413287090f010a7e0fa88510ca6193447186db11c904ae5ed812a83eb0b8c23782d903ea188467141f591ca1eec65d8a451036172c67387310e121cac33d873317fa0b8c2b688a510e21e3c30180fb12460a640e681f5106e29a414f88e3079e17a432289250c7a0a4422481a716fd07d65fe86031246073414c88bb01f632ec522881b0b96339c39887090e661aec39486f110e21e3c2fa82b90fba0fac0fa85bf0ffa10c4471828d12490ae62fa881b046209ac14c85cb08de0b643c78b1b199a098c02c8049118e273437382b900fa11dc4aa83d3084a238c1d3864516ce106c31e4ce7948a206c62988bb118e33343dd4bfd85b2339a522c2d9148a2ff4673c6d712d632ec2eb4a4585c611bc3108a4497fb2ff447249099212270a5fecbfd0c8a17a445d8b9f045215b416c88a510e21e3c49182a3053620dc5b187fd1976175c24d8a2697fb2e7c45288710f1e238c33a860301f6248c65d803f88620b642eb87330e561cc435d86790cf61c245e9803e84f71cac33d8733125609ea4f4c645135525ee2f3897a8d230b042fa864f0d211e0610e87810c9a255c367830f00ae03c433989e897db1a7c394495d8bc2176c41b82c111c91c7e188830b058a264a380c3c3078a10d464043d78e6624ac39486bd05b20a6c5cf83d68bab14b4673434184622ff446c41cf8c421754171802f08de0b9407980f70bb617541f688a50f1e257439c874714f218940e786890e021c7c2aa834108aa0fcc446495d81e6176c45288710f1e2f4c30085ff084a0d8c284868d0ffa25743a98ce70d7623646068bec99cf2e9c4ad872113bb05044ee4bed914a21c43c783e987d20d0a4aec5db14f22fb43124675914a21c43c780c282ab178414d822f0ce9030e2f0829b045e05543a28601121e1afc35e86c70da6030c137490f8bc216ec0aa87450bfe18041b1829b045e091c34d86d30d8a09bc1368409023213d4487469b853608bc2dd8247049217842ff860106c61de417481cb0aea05d402f80d1120a2f4c3464155853608bc2dd892b0d861b2c3bc82e9048e09b406781cb00be05d434d81548d4709bc4ae85fe83231a8c0c84a45948a338e01787ba99b717bc47188bb13c2336646c8cd789c622324f0c9e1106e17e42fb8cc50b4a2f3c663caa511c12786663832705b2169c2d289e10bae0fb41e083710965331e1158ab50fba0b642d28791198e12cc25a812d027e08f45be8913120e1cfc39589a50bae10941f6895a998f0b642ec85a70a1213ec2ff8c7f0e7e10544b589210bad33162fc85f718fd330e59c832d143e0022660c51d0a56002265dc3f5111923c615388f0996b14b414a490b92161812507c5570b01129e2e384a68d07181428b86010bba1a0a1d8c2d907620f845078465005d00ce0a3803298eb2bbc3914bd5876602241f34a7d858e021c53e4a4b86220c2408288ae9197041418846a595ce1f7a1b9c8cb18e904561b987ba8003074c4f7862509ee0454000438783a60ab454789ef0c4a044c352427b99a20e1c52582a504f5292e2858bd3070e25e45ea8a4a996310cc4874c7b986a08f2613c76d04f9306e1ab80130012004418e832107812f0e1c883c30b422d021eac5af074e0f5412c4937855a24da38ac5e70e290f661ec8c1296630a644a1493f927e253a4bfc5f7178522ae28986048d1717dc2d8437386e61ecc036843d0d150dce1b9806d0f5e1ea43aa87bf0bb61a2c21286010e8a272c3cf816112fd0fa6255850d0a2a0fa4372468b87da1ecc1e183ab0f6915c62ed85b50e521ccc3958747125619ec53c862505ce27dc2b88bec86e70dcc3da444d8d621ce460d823c86e71e8c1f6806d0f661d5c1d587ad09ce138c3de87b911561efc328843d06e62d9a036c7b70f521d543d78a77143607ec3d287310e121ccc33c86bb12561eb42da82e30c4203ec45189230dc219ac22687bf007e109434587a100da))) (q (q (ReplayFast.packedGroup 6 0x34001800b0e7a013402387710ef6007c11e812d021e23e413282fd06061d6c272895107d61e34385869312ea1e644aa8a690862218c22880b10a1200f2016c04d005a00a44b383e30b9211ac20882b8839f00b4015877709ba138c1f987910f1a1e142e68ba882571d8c02781f504d604ac2e5804d049a0b740e740c18542179c394873312561b1411580c0849b1d8c014802b0922094c14c81f50256172c3ce85e70ba21e141f485050aa104ae3b1800d0006002c1a0812b0499096629d8356825707d42f3834102561d8c006829f090600ac006802904a6096417d8acb182d0966014802b04a609642d482d9005a009c3ab8c0b0f0a14140508299001a000c00580f102120bcc39e861b089e308a1a0c00d0016000c3938763005600a41b9825305320b642be85d70e660d0460b457d801a000c00583ed07de1cd21b9c77709da00343b1875b04c6305a126c719058e120c57c412b8f3204ac3b5824d0ec600ac014849104a60a64163879d0f0a009c01483e901420034001800b02120dcc39e4505804e00a41f683f10a0a02a22a8c2d9004e00a42eb87290e8e02844e7850582121e22248c763001a120e1308c16825700340958c168683009c014892b0e4904ae3cc802b0ec600a416c81f5049a1e142f08027001a000c00583410e7a270c394873312561aec497812d02561d6c131818315d2094a095c22b0d8a033c3b8877b003e04aa1a0c7630f3207d417187710ef6007c1a0879d0d5a0a84131875b09ca2da21a0c047009e01343b1898707fe0d043ad826307dd0d06016802b09be13a43c88cad0f290936006800300161df41a0876283eb1d8c027804d008e1d9c0fa824c868300b40068c0b182d09360068c17005200ac3e98263152507d63b1802900560134023804f0ece2a0c00685b303ea0aec126834087d3003460b4341868200bc60b4341801a0a7c60b83ff07dd0a7e006800300161df20fac763039f2be42e781990eae098c26f875a833322ec0fa88d10332214414f8655039e1eec084843d07222c1c5758c7f0c2e147c29188ee853f2a5455288e10f7607d4468819910a2042432b8341111a073c505839f1176238c16c879102de099410e830f053225744f988af1372206c41b8c3511ca0a7c34f83f30d621134463823d11b20eac0968ad70e010d060cc885103ea234455288e10cae22ec47181cf0f7604242128435156a1f74132821d06820c3c052881b0532257403e86011406202a1a0c19910a207d446887bb0212195c10e8265061e1e4445982c5199a27cc236883e853f07d446887bb0332214408482d90f2205bc132830f053227cc4dc881b17da239210fc0e90149073e3dd81f5053e23420e2c2650516292c185821b115d06660cc8ab50fb906660e78199106e1c3447187bb0cea206c10f8bdb038a239445d82a107d1087e3dd81f511a2087c14fc3ff1175087e0cc88370e1a238c66b88d90cea206c0e787fd028a1eec0fa88d10f22087a0e2c70d19ae23640e787fd05c607d44688791154a0714470421f84c62f040c4818d03b615420e7c70d11c6066441b85e1039e23644fa8c66839f073c472870d11c6066441b822b0f7607d446887910cea206c2e588bb07fe278455288e10c9631040838b0317222e3c2128c7f0ab22d7410f41cf833220dc45d82a1039d081609c859683330b8c3868199052e331c45d8ab50fba1c3447187bb03ea23441ff8cd711b2051429689e1157e175454889a3096a10d42d68cbe826730345e9892d0d0604cc65841999176336424187fd040a331c31987bb03ea23441ff870d11c61e444f0891f12b608dc250827f050204740cc876d1206124c248857d0969081631987bb03ea23443c88425087610d46628c7f053e206c118827f033606742828903198e1c3447187bb03ea234445288710f1e2b0c47286850e8a272c3ee820506822874390429f8e1a238c0fa88d1087610d463f84250452182446c8aa511c222ac56b829f11c922ae32585590a3a2a6a319c1f511a21e4414c81cf11ca0b444df881b045218cc212843b086a31fc10fc70d11c607d4468854f0c121f7446c88ab11c2192c10f85590a3a1602455c8ed127222aa319c1f511a21eec083829907fe0b6458188e111da0cec44686d7171a25ac46383f30bad073e38688e3114a21c43c78a2d039e1b5433d89a70d0a27dc46c8b69084a142448f8a050fb9120e3dd81f511a21e44241834b0c6622ec1ff843b13f6276459a8aa511c214cc64549d9937e041c1cd8afc8c6722ec3dd81f511a20ffc21d8cdb15b2229c319491f8f7607d446883ff174e18ce4ad87208907069c38682e30f7607d44688791198a247c24189fb11760ffc31988e50cb60fa4153881b046227645638281120631fc05b843517d6015a319c1f50c6623424fdc8bb0532069c0fa88d107d218ce3258cc687d31c3447182e305b22294438878f11ca196c2ed856d039e1b4c36a8747120e19ec3128bd30d0a27dc278843307d1073e38688e310e215c450d81cf0f75120e48f870d11c60b8c3dd82d910e2112424182990c66239432d88bb0ae229e42b68a1b0ea624ac0e7c2e9039e0b9a241c91f03ea2344240848313f610641e188ba93f731fc5118197184d247e55288e10e1a0b8c0fa88d10f222a5466b81c511b120fe08389fa8e1b07d44688b950e19) (ReplayFast.packedGroup 6 0xc16085f50d4e0a0431d823703ca2a040db830d19ba1ef217fc37115622d82158c8bd10a620e414588e705b20a243ff850911521e4c43a82b10d22234c17f83d78bae0e961fa888e8563214c41c82c1074a0a2c47382d9051217d428488c9056209e43de863b11a613e408483ff190a150c1b48498874b214c41c828b11ce0b0416c85090b42061c2e488c90f7a0ac413c88d3021222f41ff84df0fbe0994367830f041221ec1d2864085ff1ccc39586bb0cf6307c43142b18c9e234c13cc9c30862242a071c85304620ac413c835501c6316213cc28b0512172c2a1834901c6252c5cc8c4504c21ef2071c5cb046217d413c83d70eda038c31e82ff13990f5e2e5823114fa1ef2158c8530f7a000c118826105622a844398b9903c231320fac61b02220f5c5a78b490c9218746188707075a236c50f84af0b62223c1f681f5107227c43de82b918261d7c27687de8ebf1374333c15b021d07d616c85d70e521d1c3de82b9119207d440e84dd02750f5e30e8c310e0e186c1d688db143e12bc2d883ed16aa2c8c16c88a90f2621d442985d70e661aec3338839125e1ef41ff88d30cbe0f5c2e5881c8ccf0b6438383ed10a6175c399892b0e521bc435e83ad11521e4c43a86670f7a0ae41ff88c911a6197c30189f903de07dc40e88fb0d011cd6395867b0bc217fc4d28b3d0812143a1a9c0030e6a0b8c1a3835106a618842da802f0efa11bc1ff870318351a3e2af82c90c7d12fe25f8b348ad312fc2b44565897e1a3a094c4bf02510f7e25f856483330f7c0cc475b941e0662253c4a703311d5e63a81988ea327fc0cc472594f60662391cc5f03311c8662181988e1b26bc0cc47018ea20662359cab9033118ae31581988d5b28440cc469f90620662349c4bf11851a1e5ce81988d0730fc0cc467995c2066233ac723033118ce62381988bab29440cc43bb877606622e9c687033115362a681988b9f32a40cc45cd983206622e3cb05033116ce57a81988b2f25a40cc457d959e06622b5caef0331158e40881988ac333ac0cc455d94c606622adca590331155e594819883cf079c0cc455195e60662293ca190331141659781988a072ccc0cc44d594660662268c89f0331133e44d8198899b211c0cc413d827a0662265cba9033113266088198896f2f8c0cc433986720662252c9b70331128e5fa8198893b2d940cc405d80ba0662248ca870331121e506819889072cac0cc445196ee06621f7caff03310fa6586819887c712fc54a43738d6606621abc4b703310d065558198867729cc0cc430594ea0662181ca3503310bf650b819882c7058c0cc416782ce06620afc15f03310b76264819882b7056c0cc416582ca066214fc55d033109662b18198849b15840cc41cf8aae06620c4c4a5033105860b08198830f171c0cc416d8b9a066209dc5cf033104ce25f876e825f12fc0b6412b89aa0662087c4cf033102c62668198809f13440cc404d89960662023c4bf11dd00f62ad8198805b128c0cc402b893a0662014c4bf0ad5009e25f833a803f12fc2e9400d86da0dc41e4400b8a3a15fa001c0b105c600f409585bb039e175c399892b0056013c0268047004e1dc43bd801f001a000c014800b11e21c644c387570bea0ffc05180f105d20a64016810f025e04cc24385a30b420a1c1e18197087a0a5a099c047000604bc1a58041025602c4005800d039e08a43ab8027005200ac027804d0b76175c39986bb130e0ffc05180f113aa07b43bd801f0ee223c438c823d025a140c27c8559037e1e541a6875e825f00ac01e812b039e02c4001800b001a16ec2eb877b003e1dc44788719008e013c02687330d76261c3ab83ff004e00a4051892b01e20ba414c802d021e2bdc11f82e307de099c0b785f50e5619ec1ab843b07920f0c64085af0b421e34143848702662a041468798821f2bdc2fa86a70502121c2d783c3087609f4281835681631dac015804f009a011c0138029130e1d5c1ff8990807b0034001800b0efa0034001800b104e04ac2dd81cf0bae1ccc495802b004e0034001802900161d5c1ff80a301e204246258726805b0134005803c80570034001800b0efa04ac0e782290b76175c39986bb047a04b40978799030e1ca43a3802d07d20fec3c2800d0006002c39e802b004e02c43af89510eb609940c440b182560034001800b051e043c41381f50e3217a4324861b18e602c2087c003021e0d2421c8a1f0fe20cc2097c12b039e08a42dd85d70e661aec11e812d030e1cac33d83e90eee0034001800b0e7a00ac2188bd30c0a0934385813b025e1d6c132820f030904ee09585bb039e175c39986bb045208f4395867b17a610c4302824d0c0217743b8877b003e13b409d424d8ee21dec00f8a66830f1ddc0c384ed0eb5061e006800300161cf40e7812b0b76175c39387330d7624ac114823d025a180c015802703da061a0fac44f12f500b6006802d182d00f605e8a210e0d00b6006800300161df40168785001a000c005873d025616ec01e879d005e113c0268047009e04ac2dd81cf0bae1ca43a3897b0ece1cc438480270052228c3cc828b07de028c07883051801043e08787b10a4e0962087c047000611045358a3906ad02c621c8bfd06ad00f60138029014603c41f7812b0b76073c2eb87310e121cac33d87330cf21aec114802d0f0a)) (q (ReplayFast.packedGroup 6 0x17642c785df11ae12b43f683610c9a1bac42682a505461a345e882ec80df1fe4037894302a213140e881d48b870f2c60941d5829e08a403882d910d2234c2e188d703aa244c11e812d0f6e251401741d58bb60b6439f874d03aa0b7a2e1c6e30a8105460378943029e08a403887f910d21f6454c85c309d20544358891311a61d1c39f82df11ae2c2c371c02b0e490b7e16c85db14f218945f8868513ee10141b186e28357176c312406f8d7a1b4c3fc807100de213411486bf120e08f4394867b05ce06bc16f860480df06ac419822900e21fe435f890712a21f6411e812d0d7a1ca433d81d111a60b7c3db806f0c9a1a1446b406f843a09940c2818d006e1904187806f03d21e7216fc42505bd1fb60c3803d0c750b7e16c85d7116e29dc15c88f6835701c43fc82290d7e241c11e867b0d8e1784136826f03560b7a3ddc02b0b610f7e1ef878981fe1a423adc5290905096e01e863880e3235445b807104b621340e884390bda234c5a78b670a81096e03888d5116e096c15b436d8bd600b40e7850684b7213412d875b191232041b68365119e13844698b4f14811d6e262875a8ef704ec0b08557075e13423adc84d058613f238fc79d0f31096e262825b11111c0e0828ad08587194c10e851f0eb5096e27384e311a612744674073806e02a2032c26502b21b9c12d82c30ee226f43ce806500d601ca352c65314dd151e16c8c7889a7062409d82330b610bae0138c0a80e322dc46a84fd09a60b8c16c87b7005e188403882ea8a7f0eb449040718ada2d6446b8529181e31f43818a150ab201c2269c8d509fa22dc2a382e305b2134c4f4853e89a7151c17182d90e0617ac29f856d16ae061c26945ab87da0e422a3c5290a8314f4467453f91ae00bc036453d89c622221f4c02d030e148c24184a5060629fc1f487d3075e1c0227ec8d303a3139c44441b183a206c2269c03d05b5130e26b818705b718ec31c8581199603b43b581dd0eda0b6a242c64105010f7e110830905861e72199c28b10210be63b8830e84430984185831104421dc217bc425162d0afe13282f90f2a0ac60458252850b08dc546425584c619d20fac08b00ad078e0b28451036f2a8c12a4199830a05ae0af805680eb209c3dd80ff0ef5006e10d8072801b038c41c80b710a6006c473816b05b223a403a85090a8e0fb40cc83ad001a2d820ccc87b07862d842a1819509a505ae4738075006223a42848015075e07d40b58b610bf22894140881d053227dc39c86bd101601f4435416b875e21ea05bc83910a6038c00d8075006217bc4f888e902d606642d580b70bde00c40db801503ea2894140881d0532078c4648a530f7907d63c483de836f135c0c4419991b62d5461884a1017200520b5c0e311d220e4429801b00ea0bfc01885ef13e205ac5aa8c31017207d400a416b8f7a02dc2f78031036e2324142881d057630a4130816b1732135c0cc42858b6a270c39986bb0452078c14c894f006217bc14087ff16422b643c441b7875606dc2d841e38b6a270c1f8844f0e521af437887471286273c314814f0b220f440ddc3330986043a0dbc4a9008e05b20d0c3ab02da16c203ac7bd00620a143f684fd09f60d543e58075123a02f660e87de806308dc11c80148037214c05e801b006102de4698b4f087a329a00dc3550036326c618401b816e0cb400e801b0a7e06ec10786a4816f23a400288e706aa30bc2d78841078a10941f68a8a806302f44298031016e09f429e81a10b5e210443d841716c1068613f85a7090902de15d81b7103900c600285ef05fe329c61480b705ee190415f82fb0f7a00c442d40b78bde09fc2d7827d05fe0f1c43d832d003a006c5b08541016e1dec0dd40bd856213f417f85ef000e001441b834906da14ec0d0805103c602f438f483789fa0bfc6618c9c85ff110421c8b608563214c15884fd0a7a08c415d82ff106d14f6196836d0a7920de473850907920fb447488318b6a151a158c2b110391c7e4208280856313f40dbc8e911ce170428489f70e7e25ac2eb83ed036e2d8429e83ad19c106de1b888a681c7142442988390582038c40e82b1036e192432788e711a616ec21886050e7e25ac1eb400380061c7a0e2c003038905ae001816a8137000c04d482780062e9240dc00316fd20460018a448ffb000c65547ed80062b023eec003126d1f4e0018b7c8f77000c525472380061c8a3d8c003148d1c8600187208d0f000c34347ab80061eaa2e3c0030b8d1e760018cdc8f33000c66941e78006079a282c0030a09140e00185028f2b000c4c9425b8006096a19cc00306711e460018bfe8f1f000c556478d80062eaa243c003090d082e001820a8f13000c3f647858006245a3bdc00313f90c76001831c8647000c191435180060d42190c0030641134e00184d2868f000c1a347778006276a3b8c00313e51dbe00189968edb000c4e9476b800626fa3b3c00313711d8e001899c8ebf000c4ca46918006251a320c003115d015e0018056895f000c47e448590f62d8429e8ab112e106de42982c10bea06dc437827d0b4608e43b6863c87bf21ec5b041b790a60b042fa81b70c7e18f41ef8186836f214c16088bd036e2aec20e8b6106e20db41e4800310a60b0407188bd036e039c25783ff090a0c2c186899304d112be42988bd036e2ebc1fd87bc836f) (ReplayFast.packedGroup 6 0x1ebc2d2832b096505ee1b5874d06d624a42f585ed0e7a0d643d787870c1a17bc2ec880f02f605bc3c0814b005e12740dc8a4282f716d4096882f04560a8449786b1122621843ea86c50e8e1b5c0a2826d04de189c31282e7081e13dc6128b7a818705ec06141d582f6075213dc17b04f520560bd8814807f05ec01f485b82f6243a34dc17b0d350a4e0bd82928a1f05ec287420182f60802141c17b0505126e0bd849a8d1b05ec346485182f62412206c17b081921360bd8bf2908f05ec5e3484582f6262a420c17b139507ee0bd81fa907f05ec557422d82f608b241bc17b17bd20ce0bd8bdc8d5705ec355482b82f625e21a1c17b068519b60bd866c8dbb05ec36e46eb82f61baa344c17b0d111a060bd8680808b05ec022467f82f619fa372c17b0dc919be0bd866e902f05ec5f7481182f6218a407c60d0ffb1374442436b86d6183467947d1873212621b5c60d06d61f52305c005001e052a1b5c7d106d6182c3fe87af0b4a08744e384b28ffb18343dbc7b711091fe63198161149e304a3ecc1610b2d1f4630685ed0bd61f321b5c7af0c1a1694259836b0c3e221401787b789ce22f23d7c60d0bda17ac29a87cc8f0f18342f685eb0f9a169451e47818faa1da627488bc8e9b1834424473d963a0044009800906a518362f585ed1902169c2d284b30c1a0f1a1efc013190508861ef822088431064441441f883e10842d8421b843625340c6473588c618fa391c1090149123e1cc843b091d1c7e1cf87668e2b172422f8b788e0b10f424785790786168431c417b82f62202381c391078611ac21e46fd887a186a351c0570d220a7c2c3468f855a24f2012c5c5004919862f086a283a7179c0e940d38bce034a32fc0490e4519761a48bce898b099426243df84c20f7a32cc2650e05006e082801a8caf170438a46558b8225ea001c25f00051946326868e8c9f012c3fe402f8ca600ba237c46f0cb1192e237865c880311bc200444588de1112221c46f0885191e237865e892f11bc33043a388de0e8a1d0c46f074111ae237846a88d311bc234406f892e01ba24ac49500dd124e249806e891f123c0374499893201ba083c10700dd042e085806e820304040374103820601ba22cc45900dd10de21b806e886b10d40374109821201ba1fcc3f900dd0ff61fe806e8917122c037448d891a01ba244c48900dd0e6e1cd806e873f0e7c037447f88fe01ba230c46100dd118e231806e88bb1174037445b88b601ba22fc45f00dd1206240806e87330e64037443b887601ba21fc43f00dd18ae325806e8b1f195c03743ff87fe01ba21ec43d00dd1506328806e8a7b191c03744fd8c9e01ba1bfc65500dd0df61b88bac86f7073c509402f8c8a194401743738516194c10e881082f7139c0bd41e7828a120a0bdc17b00de13b43e8853d11520dcc458803d0c9624440f38c13060a043c2d2815f00ba015a0f3c1e70f5d0dce1b983ed07e6226444a83ab09da1f4429e82d906f622b438285db0e9619ec34285ff084a142427188a119c20c0c4ad86fc86f705ec4b9806e86e713b43e888a902f60df41bd82d90bae1ca437887470e0a2d341b9884509fa203c5a1837f0b22179c14c83d11056226430387ae86e70b6429e84ed0fa205ec03785d70e521d1c38282c306e6138c4504373843a249c3b48bbf190105ee27687d105b211bc1fa817b0c4200bc27388a9043a175c39487310e8e1c243828b4306fe2d4432985e7053203c4186828b105505ee0bd84e7115105ee45883f509da1f4429e82d909c62284015817b0ea2203c11485d70e66120c35d895282f722c429e803d02f60fd427687d105b200ac24886e30a3a1d44609814f101e22542eb8c810e522acc35e8b3082f722c427687d10a7a225427188a1005628741b984b9094a04fc37e84e71152124401e86e314021d442958c1302fa05ec0088ab3152e2db4326878500ee1ebc61680a08a7b137444044fd854e0dfa23ecc251179112e23e847700c6112a036c38b085a11f2017c2d9005e1e9c16c802f00da1f0203ac28900e90846156862a80df222403784ed0fb1080e108820300ad13163ce815d147e1d021c3c5c1045e178422684d70f010e0e11585e105b2269442e87390d7a1b143a3838680df13f42a0806f098a158a15bc263010e273214eca3b037d0a1611a83828387065c29281c283b704ec62241d783b62b6a0e8c037031901be3db806f102e131415b81d10a7a233c609863283ab08ac51b854f12260a7436b873f121a14645f941d1811e14f44678503056d0546399872b0d7619ec60340718a3a127c5f48ad709660ebc09f87d280df131427e81d70fb205443fc806f053201c42fd802b03a2075446b803d030e1a0c45b8a1d0e7a0ebc1f688f712b62acc1e2836b088907563fc84fd03ae1f640a881d107da01c42ed81d512261cfc2ff86010a12109424184a506061f4c4ad88b683ab075c3ec84fd00de0a9c426821d0ff205440e883ed125a04b43db8265030a23dc0af871e83a301c416c81d111ae176c2eb87330e561aec33d892d0bfe04b4284848283a300ac03882d9113a21a43c384910bae1ccc35d892d025a04c433888b70e6a28744198ad709720a146098b6d190105463fc806f09fa233c03882990a2e04e4114894f09ae244c39f86d70d6e1c3c44e88690f0e2fc42ff87170c12))))) (q (q (q (ReplayFast.packedGroup 6 0x3c43ce847706b611ec2148389047a0bdc09b833f89ba224209bc8e7041a04b414f83370fc204dc09a88dd105a160a19bc20d04ca057c0c242f7889e0e541bc88471711091600f81bb054e215409482290b760fc42eb87330d760a643108245047a0bdc2b6846f0616099427487e085ef04b4473805b0fc204dc09a88dd105a120a122c01f03760a9c42a81290532136426f88e70fc2016e132805a82530fc4451801f0f7d016e10e8306808b08243ce4025805628743338350803f009400f81bb055a0a9c14c8045025a016c3e387a5104604a441c819989ce20a2094c2650ca608744ab86cf0331016e0dd82a7008a04b400f805b00c204a40bbc4e31085016e22781bb054e007c02285bb07e2175c14c80250e621c24156812d00b605dc1458373048a327424180b71179091627384e11116139c0dd8299054e007c01280450b760fc42eb812d089e1cc438483cb00b605dc1b9828b0c4217bc01585d50972120c2918885143a320460980b90f0a0d444f8866682ef1f240bb824399fe1f7a0bbc28b025a25f43368a9e8253213c4e8848280c3139c421405b87e21e9c3cf8b730516194c094821d061a04e407887a105ee11da022c1bb0b760fc42eb844f0e521bc41218a26804b007c0dd82b3056a113c1f885bb0bae1ca439886f10e8e1c2468784e909da016c33f8045004a1bb438e85911712155419f839706ed016e27685bb07e20f2c2eb87290de20c5c39887090e661a843a3801f03760a9c227833d00b601845c485910bca178c1e983d1048a0cdc0bb86df069e1b72030c5bb07e2175c39887090e521bc439986a100c10d3e1c7838d08e9018622783f100b60cf42dd81bb003e15242178177054e0d3c0308477071b10941c6442f829e09145de810e871b04b409a84e909ca2c8c24184e515ce213c58b87fa869f113c1f8834e86f3152c1c68379085e11d21d4c4f10aa9007e26f801e8503194c52142438b32090c1e941298ca60dcc52187b8803f08fc0dd82ad054e0a641f885bb0452175c39987310d761c2426c844f07e2007c3e387a5104620e4132821d0ca60c3c0788bfb08ee20d4212888c803f17bc00f87d50f921f7c145865304ba329c639851f193d007e31083cb003e113c1f8812905020ea426383730773137444743a98bde1d64424885316ce01c406a42818b5a08dc11c828110a60ea439342818516131c1b988bd001a00c40a389de8253188400f82810252131c1b983b911b5131e14587b30f7a194c12e8ca70a3e27121dcc239051617bc3108373117a003430e82ff0ad2065c4a784c685030ee442741298bde0a2c140827f0f7a04a432989590b610ee62f7875910922d8c4a787e8850317bc132828b06e609fc14088bd001a04a4584861d0b6210941dc8c5108ed06ee1f885bb0d2a113c1f885bb0d7a1bc43a389cf0c5227b42c88549048e0f440a781ba8d33163c084830e867b113c19e466d805e279206bc5db14f21894124854b01ae19b437d45258b1e26020edc25f02c2076a242c52d160102ce11c84850166015a0e1c1970512149424f81c3037a12ec10a86988edb0b645304759805e191a116c7330e561aec33d822c844b138c44941df827605842ab87d90ef615f461b83af03be082c10184c904491c8626d87f10c8e10f2365c91b1219197e0ce8c2e8b670584251432b8e0e2e820fdc43d0c2d06a641787fd03521eda0eac4e7110906a616c877f10c206a40ea88c103f61d642eb41d583aa204c19587b283ab00f40c381a905c61dfc43080c3117e17a416d85310a521d943fa88b9152e04e40ea432b8b6633920eac32b116906a6115877f10c2225445f81a9118200f406188130cbe07543fa876d08b61b2c39085f107321f320eac77f10c20752390c87111361db2365c03d00ba1fb43908299073e153c43587f510e2161232fc7d50f6616ce3a8816104c616b432f85b28353225445f85e10ada0b643bf886119e60a843ea80c3102606a431285490fb230220d4c2a10bc208ac3a9874b12561b2c33d82e70fe627bc067890d00be07240d48850912b17ec44a843f086e1a3c3b2802d1776302244dc4631135228626c88bc913f12cc1b2857e8e6b190413f46f388b6096a0e8c1d100ad1a7634882f10e691a3e21b843f0f99103e11785e70d1e09bc34e840f0de6115227ac29b045e178436986d50d8a19ec1368bd30c02136427a836309ae0d0a44ec5b514f1226e3af85849133040c0858056912b22fc604888d82f62d9a3b2c52f0ec922262218c6491070e7c0374881805221ce02583a290e314cc29087cc8edb18fc2e5876d0c722de410c85f30f9921be2e4845f0c7921ae3af820b0fea153c3ea48698416161a256c92d0d6e244c387873f145212b2431c43110b9209e14488270612042c32047d982761f62407c08d00ad1ebe1b184f106851e1e21b843f0e791d360bd85410ba511664208732823b00ac0e78ad7140214742fb8507099a182c08e87d282c71d341cf83ab19c205b4249895b1792116423087191902015c0b184a28e9b126400585b88d47107423546278b1e042c08186a28c1b2b5c64845b9887610d45d0400b839e002a12dc18704b50dae21d843516590cae2dc8909125d06e6334866e82f71e1c30689290bde0dac0dc817b027e0504424882f0faa2d6c3fa41b98bd617b4494836b0e7a) (q (ReplayFast.packedGroup 6 0x5e131823302b204fc57183a703b2082c109808b04a60b3c56b81a2800702f404080470006005c09f80650b42027407087fc802f000c0408047010e005c0d8424f88da10443b8839f093102061278003017a02040a38b46849f000c131811b137a1e5416282b0810302040d840a382121a642c788830ee1026e08480a28103021c13187410f3a0282023c00304c605f401b877104a5000e131809b01020284001809b008e098c01b817f05f10206001815d008e093a001c0470136000c13180810f2a0bc4158424f811609443678056813701142624047808e026c0ae879d04c619640fa80a48137098c15f8184808f026c13180470f2a0afc045817f0141011e023809b04c60c1c3b880370b7e060a0d2c4310c09011e1318301008e02740c6404785ee093c13182f514920c0405e8353008e100434c837f052d011e1ff82f504c6094c12782570b4226643a08301017a026c050891d006a0d3c0d28653008d069602b8867052a0a741e383310aa60d2c0d2429d80ae0cd4535834b05390d4e17a824f04c6095c2d089990e820bdc5248301017a184414b86990802063401a803700ae21ec19883c7066a0d3e26e86fe866b01ec05a844485ef0bd4180824f017a098c0c283a7031a0f3c0ae8037013a015c3b1859f189e268c25c8611063a0a5c4338cb485671044234429793ae11bc1ff88a0849f098c14b82b30306131412780a085670a5c131841b0f290a5e11a8233006a06c637f84dd017b171c1318505006e15ac24340a387fe02aa040c2630306131401b82f880b30ffc32c403f879221dc024806b0156028c4ad82b904c2025a00fc2d905c622f401f88e7003e10f402c8081045602f440e87bd07fe04dc0d888c9111e0fcc2eb84ed0e521ccc3ef86f10d760f0c583894f11b62e9c19a80148363007c45e87bd007e239c0abc43d057102f63de8059117a00fc473801f087a0ffc15c839111920bdc1ad88e916b20acc4d5408180b222f401f88e7003e10f441c85ef02ae02f40fd8b5901020bdc46482b90f79020600f803f11ce22f40ab843d01022f2c46440819072207401f88e7003e17bc45e8157017a07ec29e843d0c3a016417183c30f7a16841d782970e6606c41318c9d174e020400a429785b20d3a0abc01f06ed02f601f88e7117a02f41c88c30817b12a464e4059993a1ffc45e803f11ce007c21e817b105a07ec5ac87bd07fe04dc5d389dd06a5007e44780bd0796016439986bb193a22f401f88e709da137460987df005618cc50e881d003e24b41af88e9025a20e40c383e9019200c417f83ad178902f602c87330d7600fc4738c9d02f622f446483ab111e307426e87df005605b42ab85b1143a2074018835f1071016616c83d6807f016416c88750f2610c407d888f07ea175c2c58a890cd61cc449185e1007e1c2406c895480b31ef405e8157193a223c45e82e3087610d45b08059103a098c26e81df0a021f6202cc49f117a17ec1718059034e0a5c1c788390bee0de426e8a1d006200540d083af1192129c17b88e8871f21d43c984dd01850de6003800f0062197a0abc8bd193a223c1ff82e305b22e9c4ad8b0707860ae43d585a11192304c1f985d70e521af43788335103a08a41bc815704960e36083810100ad0de626e84ca866b168413181df02b20cd41ea41fd875e0c820d8c6a90d7624ac43a87930fbe2bc458a81fd026a0fac06381b1107d0a460d3829086ef22f41ff87bc86bf08a411e812d053616ec06488bd07220fb42eb87330f7a24ac49183fe81932d7c1dc848280b322f40648059125903260648839183a1f7c1dc8c9d0ffe21d43c981e7018620b2064cc9d09521ffc17188750f2630743ef866306be044c4748721054e2c3c4738a650d7e176c0648b8086bf04b464e87ff06ee239c41687f1051a277c1af82fe86ef1e4c43a8c9d095205bc3318113025a1ef444787ff0b760ddc0ba87390e7e1af44b5876d0bae01f426e83ed07e619f40c38551119231846404377911e1ffc28484dd03cd05d63028811084a10c433483ff02220f0c4ad8ba7064101662dd89070e56175c1d289070e5616ec2eb83ed06b6232435887470d7a1ffc02c82a7172e2c3c03e8c9d06e6189431485db0892239c416817486e7053c2a484c10d6505d64648c1d0fbe05144da89a31631016602c89070e5616ec2eb835b11920fb45e588bc80b3244c39f87ff084a01645ac88e70c0a142405e8c9d0772079a02cc42506b62324474845f0b92244c39f86d70d621af43ff88750f260dcc473869b0c0220e42ec886f05321dac405894305ce0ba402c817503960344428437391d2295421f84370c722d8412684ff09be011c4da87de85ef0a9c114887501f216ec45e835b18da08f446d812d111e0fcc26e85d709061ccc2b888e7087a0bda1adc5bb120e1cac1a7c5d707e6223a17bc2a70f7a08a443a87930bf603e449586bb05660bdc4168c0907fe1c1a17bc23d05ce0ba409881ef10290ace6188c6d164109161cf8640826f0ffc21e895a82530a9c2b840f987e2228c11f82290b760fc42eb87290d7a2dbc39887090e661aec00f893103760acc15a82ad054e113c42a883b02520914144823d100204c4334866f01f22242094c01f03760a9c42a8129047e08a42dd83f10bae1ca435e8b6f0e621c2439986bb12621d1c15982b5089e) (ReplayFast.packedGroup 6 0x4ba0a1c4fd02860e9c31e43dd8afa19d20dbc7d9027605842be81b6870b0b9c0fb8bf10d122f4c28783850dd50bb617482ed054a1a321ebc5bb07e2314c15887330e5624ac33d83d59946103421686ae87a705ec2e943d18ff2058426743c7842e04621dbc4410d490ebe1448118874f118c3ca439788622ee21cac0ff01d602921bccccf02310dde21880fb171507760ee863a862318bc46441e184ca0c443ce82c904120c220cfca81033e0784058435f851e0462188c30b06220b2c3ca42f987560be21adc00303b60d6626e87ac8677000c3e042db83f617ac2f6873d14a903f61fc896081eb03d407e868080bb01740c3803d0b021a4416d42f987f21f72149cc1f052503561c6849880c301840bd80d505f2185a06ac0610c260352030c4a900c2274206ac17b0c2e0354220884303f602bc19d84e710a50cee1bd81cf060f33241d142f9805e0184429429d8456179c2da82ad15ca175a14bcad31711095e2f58696838b057c0c14045808a071208cc1190fe904861d783ab012d039e20e80e708d104663f7833b0242200c14e880104ae0d7c3ff81190fde0be414b87e50b761094544411982321fa432685d90bc20d6c3f642b18bbe109c544429d8fde048440181190fd2138c27684e709ba1fec3e187ff05fa0a72090c1190fd2048440087ef09c613b427384dd0ff61f0c3ff817b0ca60cd41618439056104863f782f902422a2a17bc3ab04f705b449d41198fde0c1c08c87a083230eac1fc83c282331fd40c883770232200414b87e50b761fac3ae87ef05f20bdc2eb842508762a2c589880304f61ffc31587151826137424841918fea06443fa87ef06760a5c3f28119100216ec2eb872b0cf61ccc49587eb0eba10945cf860515120d6427985df0ffe205c288883286b315b421282970fca046440085bb0bae1cac33d837709521fac3028a8909e6177c1a1835908890dde3fa83790e621c24395867b06ee0d7c20184a9023220043f587ef05f20cec21286010c0a177407d806d06850de61bb82970fca16ec2eb83f50fdd0dde3fa843506ed0b1626c848284a70a8c3a74249854a092208cc7f502320d7c01787fe8243109419d411986be0464590843906ed046614b87e50242200c15381190fce17bc2dd81fb12461b5c4b585d703230be43f741218ffe04643f385ef0c42094c0c889e918aa0ac412b81208323094c30a837682330d7c12b875d0fd60a5c3f28379071e200414d822f0b761b4c35e8247029e1b5c4b587470d8a0b8c3ff8119100617a4322803d04b60e54590845b152e0b1208cc22f0cae074c4f784f7023206421cac5e90c8a1b8c01e84c30ff50e3e36986bd0daa19ec2f0885b09ea17fa1bcc2970fca0de440087eb0eba095c0614379852e1f9462e8379087a1fd21bcc7f506ef0cec3f7435f89ce1fba1adc2c10fcd0d4e25082370b610cee3d082f786760bda0cec19d0f9500fe01f8498869f0ffc1c8433b86760cd4183433b860e200415c8c1305f21374248880311460ffc1e183c90e0e168419386ad16250cd6017888c860f138c3fd42f985f20fcc3fb82b90f410be617c83f30fee0fd421d8435162613b427384e309ba1f0c3ff87fb02da00ac0e784a30c1a1474180c1790b010be61fa8301087610d417c8b1286030fcc3fb83ed09da139c27184dd0f861ffc3fd816d005628744ad870b0d0615dc18142f987e61fdc1d587a107ea0fb4240848b0eee023427684e709c61f0c3ff87fb041614742c184dd039d0bde27387fe85d717742ef86e4859f05ec30d42cd82f61eea081c58f06160c240818690858b270c3fb42bf86fe1bf215bc64d0ca2226424a42b196422c4c2208616852f1fbc276829680e316841d68c5700e2320214ec803005e14a463e8c551625014e131813b02c20a1402984c918290a5e3e187a101b60f2c14b80bd0ff50a5e27187ee845b12ac116425789ba1fba129c5e90ffe191456a89250c3106c6016868a8347312449641218c2a17ac1aa81870aba09341f7863901da0abc093800f067604842ad83dd056610f41db417d87fe1c8a0a1c4fd02850576017888d0d2611041d141598b1e050e44c830e81e300b428340e588b610dc24a40e1820e2b4206dc06707da02a4072829901c20b64366406781b6098c03380db011e098c65b85948153039406d808f04c60ff40788595141205740b080a900ae03b40138ac8815300dc08380a881e3036c1fe808f04c632da072c0db011e011c2b040e181b6098c2e8808f133e000c0728727046a293c56e8161004e0382072c003011e098c01a8cf7014d0386131806707fa023c1d9807b1876039420e86a3139a02fa06dc0ad118a02f660980470c6502b6271888681030e8c2c24065806a050a023c5b70006098c26c84dd09ae223c421888b002e011c03286ff079e07b4105808b014e02841f680f10cd5019626e888509ba135c4458087046a136444780470b6e098c1758985110e029c05083ff01b6314c1058733031a062c35d812d02ba24bc02b8829056e193a023c01704c600d401b86ff046a021c58d8893008e04b40be8253053222144c280ad01ca015c16688290456179c3a44047806a005c37f8885010e08d401b8263130a011c52f8c930b3e02d43064047806e098c02380e5030a057402b4047810e08d4131820b02fe30dc07285a100f5))) (q (q (ReplayFast.packedGroup 6 0xbf438683bb12ee0ef45e140078f7a001c03b8015094201a444783f50136207416c85a90b4620e40078795011a03ac07488c901f223a431e8b490986239a00ac09b18c5003e007800700ee1284132809b0306048c11d400f800e01dc034888f07ea0b642d788bd107200d404e80151866047c26188e707220322003c4a104ca01a444783f50136207416c85af0b4622f441c80a7001e001c091811f0986239c06b8037013e01441fd83e71866009c2684051919203e415a805111d1027e250888f014e048c13285a30b5a22f43ca80ff014a0fec609809e81af09940c1879501fe0282053c09b0476128445e891d00d2223c1fa82d90b5e168c41c80050986239c05380d711920ae41fd827d07ce0f9417f8c330e06009c17e40d790720b64034888f07ea026c40e84c311ce128413285a30b5a22f41e580f9056a304c474805102fe027e26e804e80a316a42d187670c7a16bc3c8830f00a2027c15983c2814f20e416c8069111e0fd404d881d0986239c25088bd04ca16a42d180a1014e1e741fd8209119203e415a88e91736062a034c4a100d20cca04dc19d094101a641c822f117a12843de826502fa01f426388e70bc201a427e88e9055a279c35f86c70cf609bc062868480d3128445e87bd0212099404d84c711ce223c0be83ff0cb220e40b788750f2601a414a81a7041e0c3c3b388e9070e0e0c21580c50866035a263c10907fe10f41bf803e8987178463844a1803e214a199c81d033b000c3de419b8872110421e85ef0516066c0078237033a004a0cdc3fb0cb209f4320819a84fb099402880ff0f31066e1fd846b00ae01441d5877701122884353827d14b6066c004831e8327064c08c4045808a0cca23dc64903c1116606c8cae8737036c3eb8acd0f8d0e3e13687be86730e343e8429b8a5207ea10cc14f021d085e35e86c50e8e151a0e0c53b051e194c10b81c1162d057603887a6806700cc3d9403983fa08d42d8403394620a6c3d3826d04be33f40bd87ad07a2217c3de821d0ca6223410c803902ba0ce44e28033077a1e3c4d443398ca6223450089c485372dcc03887c10c8a0a6a167c39b093109b65b985410672223467e41c984da15042b681c90f460a6e10c87ac84db15042f482ce83931ef42dd852f0a3e33543d981c90e6616ac2eb41c98f7a14a43dc853102321aec63640cf845e0a6c2f0838f05d21de402f845904da033c0e4885088b31b2436286c10e721a6a19cc43d0f650b3e0fd87b28433137410c85a50ea213b43cf42518a56227a10cc5cb0fda017427187b90dc61244015852b0a3a094419c8c1318c233520f3c21902310456315845f04b501c608a8071098a1e92038c1e70f7e01c408a87b30c420b8c3ac8a1b0e6624ac4918299054e1e8c118845909421ee423d82ce88b317bc653861915422712116c51f0a5e1cf20f3c1150bb601c42da8c7080e31ea43aa84c30f7e01c408a8a1b0e5619ec4fb84590f3e08b44fb850902321ee41ac81e680e3130c3df81150eaa1ea450d87330e5624ac33d80710f460a9c0f8cca305d203cc1c2407189861efc08a8a1b0e5619ec4fb85190e6624ac3aa87a900e21e7c0f8884c80e3131c3d2823109861efc08a8a1b0e5619ec4fb850918561ef44d387b90bb616d454484250f6601c43d683c307f2304c26e8632898f0454262c0c11435130e261817b19f9130e3d9843d022a34243dc84c50f7a286c26381190fe2130a263c11514361ccc35d892b0b6a1d543d488ed069a0aa440a887f107d13162a08b66898703043d2411586b20452253c50b1055106e1d58c12859f188417186470f660b3c52e841a859f0b3c12b89c4883716d450d841b01822d2c08c44a18f8203ec2da87550f52286c335873312561aec37082e905520a843d2828d023207dc141447b81f616d4294802f066a286c33584250e6207b438486730b1111663aa87a908b111de2c484718a5a046220dc5d70e6624ac00f81f90c05103621e8c3c861b10f430e429d888227a2108c1870bd21eea06bc2ad0bb608a42dd829d04de19841f986c90d8e1b043a5862501ae1eba0b9c5eb09f218620a9cc87183a054c015814f0e4a0c3410883cb09da05cc6098893021e03e42a4829f07de210c2c788990bb616ec496896d045224b4483885d0e56109450d83ed09250fbe2ed85bb054e1032186c153005608441e584ed029e30744488c130e4a043c44981cf01f2150412042b5969203e41bf421189d213b40a9814f190e223c1088887051305b42518891005e090624e8477111908460a7815309da139427483ef112616ec108841b110d084667a84ed02e6210c10886b1125908462768153029e1eb4274888f005605b4058829f0f3a0dcc27283ef1126176c2dd81730e8e0844312862310520a6415a824108f6175c42c85bb061a0a2411e811912261cfc238430d90b216ec11e89130e7e11c408c8217061a11b42c744718bb62fc442e89f7080a11c41b18b4488f705cc513447790ca0f4a23ac58f0c4e162424a845d0d2111b61148862885f144c5c3442d8946073c0b684299826043a0a0c1410231109e009800900220c7a0d1c513034510765c2892e8837176c1538373081b1894200c1710ea50fbe276888b0dc6223a1f5c18906450fa64958a4c828b051408c43a78b0e31a41d1c3a3112e012c035812f937a) (ReplayFast.packedGroup 6 0xe340e4407d81be06442a0807d07fe041c347849480fb037c0c885e90a8204340c5868f16ce125445c876f00f904362f4854104b60644294852f013a335408681f109ae22e20f8c6fd04ea1dca086c5e903be0a4437e40df8a821dac0ef843d07fe125406f810c832317a42a085590a3e0a940c886390c7e18642cf8507135609cc0f884890b0a1a740ef41f18ab215040c8863f03e20a543b341f18a82147c2ac85e9032218e431f86190b3e141c13982a503bf06a44244191942a147c23f89e882eb02ac05083db17b1058e0438c2082031a4434c40e98d7e1af433d86d303e1030e379806c81531f3c4a0880c80db1f046838cb9118202a4080816f0772163c42b81df11d60b6403681630bae0fb411288df10fa1e6c44984dd07e6030c0158207119a20f450e83ab02da06441e2829d086a16e4240897f0c1a14740e78507154e03a20b1c22511be05bc1dc81df11d602a4036822910fa1e6c399872b0d7619ec11e812d11820ffc0ba8ad70a1216e464c410182de0a6c054816302020e34105822511be224c46083ff05f600d4180813f03fa13741e2829f0962160217dc0a902c6089446f838d0202082c44988c107fe0bec19581470e3213744ad829f091a161a195c101041623041ff830085f704fc4d0416381520bec44980a900da08a40b187330d7608f4096822511be230456b85b90fa20caa180c28f11822b5c2dc832a82c702a416c85d709c613741f988df118223340b1816d0b72128c28e8ad7039e0c020efccb302de077c14dccb90771077e0bd80a9005e077a054c16f05b202a4475822511be163465c83b90536241c48c429b866a01b4114823d118204b456b8c8e815308942fd816f00da08a416c887d0f36237c2c685d705621ccc395892b0d7619ec11e812d01520ee4460829b10ae192c1ea8ad7040e00c4238820908ee22042c0429b91be21f43cd806d0152230411482d90b1a175c39986bb047a04b40b783b90e5619ec158823f04ca08741e7818d030a00dc00a820708e20824020c133008102a62c682d90bae1cac33d85fb0ada11bc054885704ca10c430289a50a2601d441e40a98b1a01b416c85d705621ccc395892b0cf607fc6688b9f0a162f845b8406d853623ac054833b10ae33c43f1882105b221f43cd87c101b60fc462988930e661cc4495870918e203ec30189230862177403681cd08950a6e14d8cb286830a643ab429b912605ec26e8cf10fc6208446082858c66106c2ab41df8536230205ec263000604ec015816103be135414284c9162102a63e08cf10fc6208411288df01520f2c05e41f5871a02ac052803703e90cee67887e30676208217dc3ff1181048611585e1085d00ee01d8049024101f626b84e109ca0ee41cf834080e70a64160864105f6202c237807d00e50a560858882849324bc255890c80e70ffc13280728293049c14a410386fe07ea064c58f0492040a00fc3af16d6052411b897f0e6a007c06443b38a121b2a1a4c9f70bb6189444e84050f5d0a9629e81fa854711c424141c58b6a176c2a4829f0c4a0a640ac419b87d601320c9c3b30f7504161328143037a04143ce8193038a00d40cd429390e6160a00ac29317e2307c00a8836853b0a7c0af8596851f0e64650424f854a0a8c1148851127e1aaa10cc54904310926320810b103501fe03f82488147042460186910d32093c051408186920a3c040418b8c42315414e8cd4825f04bc0c543b9800e1f7a020c04101c50ad60fe8c32838317ac15a4119838204620d3c98d023101960328118833f069c0cf43a5890a0462194c32902310e1e41381188387070c08c437599be04621adc9e5023101d603a811886af069c23e420384060462199c1a707bd0bfe0d3860a85fb154408c42eb86ae046209ec13d02310ad65fe81188567133408c42af9602046214ac1a7055d0a3e0d38bf8851b1ec408c427b8cfa0462111cab7023108563f881188427136c08c42118baa0462107c40b0231082625e8118840f158c08c40b9834e02e20dfc78d023106f657d811883772c5c08c41b5834e2a020cec75f0231066e1ba8118829b069c0a64197836a04620cac2070231010e0d380428307065c08c417f834e150a0a5c1a70a8905260ca81188287083c08c4123834e052a07fc1a7044503a60d384ae81c706fc08c40d78a720462064c1bd023102de0d38294814f148408c409f8a66046204ec5310231026e29b811880d30a3408c405182920462018c2130231007e10a8118800f1ef41dc8007003e214c132805111ce00c42fa82c101360e94034409b830e13f425b814280d3001c135801f00a2239c01880e310a6000c40e822905b20ee42eb87330d7608f40968483193900c6474801f10a6000c40e8229077201a450d801f10a6000c40e8229013627dc3a286bb047a04b464e88bd0772001c0158a1d006212e204dc8bd0772001c2848c9d005628742528031911e00c44bf83f303422322034c7330e561aec33d823d13ee04b425585090906236a028c01f117a214c003835b103a011415a88c9051611ec2f7826b016e066c30e40158a32307c175400789420ccc1dc87bd10720b6403488bd111e0fd426185d711ce1ca439986bb000e23a42f382ad03762324007c3ab07f609ea003c839125e04b445e8007094217a423d8649051e046463388db0422)) (q (ReplayFast.packedGroup 6 0x204c22982a7126624b404181310cc903c60c180f081a70b8c13581df117e18843ac88bf00ba1da43ea8c0905c609ac0ef89eb0542034c3a9892b05ce07e426c821081a71f5460482e304d6077c4f582a10bce16d459d8625164a2cfc2a482110fb207e440982e7045e1b4c35e86c513ce034c20783cd0989074e315806c822f0d0c28d85df0e262a243348407022d071e2cd85fe8387117c03641bd837a222c36d8c9d021b08742c7810c837b01b40f0864d0327236c273888a82e330c430c4159860e15fa0a9c3ad07fe10d41e141078ee20bc41cf858881670af4059409388720cd203dc093075601ea048c58f094a0cb4241802b053e073c44c8c81075a10d423a839f0af6015c22e849307fe0fe4609810702761e3c343809100f7107c03d41078a9a09a42ce810702b101ce0eb829315b501561a285068017015427684df190e33cc4218073183a224405f8653093a14a41208327039e0c1c00541359862295c473407380da176c0b7805509da137c6438cf3108600ac60e80730e661cac35d867b026a04b44978829023a19744d883ad0bf208f411382290b6204ec406413592be120a088c089184101ce0368a1b00e61eb204cc51d1361015627684e5111613a417184a100aa026408884df02760f2c27682e31826224405f86ad0eb20902088ccf300da176c26f802b013204ec02a83cb0b6a13b460e8c13009a1ab42a4865d13620eb4082882905420aac312410584622f32064c5db0b6a0a5c4e1409989da203402a806d01f2026405fc4ed183a028e02e8890813301b405184e909ca13b415385b510b208a40b8854f0e8a0262051c2a7080102661a4868480ab1394276888b09d20b8c25084df013218d467a84e909da33cc015816d00da05bc02a86ef11220a2424e85290eb60c9c2a681d715b60b74149405590b200ac0b6806d02de01741fc889107de04a42a48a1b01620fdc37a86e90146015428483a90906071c56d40a3854e0a8c096869f12590266276888709be04ec27284ed013217ec445817b183a0a2424e875b023600743e9878f0325026627284ed111601b467984df09da30744488099005605bc5ad8829046204740d0865d0bf226c204cc02b00da11c415184a506ea04b43c781a112fe20a4115885d084a0ae43d6407d83f614d4291807c8033098465e80ab090e006439640738c420fb400f8c1d190e137c4068261110a01cc44383f10b1e028a039c261005604ec1d58acd011e33843bb85cd0b2a10841ca8b27017e294a00fc01f00e61f3c44287ad045203243a286bb047a04c409687390d7a1c5c44582d907da04141be8099111e0444162409986fa099410e8ad7031a06144d8824b086a0eb4208809901f21ddc44341118bf61eb442c877507da223c0bf84d906aa13e433886f7088a0fdc08483cb049610a2082c9c907922e9c4ad87ab05721c1c25a8c811826183427c866709b2223a064c7ad04ca1c5c44583ed0d0a27dc21285090a26223c10e83cf110a256c50286fe80e708a438b888b0bb605bc60e84df09d2054c54c81350d62244c42e86bd0e8e1cfc2128a8f0eda27dc5f888290a121464442802b05b221641f68ba712b6120c252811d16ea1bfc1938333046e100c0d081dd1745007e3d683ed110a007c489873f0d0a27dc2128509019201cc64384df174e256c24181410dfd03265f3810880e71eb41f68885003e244c39f86b10e8e1b1435e85fb17ce1f3c0a1826504520b640548829075e0e1c0648073037902a615689e7151e034c0e986570caa0f34260840e803f08a411e812d10b21dd400f8829070610944e480a9042e1ce2054c9f70492142425a888a803f08a411e812d10b21dd40828111015212a400f866308e23072054c23f11162d1c09e80a8820b1eb411f8229047a04b40f886ff047207f41d781c30412222c5a380a9020a099410d8640841308241e189b1086a105c07c8a53110d07c60f88ce1065a26220f8c88b193a02a410e826500c9070e0e18b47056632720eec3cd110d07260a78428832310d4383418b853e1602083c45d12c501762a0805d086e2234604805d069e09b2081c5b50cd503961ff833880bb017403680e50a82040c446843d020e1e1a081c05d00da03942a081030e7a1e1c2978c0903f6169c1e183ff04d9040e2a0834b0a3e0b6c60440e581ca040c4b780e502061d340728c770207150421e888d1a0903962a0818b087a22345a38541031610f4446821d058603942c481030732169c004840c81cb15b429780e483171d940c582c3043a15042c4874d0732037e06f871a831708742a0856d09ba135c618858911160e6408389b0821b042455441078a3e0d2c24f8bba80fb10f41ff8c1a80bb15b40c8805d0a5e01f422d80e5963e037e27189b080fb037c03e8541056e1c7c07240df832210f4347407d8bd2150403e8107021a10fc1cc8a710fa2062c06f410d821a17a408382a503221f320c5c55f03ba1612086c107086e27a2083c10709ae14bc294807d032217a42a0871b08b61c1445c41078a5e06442f4854104b6116c009800900220c8c18f830480fb064403e845b00ba14bc66a83ff0ec901762a085e900ba17a415287fc80fb150403e839f091207241ff80e50ed6077a072c63f0af226aa03ec541032201f424a80e5087e10f43e6407d80fa150431f855f01bf) (ReplayFast.packedGroup 6 0x17c40641c189c6213c3c5886d0377017c40c4175825e1424212815d06e2014c2ed85fd01321d1428e8cc10262004c0088b1d165a1b44189805e81332d1c26e809880df014c1b8805d088d014e21a80530b1e04ca029c435082610441aa812f06e21424212817500a62b7c1f68133021201bc1cf814d07e6137427184ed116a05b445c87d50eee0a744074053886a014a0cdc0b7008619041cf801a82eb10d43d9416983f60a2415e412f86e204bc28e814d02d205d4660801300220c8c26e801c82eb0dc4097851d029a074c20a84dd018505a6097851d06e200f426e814d910a10d44d8412f825e22e40e98371168e138c643803d00d605343e7412f990e04ba0a5c1c304120b12097c43506e204bc05380de825f01740e98371029613ec27c8169025e1f6a0b4c05d06e205a40a540fd8386082407e416989f213ec0e984e30f9e04be5a3814c814307ec1464097830e0af2014c1eb005204bc01b8035852a0a4c02b4005800a00d405580a107fa025a0a6c187058a0af423f80ed10d100760e9806b0186061c00e410f842e083c38d406b830e169410b820f003b109c0264009803a194c007803d030e295416280090822186a004c653001e00f40c38a55057a0a54348829300ae01ac004805d001e061c3298a55007a0af414a827304da1a44149805700d600744448bb70c32147c536406b8a5e0e742c2401d801e061c3298a55007a0af417982ef06be0a54348829300ae065c1368273058a160463485870a3e01ac536841904ea304c087818902d205340c68005003a05d450f87b2801300242138011033502d600880b50769062e106818a8313062455e41198cee175a007c653032e0b84007835b0376070408c843901bd003e3298197190e0b8402e8653048204e427187cf0f5a01140018c7b17f6203435885e701f20ab400788868483194c0cb805d11161f6c1fa82c2832f01740bd82410a521c340cb42c380ba0b641708653058609043dc8045000620d440c85e701f20ab42eb88c5001e1ca2170c8850ca60f4c27188b885bf214c02e885485bb00f408741d987560fe40e18776832f073c0ac40ff999616040cb81d901fd0b6e14d824702d10b262848513028a12d2146c2470579080e1c882c881d70f9c07582c883a304b409c828d0406057c0e842d784d20af216ac4dd00790926399872b0d7619ec12442d38c42191a168c6210c950b2e31082e08593188423540298c4200a2163c6210acd01b6321806c858b18e403642c18c7a01b215ec63b00d90ade31f806c8557118c03642a589fa01b2126c24d00d90a7e233806c85370b4c036429785aa01b214ac2cb00d90a4e164806c85130b5c036427588ca01b212cc25900d909ce160806c84db0b1c03642698abe01b212dc55900d900f601e806c84a718dc03642518c6201b2123c2d100d908ce326806c845f191403642258c9201b20c3c18700d9085e2f9806c841f17c403642098b9201b20fdc5cb00d907de2fa806c83c708cc0f141f58b820be203dc23500f5058e0028162820f0bd408341f182620f4203ec17b00f901fe2e2807e83c3098c0fa41df805609420eec3f10679075e2fc878281e317dc0784119869604620dcc04707c506de0188476826b12a409a41a788e2069a0d4c13b0b65060e28f836c82f305e40eb413380162122098c0db0b8618ca08ac45b00d902562e8809508c20f92089cc2b03f224d207ac4410651008e1a5865c80430084011876d0ec103a65158247039603d2069c13301c5002e3fe800a81a32e7c24d892c80e303ec1a6400b910a0b8c005806d181201c406880670922045460940d1910a0b8c0338c0919e61f5444283f50056002c03688610efe1b8c1038751029e204c06887290e661cac35e892b0cf6180c0fb80d3117e1aac4a140d38c8a0f4a068cc090056002c03687510d6a204a038cc09001601b4171817b0be217d42f981df0f9a18b403884970dc614ac24184a5110a0d942c1817909da1f52038c88505c6002c03685f503be18ac033c4e70941014e02e88be802f00c4032400b981201c4029862100161f54254806710c21dfc05e881304c6005c14c804707b9005e03385db05c6014c250862100161f543bf8861095202f440980d11256098c00b82e703da0f3c3be8087008e140a068c2630b6a1d4c02381b6817b176c2da82a700be1d143a98601069203a42ed85b5054e1894114894304a6130416f405f854e24ac35d86c3140e0ba4496880b1286017c06881cb022606e2029c2e300ce17ec310856d0cb606a42ed85b509d213643ea805310260a9c04185730aea27043124083854e176c2da8b5280cf0b8c45f806700ba020a033cc09017a33cc3ea80710c061b5c4b586d30e8e019c2da85d7138611cc06d88b510260a9c39d83730c51019e0338c09017b07b467987d5117e034c41785ef0c420b8c05e835700ba14a401783350b1216041b3844306aa105c098813f028e06d43c28287097e173a098c5ef13661d6c2d68565097e0a1a05ec621042608540a2820f0eb21e1a033cc09117e019c29482e3010707542504067917e33cc3ea80d3105e17bc171806700ba128426c8483025a2cdc40980bd04d9019e67987d5117e034c41785ef0b6a1884430877f05c61d641bc8617084a01c407d86030cd61b5436c83ed07e2241c384806708f2)))) (q (q (ReplayFast.packedGroup 6 0xfc00588dd0f7206f404f8c9d016e087411982730d9e255c02b826901320adc104808108d1027e00588dd04ee00fc3dc81bd05b20ebc41a81bb0985020e427803f0f1621b400588dd0106222a04cc1f705360b5a041c0fb08620b641fa84e70bae0ac454481190e521ccc39585930bba0e2c35d867b047a005408b860480ff1b6c445403f84ee222c01f807f0016237416c886d0f161ee406d826307e6286c54587290e661cac219842b0e8e1aec33d89f7193a020c5f88c1f0dc9020e2b680310f5e06ac26e8340807f1ee400588dd103201fc45c8083007e327413b821d04ca06f41ff8098807f1ee440c82770016237403f808304520b64436878b037a0ebc41a82ad070600fc2c788db018a034201fc8190016237403f82770f1621b404181bd075e20d41c1842511720ffc171898304ca050c1878499092600fc1cc800581da001419883c88107002c46e886d0f16213c02f80bd01061d142ba89f680ff033c13b807f109e000c3dc407f9116033c13b800b11ba0b643dc80db07e6175c64e809f037201fa04fc277019e1ee406d82d911160fcc2eb8c9d0372027a067c819019e213c13b8c9d043a213c15282770f7222e4132898307fe0c3c32c8034819f033c0e98c9c819f222c5a388b9019e064c3dc83ff0016237416c807f007a175c1f980fe819f21b43c5800b11ba09dc0b78c9d0ada033c41a81f7111603940808b47030d040616a82bc81cb21b43c5800b11ba09dc0b7856d019e20d414d84dd01c9022e1308221020202dc04589ba821f023c0ec409f8016237401e809e81cf0874152810e81a3176c330826f0d8e1d2c2b781aa8017002c01781928017060c42781a9001606542fd800114aa1ee464b88db02e2034440c81fb052208c412380a1058200f426f87db04c6181c37380e7036a0a1a0b8cbb702e103460ca8183109e06a4436878b03ba07bc0dd82d90bae1ccc49586bb01a107760d48183109e03ec16c866b03770fd444541a980ba064a0cac195005e32720cac183109e002c2fd800114aa325c46d8b2302d2185c220871b04b60abc13b403f821222e41ff803e831f09cc15e418383262d1c00441698bda30e20aac691119504a6129849481ff23140e180ff0295043e01e858718d20e7c116410b82162eca07fc48f021d03960e981f7007a061c15980c3057a1c6c14b80fe818300f42c340a780c611241cb409f90da027c40c812902aa061c0e9883503ee0acc15e80c3052e0a6c0c1409f8f7221b43c58733013e03042b88835053208c412a821e813f1ee4395867b03a6029c2ec810f0c020e6404f84250b0a065407288b8814f074c09d80a7058a030c0b482ab03071c6c07fc1e700ad01fe3dc87330d7600f445c80ff047a2a740c183ff03a601fc40c867902d2078203fc187007a060c0e9886d0f16055441a81f7029601fc46241838e5619ec436878b0e661aec5f2801481ff1ee401e8227045608a441a881903ee0284123825503a60fa43ed40a790da1cac33d87290d8a00b40e784ef0ada0acc05388350a0e2694115890d0bc2063c1b1827108120d0a03fc72b0cf61ccc49587290d7a08a465183d700fe074c1c28299057903c60f6873301fe0004078878b10da06ec436878b0d7624ac0d488450fb503fe0f687310e12073c42781dd0492212c42a805d0306147c01780f906f6201c1c481a9048203fc60241ed83da0a0e0bb884e83db0b6400580010bae176c1f6828309c607b42168887120205b41d5880d04520a9c49d844c83db0b6414185d707da0f2c62984e30016073c609842d0d5a053c48085a1101a0f0c39d81ed02690a0e000856d0f1621b405e8819035209de64387da83bb1cac33d8277001600041d5815d0d0a0fec5eb40f18e5619ec4fb8509039e269c07881dc84ef073c1a5884f0492215402e851f005e0562124c72b0cf61ccc35d8249180e0acc411424187e22ed20dfc3bd065a1e3c65f4039893e05041ba8039037d08b60c3803d006a01ac0d8412b807a0af202ac187049a083c02a812a83e7000c62d87e0836300f411982bc8207139c44840ad806e1902000c0e104820004445886d0f160fd426288350b6a175c39982e302ba26b44208299054e1f6c40c82630462137433a400184820b8c27084a100020b8c005802f0bde057408180ad0506185c22084390e7a138c44384d7075605b40c18277036102b6116839107f602b2000c241000204e407d81f317f500062da80fb17f61fcc0f984e3054208ac36988590eea1b143a380008507186430f8bb70bd6110439e424180ba327210fc8410fb507760608bfa820703ec2da83cb07e2113c62981030e521ccc39886f112561aec38483171a1e1b8449181dd05520a0a106c92305ce01740fc83b883d704242c78053043a000c132830f14820e7c2448525006a19040f5821f059505d602e87be820f041c187413580a61604245858280a7017402980130ada04d4070c8dd01bf138c44840998d3202dc07086408027014c1b8801300de1474682406f936213b4388401386e2014c0978509084a176c2fe809915be01bc39c83ed02ea037c28e8cc11902004c00883210789037e10e83ed0bb6037c0d481c107e6138c46287b91032099417b82990d31070600f880c82eb0dc4029812f0a1210942ed85fd01321d140ba80df0352070442188590eea) (q (ReplayFast.packedGroup 6 0x20a2c1450001026e04d800083cb084400041e185d600020d3c1a70001077e1ba800083bb077c00041db842600020a0c1410001076610a800083a30bf400041c9840e00020e2c3350001070e1a98000837b0b3400041bb84ae0002030c061000105ee0bd8000836f0e9400041b58fb20002012c025000106ae3068000823b047400041a9879e00020caca010001064e2cb8000805700ac000418f894a00020c1c303000105f6386800082ef132c00041758d0e00020b8c3bb000105be0db800082c709ec0004155844600020a8cba70001053e6708000829b3204000414b98de00020a3ca57000104fe24e800082732ce4000412b8976000208bca1d000104462918000821f12e40004105827e0002080c1470001035e06b800081ff14d400040fd864e000207bc4b1000103ce196800081e312cc00040ed893e0002075c4710001021e29480008023000409d802b004611c42598c1306ea1a1c3c786ad010e261420f801081d30eb408240e7800204ec12f81f081cb0fec08840738002061c0158471007a0a8c0118073016101260c3803d0466012407180b681bf120c00040cd95ae000204cc001030e00ac011803d0d5a007203ac14f0859012e000858f08e20f1c0488580807f00040158023030e00f4119822d00d602c402682c500962b6c60982750c19002e000802b07f22dd40d040058952000604c8005007e002c171800101f610c40ae8be709c61d0c3848075019a036c27287ce819b033401f800101960012066c03f00021bbc0024099850633f404c800b09ca000c68140c5800609841fd808f02c617345934099801605dc00584d7018a001401f80990199028e45186db0381026600584e3000a00fc448801f114501d600288ff007d00c61fd8886800b30246438004802f028c447400f810e05f2002cc970016340c0078075000a005c01f85b5001600c46098b4701320a9c114844d0d7a1d1c5878219035500c601f83ff0bb6002c5a38099054e08a417b844c802f00c4141400f80ea036c1e58263001e0ffc1dc8c13168e005c29382b480eb00fc0ae80318772001467e803f0016163c007826500ea2fec0188003186a2d1c04c844d0d7a1d1c0fa8a8f038a072204ccca5001500161dc805d001e00fc00082df0fc20f1c2c7817507fe0424132800303d602642498005061d033e36d8884818315240d540a781d60f82007c00b09c2003a02cc1e5058d003e053800b007e04e402c800f09ae269c272874507721aec49680c1027224bc5fd879f03b61e8a02cc00b0272029c01f80590bf6135c4d384e50e721d141dc87470d7624b4060858f01161f14086821d04ca02dc0e28699048a161a060c03f0016135c07885171062081427183ed064a04cc1e4843b02990166053803f00020b7c02c8c9d001601740604059800e043410e826500ba02dc34c80590c81029e007800b027200fc5f387450d7624b42da84e309ca228c0d687ad0a2e09e406d87ce801f3274053803f0016135c271800f1121029e01f80010505022e2c7813b0442022c15d80b68107082410b82750581012611980a6807f321c00580e51a12033c06f8083007e002c27083b91a0610c4119807517f6135c119814300921072072c0830016138c4a440e1806a0c2a024c265007a31a40e880490459033e06780e080ff098403f40df801613940678083007e002c06f8d0902720b6428b843104f2266c304841d07361cac11481ad0bad038e0fb818e819f2d1c04180c58012327203fc233007a029c03f80b6814f029c18487890615029e14a81550069020e0418282813b0a4430d40838106341401f800b09c2029c04e8d08814f002c0418d0502de001c06280a7019d03166828007007e002c041822f14aa05bc05380e30e6624ac106829909ae0312053c139045e2954496891309ae1b5c06282990419027606f809d02a2038a04ec22908621822041cd050016029c64b8007013a08bc26b8082819f00cc3d1402d830e00b412680b0814f002c06f82831a0a00fc0058c9709c61eb400380310862029c07187330e561aec33d81a513c612ac11e40a785b203ec218800709ae00f4271823f0452029c284850d0a2a12ac2c1892d07121ac435c891302321af438486d70e7e0fc40108b9f17ca216406740a7992a2fec0fb823f000e00f40c3816f06ee069439c87450e86216435e892b0e1200844918299049e029c03640cf8dba20cc37c80cf08ad038e16c8c530bae036606d81ac81a3036410040cf85ca03a2062c187025500ce0fd8032812f096404b4059871e016445f40c382860e1a01fc03f1a0a002c270800709ae039a060c4e50fc102860c3820f049a0af204cc43b0fa100fe0058d05007e0174050403f801634240998d05001600fc270800709c620340878098807f0a0c005803f01be08fc0058c6d0d621af401089130e7e1b5c35b870f0272145c6518c0d0c0a17fc18a84ad0bbe0d8417686dd01ee033a01fc00b1a0a031409983ff1a0a002c27080070182070c07e8081091e009c01f84268183001c0188c1309ae061c041803d01820da4026806b0b5a030c0c3803d0d5a31a45a040999826011c04c40cf81e61a02062c1d301431384003409f9476038a04cc16105b9020e01e82ae8103083c12d814a80ff07dc050403f842e030a005c00b11ba00fc03f808304ee) (ReplayFast.packedGroup 6 0x86c13e816b032500de00a803f04ca0122018c00f0016061c0fb82730362029416c80150056001c0cb843109ce20340d18279025a00c4443810f00a20ae407e8444801f003c01b804b017e1f8201bc00f001600dc08f400f8016003c0258067803a0292028c3ad03ae070c0a783508097021400a400f8016003c01b84a100960294015819700420fd40d68843192a20a2010c2d90bae1ca439586bd0cf600844868823100a2094028404b806e061c052802b022e05140e8813d0096075c18e4037839201ca00cc115086a124a009cbf70341003e007806701490046015804f17060132007c187002a00ac1328117028a050c025818d030a0eb410b803702be056c2d8803500ae1e741a8807900ee0a7c077400b8056002c09d800f002200b41c980130fc22d6c41d80e90032020601580230101004e0168091014a00541ff802d027600ac0478c13009e013401981670af215dc00980d4812300b4052802d027600ac048808f1826013401985490a1203244798830811f00ac011802d02760054605808f07560f940a78595084206ac213812302ca128a048c02d002a0fb41fd883118261424019402d8262005200cc1030941004600a800b00320044016407b89d21c42008c01507fe04ec00880eb011e0eac04a83e5033a0ae4240847f0b110066007801500160b4400c802d8262029200cc015002203ac03d400f802a002c0f9800b005a176c2da801504c2000c09d802b01520ffc00781090032024428489f70e721d1c0f18123063a043a048c0150006024405240a9802a0314054850911ea20c2054c015018a000c609803381be0bfc0ba402d80160054062801100060292005c00b101216d443c85db06360c641148931038e1ac4284892d025a037a00ac015015200cc0548015005a02ac3d380c70f3e13a43de801d05b20fa43998a5d0bad031e3df80a9002a06d40f6803d03ee1ef405a87a5025a0482055c13b04da039c3cf84e90f7a08cc01e81b103ba01aa016c02d146102661998170805b02a400a802b02c207b40a2802d042e035a048c02b0122026406f40a9802a05740738a30803f04ec01580f1003e304a04cc0f108a20bfc3e94081823a0ccc0d5407b827600ac01181ef02b203c40a081cf0fa6007e03d814c802b1ea400f801516e601d611780bc802b00543df4067846600f40db803e803f28c400f815d0f5a002402fc4e7000d00563d485fb0016005451881bf003b00ac011803d03a6026400e80811825016e0c3802b013202d40264015802a1e8a028c2d90bae1cac33d8733125633445cf81ff05622f84253401584520b6400a812d14ba058a00ac2d914ba175c39487330e561af435d867b00420144158801480a307bc5b9400b8056002c00f8051103e215408184a10046016c0fa812d125a1ac435e8153161e01d439b405b8f2e0a9c44883f509da286c3f087290e66072435e892b0d762c3c37082e7125a072c24d4051803e002c065805b00a2017c09688070bb6054c03384a10a26044c0fc80c70365019e1ff802b00462cb40ca842d039e03cc08d81790e5e04d44ad405f80b600ac095880c80a3016c1ff805f015202ac0a08051094230d439782b306d6256a02fc05b03de019c406405b87fe08a402d805f025a24b4100885d0d62244c21286bd0e7e05444ad802113ee0014284839303061c9a02fc02b01be14244fb87390e8a1af4010805f108604ae0a984e70356128202dc229005602ac02d40cb8196002c37786db1085007e0ae800b8256002c40f801f03f604b440f822905b208f435886bd0206239c0a9810907fe207c01580230b1e051c39b818b085a092c56d41fb823e07d601581530355007e08f801f025a0b64114889107ea058e51385d6803f224427687e104ca007a08fc10311cd02d601580df021e13e407e817e810b051404240a9828a13a43e2400b801602a2056c007014902ae09683ff028201440fe885d084a256c18e83c0815300ac60e80a50772065c27381c11061029660e8242810b00ac02dc1530097043c0b1814c8017002c095401f843a07240158117004603340d5810f030a063419b83ad02b600dc3ce831d00ae021443380b5014a16a41df8423016e016a005c00b0096032c1ff880d003e13b43e2401f8212099410e810d0d3202ac05680b680170b64015822903ea04b4496885d0d62244c48384250d7a1b143a3873f0e5627dc50d850907da007c1f980f102a2256c1fa84ed063a02a4082811f0f8e002c3eb41f58056037c0d585091062007c1fa815280970724051804a82571efc09581f5025a07ea100c5db085d07ee10081fb0f4508063d1856d0bb60b64114892d08da21743588913120e10cc21586bd0e8e1cfc3958bf114361b745d187b50df211641e5845483f7176c114842f0f7907d609580a303ea1ef4289883109ce007c3d141f58056037c0d580530a1214fc41841c38bf2070a095c12b16e506fe42f800682571efc0e4804b025605b43da88a2825707bc0a0802b01d603c43e981c9009604b4095811d03ae0532095cc3510c5035e0a68cd501ae04aa000c1bf0001065e1648000817b065c000403980720002002c0050179008e011800080fb01f4000409381260002048c091000107c66358000826304c400041ef854600020f6c285000107ae140800083cf0a3c000405180a2))) (q (q (ReplayFast.packedGroup 6 0x1ecc00085bd0bae1ccc35d84d9000e0034049828b001231ec007814c802b0f8c00040138002028c19f400f825a0332006c1eb000d00260bd8653010e0edc07881690011002e26c80008013167c2d285ad01da2d02000c0010266002c00680130012003a009c00102660034005801500060004009807f0f01004e001800100261e0200ac00d001600640018001002a000c0008781021209842c780eb078e041c1104019800222fc00080ce802b022c3c0400f800600043c0400b8016003c000801500ba1e0200ac00b001e017400c400f801e0004672400f800204cc0058001001e1ecc00a801184ca163c10e81e7021a1a640d4819a801f000444287b304ca017c2c780eb0186003a005c00102660044005401980020052005c00100161f540008cf2802700f411980eb078e1602005c001117e0b640058001002600560ea80068027061c000803d0466087407188850b0220bc1fa83b280170004099800b0023000400487b6801700040058132801f00040a2814304ca0784007818506de0d2c04f400f8002050c13281e103520cba005c0010015003600087b28017028c45f4001801a004c00e800d005a002c0bd800f02760044000813f01490046005800d001e004c016817b002a304c01080110065005600a802b07f62e4c0d0400f827605ec1d6843909a606f411a81f106a10036007800b00ea0294006800f001601d425080191826061c0bd802b022e05dc026815b049a07f40de801f029a063c07f801b14d9007e0078187001600ac08b8019182605dc0ad81fd037a0134006801302f610e43c2835100f21dcc128809c80330054005802b001e061c00c807507f60eac0a7817b0342003400984a100360a4400f844114da0444126850700460154093826701ca0c7a011c02b0306067a00fcbc90272053200dc2370472139c37f401987560fec21c827500a2256c00c8772801f002c007800d0036007c00a813707fe10f413381510786037401d8c20803f005409b802b003e004406f81830fa603c200fc1530029006e00a8157001500661f2808d0175004607f81110e79003e009800b001e00340bd803105a605f425085b500221cf40dd806101f60d341f8831080232edc47a807100c1003e005800f001a004c0bd803105a605f4008873d052206ea008c291176d00360058015003e089400683ff0212006403e400d8016002400f81870046006c006822502f600ac609802501fe044453683ad009e06240084025830e002c0bd802b0c2e3154012805508822d02006c22505c605ec135828b04ba038c0b9800d176e31cc03d401b801608940c38009002605ec00a802b022e0114609817d009e010c02683a103d2006c126803500ae29b414f82c08047002c00f8225030e05ec00a802b07f60684011802501fe0444536843904ea020c4ad8773052a02ea012c1870026002c0bd802b0c2e315430c844114da093405081490a0d008e00f8023001600ac0bd801507f608940c3828b00a2038c0b98c7300dd008e00a83fb0756053c0058225030e0024009817b008a05f41d08043003600d404180a114d9007e0058015003e0ffc1bf819100f9007e00f80210015007e00f800b0012001c01180ff0222009400a817b07f605b41c88a6c80470024003802b01be060c07887d3004600964b280f90c5d008e00a83fb02da2a9c13e8202803f002c00f80218012029200fc00b02f60a2c15f800f0012004c00a802b022e0114609801f01fe044430783a10086006c3208021029603e464640218056045c009800b02f602e43c2802500b209fa00fc02b022e0a2c0bd8015030618740788439077e0c740a68659047202ca007c01500560fec0b683ab00a2053c00740138016007c03a8012803f002c0f2801f00ba029200fc01f0042002c0f28023006213a42504031805e02f2011c7c90f8e1f3c1fa84c48043002c04d817b00d2076c0ec80f5061a0b4c21c82b30e79007e005800900270794052400f802a00ac1fd816d0e02029a005c00b001e004c00ec02d014a061c015803d009a304c00a83fb011d004e005800f0026061c015803d004603ac0f78451009a01ac0ef8039003e0c7a009c02d0149003e0058021003a00c401f800b00420074003810300160084009800f003a001c0248965003a061c00a892d006e04b41c680b502be064a024c9130e7e0e040cc40378056045c00a801d07fe061c496812d016a016c08781930d06304c18e8089030100c600580210026003c033801502120a9413280b702160382009c021001e002c01b8013006200fe25084e919fd00c601b8013005600540c383ff00a207dc152810904e602841608097029a0aac04c805708760b3a010c00f001600c4010803f02060124473403f806e047a010c03f00921284289802107ea06b44218a2f105101260c38015005600f4011804d016201ac60983fb075606840c4819f04762a9c1e28275035629b407b8506807f00dc2508513002613ac5788376802707dc0c3802b022e004c05a824d020a07f42d88785047205341a3817f01e100de0fb8187005600f402680b1002602041d681c300a20b6c1ec806c802700ac02681170d06004c6094031801e002c0188037023d00c6007800b030e00c401b80a505b200540158265000e065c21884e7101a20a40d184c304f204b41f68887016a) (ReplayFast.packedGroup 4 0x2416c85d70b1631c430187330e56164c35d867b047a06bc0d24009800e000421880fb0b6e175c2c582b118e2248c33581190e561cc42ee8063039a19ec38481a512aa0d740684007800602bc000400380020024006800309b2001a005c14d131d001e00083e302120a941328007150a08741528035073e29042c3812f0251000e00084df00020024007800d09b2002c1dc805d000600443f0400380020ee41f1858f043a000c13286990532005400085b70bae20c439485090e8e03042c0400b8016004a00ac3f30381004e00083b907c600041e380eb0b1e05bc0018265028a01940f3839f00820612007c00109b20024007800d00020ee41f1801180ba0042007c00100120ee42c780eb078e0034084800f0fae051400182650b02004c187400f800204241dc858f07fa0f8c00083c701d6009c0aa81a7028a000c132858103522f54007830f030a00a418e83ab0a020492009c0cd0051002600084d9000200340dc80ad0002002400683e3000208cc132821d00260e9c134879c802700041198265043a0c3c1d3825b0051003e0008265000e08740a2815501d606141b780d2801b0d640004009802a0004004800306b10026000801300120f8c00087fd0002099426c800102f6001c3298087043a0edc1d18a40801300041f1801314ba)) (q (ReplayFast.packedGroup 3 0x14250815307fe001c0968105020207f41e183c5084a014c18e814d00161374004400b8006000400284a10452002c26e801680170004006800510ba10740e9825b15da1604433820a800f000c250800d000a054c1ff80cd001606aa002c00109b2000c00084a1000e001404381c5005e024c212844107c6003407d8159001e0fc41fa89b104b6033409680d9054e2454491400f800216dc3358ac502310016000833f000213640024009801a0004023880c800b000426f800907ea003c3e78001001a000c1fa83f107da17ec06d802710b21dd444381ad07560ae400283c5041203f41d88444801f000c4214009800e) (ReplayFast.packedGroup 0 0x80030265000600084d900020f8c0018001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h10 h14 h26 h28 h30 h52 h58 h60 h64 h100 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4015,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1205,(R (R Z2270 u100 100) u124 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R Z4103 u100 100),(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,Z1496,Z2464,Z3384⟩,⟨Z791,Z1647,(R u101 Z2740 101),Z3757⟩,⟨Z1004,(R u101 (R u71 Z1988 71) 101),(R Z2907 u116 116),(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1228,(R u101 Z2322 101),Z3211⟩,⟨⟨(R Z593 u74 74),Z4120,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1557,(R u121 Z2523 121),Z3515⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1703 65) 101),Z2783,Z3830⟩,⟨(R Z1072 u69 69),(R Z2058 u100 100),(R u121 Z2937 121),(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4066,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1352,Z2372,Z3262⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R Z4139 u42 42),(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1583,(R u52 Z2601 52),Z3575⟩,⟨Z897,(R u37 Z1885 37),Z2802,Z3877⟩,⟨Z1126,(R Z2164 u122 122),(R u57 Z3012 57),(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4085 u42 42),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1426,Z2415,(R Z3316 u124 124)⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1605,(R u60 (R u52 Z2658 52) 60),Z3645⟩,⟨Z952,(R u37 Z1910 37),Z2843,Z3905⟩,⟨(R u71 Z1167 71),Z2217,(R u57 Z3112 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1213,(R u37 Z2285 37),Z3187⟩,⟨⟨Z523,(R Z4107 u100 100),Z523,Z523⟩,Z1528,Z2472,Z3390⟩,⟨Z803,Z1654,Z2753,Z3762⟩,⟨(R Z1020 u116 116),Z2011,(R Z2911 u116 116),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4053 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u14 Z2333 14),(R Z3235 u64 64)⟩,⟨⟨Z597,Z4124,Z597,Z597⟩,Z1562,Z2541,Z3534⟩,⟨(R u65 Z856 65),Z1756,Z2790,Z3858⟩,⟨Z1080,(R u57 Z2076 57),(R u121 Z2941 121),(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4070 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1364 u28 28),Z2382,Z3294⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4143,(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,Z1588,Z2639,Z3593⟩,⟨Z909,(R u101 Z1891 101),Z2806,Z3881⟩,⟨(R u7 Z1132 7),(R (R Z2169 u74 74) u122 122),(R u121 Z3037 121),Z3984⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1444 u90 90) u124 124),Z2430,Z3321⟩,⟨⟨(R u71 Z748 71),Z4164,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u60 (R u52 Z2665 52) 60),Z3668⟩,⟨Z964,(R u101 Z1934 101),Z2857,Z3909⟩,⟨(R u71 Z1174 71),Z2221,(R u121 Z3132 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1220,(R u101 Z2304 101),Z3199⟩,⟨⟨Z531,(R Z4112 u100 100),Z531,Z531⟩,(R (R Z1547 u78 78) u90 90),Z2483,Z3430⟩,⟨Z811,Z1658,Z2767,Z3789⟩,⟨(R Z1046 u5 5),Z2028,(R u57 Z2924 57),Z3930⟩⟩,⟨⟨⟨Z178,Z4057,Z178,Z178⟩,(R u121 Z1274 121),(R u14 Z2345 14),Z3245⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4130,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1569,Z2586,Z3563⟩,⟨(R u26 Z869 26),(R Z1761 u100 100),Z2794,Z3863⟩,⟨(R Z1097 u30 30),(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1384,Z2389,Z3304⟩,⟨⟨(R u7 Z710 7),Z4148,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1592,(R Z2644 u116 116),Z3613⟩,⟨Z922,(R u101 Z1898 101),Z2817,Z3885⟩,⟨(R u7 Z1143 7),Z2191,(R u121 Z3041 121),Z3988⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4093,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1472 u30 30),Z2436,Z3327⟩,⟨Z758,Z1634,(R u37 Z2703 37),Z3716⟩,⟨Z971,(R u101 Z1939 101),Z2863,Z3913⟩,⟨Z1187,(R u60 Z2229 60),(R u121 Z3142 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1224,(R u101 Z2313 101),(R Z3206 u122 122)⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,Z1553,Z2487,Z3488⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),Z2773,Z3822⟩,⟨Z1060,Z2051,(R u57 Z2928 57),Z3936⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4061,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u121 Z1280 121),Z2361,Z3258⟩,⟨⟨Z644,(R Z4134 u42 42),Z644,Z644⟩,Z1579,(R (R Z2591 u116 116) u122 122),Z3569⟩,⟨(R u26 Z882 26),(R Z1813 u100 100),Z2798,Z3873⟩,⟨Z1113,Z2144,(R u60 (R u57 Z3002 57) 60),(R Z3954 u12 12)⟩⟩,⟨⟨⟨Z334,(R Z4079 u100 100),Z334,Z334⟩,Z1391,Z2409,(R Z3311 u124 124)⟩,⟨⟨(R u7 Z725 7),Z4153,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1598,(R u60 (R u52 Z2652 52) 60),Z3618⟩,⟨Z945,Z1905,Z2834,Z3899⟩,⟨(R u71 Z1158 71),Z2201,Z3105,Z3992⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4099,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1481,(R Z2459 u64 64),Z3339⟩,⟨(R u14 Z773 14),Z1641,(R u101 Z2729 101),Z3752⟩,⟨Z997,(R u37 (R u7 Z1962 7) 37),Z2888,Z3918⟩,⟨Z1197,Z2250,(R u121 Z3150 121),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1209,Z2276,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z515 u9 9) u12 12),(R Z4104 u100 100),(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,Z1497,Z2467,Z3385⟩,⟨Z794,Z1649,(R u101 Z2742 101),Z3758⟩,⟨Z1017,(R u101 (R u71 Z1997 71) 101),(R Z2908 u116 116),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1229,Z2325,(R Z3232 u64 64)⟩,⟨⟨(R Z594 u74 74),Z4121,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1558,(R u121 Z2525 121),Z3519⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1704 65) 101),Z2784,Z3833⟩,⟨(R Z1073 u69 69),(R Z2059 u100 100),(R u121 Z2938 121),(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4067 u100 100),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1353,(R Z2377 u78 78),Z3263⟩,⟨⟨(R u14 Z656 14),Z4140,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1584,Z2613,Z3579⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),Z2803,Z3878⟩,⟨Z1127,(R (R Z2166 u74 74) u122 122),(R u57 Z3014 57),Z3980⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4086 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1428,Z2418,Z3317⟩,⟨⟨(R u71 Z742 71),Z4160,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1606,(R u60 (R u52 Z2661 52) 60),Z3663⟩,⟨Z956,(R u37 Z1913 37),Z2850,Z3906⟩,⟨(R u71 Z1169 71),Z2218,(R u57 Z3116 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1215,(R u37 Z2287 37),Z3188⟩,⟨⟨Z525,(R Z4108 u100 100),Z525,Z525⟩,Z1530,Z2475,Z3424⟩,⟨Z804,Z1655,Z2755,Z3763⟩,⟨(R Z1021 u116 116),Z2022,(R u57 Z2919 57),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 (R u26 Z1242 26) 57),(R u14 Z2339 14),(R Z3236 u64 64)⟩,⟨⟨(R Z598 u74 74),Z4125,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1563,(R u52 Z2554 52),Z3545⟩,⟨Z859,Z1757,Z2791,Z3859⟩,⟨Z1083,(R u121 Z2093 121),(R u121 Z2942 121),(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1365 u28 28),Z2383,Z3298⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4145,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1589,(R Z2641 u116 116),Z3596⟩,⟨(R Z911 u90 90),(R u101 Z1892 101),Z2808,Z3882⟩,⟨(R u7 Z1135 7),Z2170,(R u121 Z3038 121),Z3985⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4090,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1447,Z2432,Z3322⟩,⟨⟨(R u71 Z749 71),Z4167,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1630 u30 30) u64 64),(R u52 Z2666 52),Z3670⟩,⟨Z966,(R u101 Z1936 101),Z2858,Z3910⟩,⟨(R u71 Z1175 71),Z2222,(R u121 Z3136 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4041 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1221,(R u101 Z2307 101),Z3200⟩,⟨⟨Z535,(R Z4113 u100 100),Z535,Z535⟩,(R (R Z1549 u78 78) u90 90),Z2484,Z3445⟩,⟨(R u1 Z814 1),Z1659,Z2768,Z3813⟩,⟨Z1051,Z2029,(R u57 Z2925 57),Z3931⟩⟩,⟨⟨⟨Z179,Z4058,Z179,Z179⟩,(R u121 Z1276 121),(R u14 Z2349 14),Z3247⟩,⟨⟨Z637,Z4131,Z637,Z637⟩,Z1571,(R (R Z2588 u116 116) u122 122),Z3564⟩,⟨(R u26 Z873 26),Z1765,Z2795,Z3864⟩,⟨(R Z1102 u30 30),(R u121 Z2106 121),Z2999,(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4075,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1388,Z2392,Z3305⟩,⟨⟨(R u7 Z720 7),Z4149,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1594,(R Z2645 u116 116),Z3614⟩,⟨Z926,(R u101 Z1899 101),Z2824,Z3886⟩,⟨(R u7 Z1145 7),Z2193,(R Z3050 u124 124),Z3989⟩⟩,⟨⟨⟨Z386,Z4094,Z386,Z386⟩,Z1475,Z2440,Z3328⟩,⟨(R u14 Z761 14),Z1635,(R u37 Z2708 37),Z3722⟩,⟨(R u52 Z974 52),(R u101 Z1940 101),(R u52 Z2866 52),Z3914⟩,⟨Z1191,(R u60 Z2231 60),(R u121 Z3143 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,(R u101 Z2316 101),(R Z3207 u122 122)⟩,⟨⟨Z579,Z4117,Z579,Z579⟩,Z1554,Z2488,Z3501⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2776,Z3823⟩,⟨Z1064,Z2052,(R (R u57 Z2929 57) u58 58),Z3937⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4063,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1282 u90 90),Z2366,Z3259⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4135 u42 42),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1580,(R Z2592 u122 122),Z3570⟩,⟨(R Z887 u2 2),(R Z1814 u100 100),Z2799,Z3874⟩,⟨Z1123,Z2145,(R u60 (R u57 Z3003 57) 60),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4080 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1392,Z2411,(R Z3312 u124 124)⟩,⟨⟨(R u71 Z733 71),Z4154,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1600,(R u52 Z2653 52),Z3619⟩,⟨Z947,(R u37 Z1907 37),Z2837,Z3900⟩,⟨(R u71 Z1161 71),Z2203,(R u57 Z3106 57),Z3993⟩⟩,⟨⟨⟨(R Z436 u74 74),Z4100,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1482,(R Z2460 u64 64),Z3341⟩,⟨(R u14 Z774 14),Z1642,(R u101 Z2734 101),Z3754⟩,⟨Z998,(R u37 (R u7 Z1971 7) 37),Z2895,Z3919⟩,⟨Z1199,Z2253,Z3158,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1210,(R u37 Z2278 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,(R (R Z4105 u42 42) u100 100),Z520,Z520⟩,Z1498,Z2468,Z3386⟩,⟨Z801,Z1651,(R u101 Z2745 101),Z3759⟩,⟨(R Z1018 u116 116),(R u101 (R u71 Z1999 71) 101),Z2909,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1232,Z2329,(R Z3233 u64 64)⟩,⟨⟨(R Z595 u74 74),Z4122,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1559,(R u121 Z2529 121),Z3524⟩,⟨(R u65 Z853 65),Z1712,Z2786,Z3837⟩,⟨(R Z1075 u69 69),(R Z2060 u100 100),(R u121 Z2939 121),(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4068,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1358,(R Z2379 u78 78),Z3292⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4141,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1585,Z2620,Z3589⟩,⟨Z903,(R u101 Z1889 101),Z2804,Z3879⟩,⟨Z1128,(R (R Z2167 u74 74) u122 122),(R u57 Z3015 57),Z3982⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4087,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1437,Z2420,Z3319⟩,⟨⟨(R u71 Z745 71),Z4161,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1614,(R u60 (R u52 Z2662 52) 60),Z3665⟩,⟨Z958,(R u101 Z1932 101),Z2855,Z3907⟩,⟨(R u71 Z1171 71),Z2219,(R u57 Z3117 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1217,(R u37 Z2290 37),Z3192⟩,⟨⟨Z526,(R Z4109 u100 100),Z526,Z526⟩,Z1535,Z2476,Z3425⟩,⟨(R Z805 u78 78),Z1656,Z2758,Z3778⟩,⟨(R Z1022 u116 116),Z2025,(R u57 Z2922 57),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2343,Z3239⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,Z1566,(R Z2566 u58 58),Z3550⟩,⟨Z864,Z1758,Z2792,Z3860⟩,⟨Z1088,(R u121 Z2096 121),(R u121 Z2943 121),(R (R Z3948 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4072,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1374,Z2385,Z3299⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,Z1590,(R Z2642 u116 116),Z3609⟩,⟨(R Z915 u90 90),(R u101 Z1895 101),Z2811,Z3883⟩,⟨(R u7 Z1137 7),Z2177,(R u121 Z3039 121),Z3986⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4091,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1469 u30 30),Z2434,Z3324⟩,⟨(R u71 Z751 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u60 (R u52 Z2667 52) 60),Z3689⟩,⟨Z969,(R u101 Z1937 101),Z2859,Z3911⟩,⟨Z1182,Z2223,(R u121 Z3137 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1222,(R u101 Z2310 101),Z3204⟩,⟨⟨Z538,(R Z4114 u42 42),Z538,Z538⟩,(R (R Z1551 u78 78) u90 90),Z2485,Z3446⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),Z2770,Z3816⟩,⟨Z1054,Z2031,(R u57 Z2926 57),Z3932⟩⟩,⟨⟨⟨Z181,Z4059,Z181,Z181⟩,(R u121 Z1277 121),Z2356,Z3253⟩,⟨⟨Z638,(R Z4132 u42 42),Z638,Z638⟩,Z1572,(R (R Z2589 u116 116) u122 122),Z3566⟩,⟨(R u26 Z875 26),Z1773,Z2796,Z3866⟩,⟨Z1104,(R u121 Z2109 121),(R u60 (R u57 Z3000 57) 60),(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4077,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1389,Z2404,Z3306⟩,⟨⟨(R u7 Z722 7),Z4151,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1595,Z2646,Z3615⟩,⟨Z940,(R u101 Z1901 101),Z2829,(R Z3895 u12 12)⟩,⟨(R u7 Z1148 7),Z2194,(R u60 (R u52 Z3060 52) 60),(R Z3990 u42 42)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4095,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1476,(R Z2456 u64 64),Z3331⟩,⟨Z768,Z1636,(R u37 Z2710 37),Z3729⟩,⟨(R u52 Z977 52),(R u101 Z1941 101),(R u52 Z2872 52),(R Z3915 u100 100)⟩,⟨Z1193,(R u60 Z2240 60),(R u121 Z3144 121),(R Z4008 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1226,(R u101 Z2317 101),(R Z3209 u122 122)⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,Z1555,(R u121 Z2516 121),Z3505⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),Z2780,Z3824⟩,⟨Z1067,Z2053,(R u121 Z2935 121),Z3938⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2367,Z3260⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4136 u42 42),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1581,(R (R Z2593 u116 116) u122 122),Z3572⟩,⟨Z891,(R u52 Z1824 52),Z2800,Z3875⟩,⟨Z1124,Z2148,(R u57 Z3010 57),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4082,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1393,Z2412,(R Z3313 u124 124)⟩,⟨⟨(R u71 Z736 71),Z4156,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1603,(R u60 (R u52 Z2655 52) 60),Z3620⟩,⟨Z948,(R u37 Z1908 37),Z2839,Z3901⟩,⟨(R u71 Z1163 71),Z2207,(R u57 Z3110 57),Z3994⟩⟩,⟨⟨⟨Z493,Z4101,Z493,Z493⟩,Z1494,(R Z2461 u64 64),Z3372⟩,⟨Z778,Z1644,(R u101 Z2736 101),Z3755⟩,⟨Z999,(R u37 (R u7 Z1973 7) 37),Z2899,Z3920⟩,⟨Z1200,Z2256,(R (R Z3179 u58 58) u64 64),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1212,(R u37 Z2281 37),Z3186⟩,⟨⟨Z522,(R Z4106 u100 100),Z522,Z522⟩,Z1499,Z2471,Z3388⟩,⟨Z802,Z1653,Z2748,Z3760⟩,⟨(R Z1019 u116 116),(R u101 (R u71 Z2000 71) 101),(R Z2910 u116 116),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1235,Z2332,(R Z3234 u64 64)⟩,⟨⟨(R Z596 u74 74),Z4123,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1560,Z2537,Z3531⟩,⟨(R u65 Z854 65),Z1755,Z2788,Z3854⟩,⟨Z1076,Z2064,(R u121 Z2940 121),(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4069,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1363 u28 28),(R Z2380 u78 78),Z3293⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4142,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,Z1586,Z2636,Z3591⟩,⟨Z906,(R u101 Z1890 101),Z2805,Z3880⟩,⟨Z1129,(R (R Z2168 u74 74) u122 122),(R u121 Z3036 121),Z3983⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4088,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1442 u90 90) u124 124),Z2424,Z3320⟩,⟨⟨(R u71 Z746 71),Z4163,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u60 (R u52 Z2664 52) 60),Z3666⟩,⟨Z961,(R u101 Z1933 101),Z2856,Z3908⟩,⟨(R u71 Z1172 71),Z2220,(R u57 Z3118 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1219,(R u37 Z2291 37),Z3198⟩,⟨⟨Z529,(R Z4110 u100 100),Z529,Z529⟩,Z1541,Z2482,Z3427⟩,⟨(R Z808 u78 78),Z1657,Z2762,Z3780⟩,⟨Z1023,Z2026,(R u57 Z2923 57),Z3929⟩⟩,⟨⟨⟨Z141,(R Z4056 u42 42),Z141,Z141⟩,(R u57 Z1248 57),(R u14 Z2344 14),Z3240⟩,⟨⟨(R u14 Z602 14),Z4129,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1568,Z2573,Z3551⟩,⟨(R u26 Z866 26),(R Z1760 u100 100),Z2793,Z3861⟩,⟨Z1089,(R u121 Z2100 121),(R u121 Z2944 121),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4073,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1381,Z2388,Z3300⟩,⟨⟨(R u7 Z707 7),Z4147,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1591,(R Z2643 u116 116),Z3610⟩,⟨Z917,(R u101 Z1896 101),Z2815,Z3884⟩,⟨(R u7 Z1139 7),Z2183,(R u121 Z3040 121),(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4092,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1470 u30 30),Z2435,Z3325⟩,⟨Z754,Z1633,Z2700,Z3696⟩,⟨Z970,(R u101 Z1938 101),(R u52 Z2860 52),Z3912⟩,⟨Z1184,Z2228,(R u121 Z3138 121),(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1223,(R u101 Z2311 101),(R Z3205 u122 122)⟩,⟨⟨Z545,(R Z4115 u42 42),Z545,Z545⟩,(R (R Z1552 u78 78) u90 90),Z2486,Z3458⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1672 1) 37),Z2771,Z3820⟩,⟨Z1058,Z2034,(R u57 Z2927 57),Z3935⟩⟩,⟨⟨⟨Z184,Z4060,Z184,Z184⟩,(R u121 Z1279 121),Z2358,Z3257⟩,⟨⟨Z641,(R Z4133 u42 42),Z641,Z641⟩,Z1574,(R Z2590 u116 116),Z3568⟩,⟨(R u26 Z879 26),Z1788,Z2797,Z3868⟩,⟨Z1106,Z2112,(R u60 (R u57 Z3001 57) 60),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4078,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1390,Z2408,Z3310⟩,⟨⟨(R u7 Z723 7),Z4152,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1597,(R u60 (R u52 Z2649 52) 60),Z3616⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z2833,(R Z3896 u12 12)⟩,⟨(R u7 Z1149 7),Z2195,(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4096,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1478,(R Z2458 u64 64),Z3333⟩,⟨(R u14 Z772 14),Z1639,(R u37 Z2716 37),Z3732⟩,⟨(R Z991 u28 28),Z1958,Z2887,(R Z3916 u100 100)⟩,⟨Z1196,(R (R Z2245 u12 12) u42 42),(R u121 Z3149 121),Z4009⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1227,(R u101 Z2320 101),(R Z3210 u122 122)⟩,⟨⟨Z590,Z4119,Z590,Z590⟩,Z1556,(R u121 Z2519 121),Z3506⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),Z2781,Z3825⟩,⟨(R Z1070 u69 69),Z2057,(R u121 Z2936 121),(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4065,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1341,Z2369,Z3261⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4138 u42 42),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1582,Z2594,Z3574⟩,⟨Z894,(R u37 Z1876 37),Z2801,Z3876⟩,⟨Z1125,Z2154,(R u57 Z3011 57),(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1425,Z2414,(R Z3315 u124 124)⟩,⟨⟨(R u71 Z739 71),Z4157,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1604,(R u60 (R u52 Z2656 52) 60),Z3644⟩,⟨Z950,(R u37 Z1909 37),Z2841,Z3902⟩,⟨(R u71 Z1165 71),Z2211,(R u57 Z3111 57),Z3995⟩⟩,⟨⟨⟨Z512,Z4102,Z512,Z512⟩,Z1495,Z2463,Z3382⟩,⟨Z790,Z1645,(R u101 Z2738 101),Z3756⟩,⟨Z1002,(R u37 (R u7 Z1974 7) 37),(R Z2906 u116 116),(R Z3921 u42 42)⟩,⟨Z1202,Z2262,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4013⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
