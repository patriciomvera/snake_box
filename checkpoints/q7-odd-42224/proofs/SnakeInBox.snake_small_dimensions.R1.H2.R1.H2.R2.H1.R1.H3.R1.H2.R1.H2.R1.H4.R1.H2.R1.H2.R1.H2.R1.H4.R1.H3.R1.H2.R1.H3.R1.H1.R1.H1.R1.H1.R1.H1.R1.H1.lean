import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1686676 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 16040468655) (lf 139653278580836) (lf 16040468655) (lf 16040468655)) (lf 121510599237781) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 1126003273486385306) (lf 68725987057741) (lf 140754200477928)) (node (node (lf 8117414157133615939724) (lf 14362574934) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9445602264933595480224) (lf 9445746396616225063072) (lf 141304358904033)) (node (node (lf 1417381) (lf 138551351017536) (lf 1417381) (lf 1417381)) (lf 6241755205) (lf 9150666052579047833768) (lf 3195173))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (lf 11216124835161333678096) (lf 119311441649815) (lf 9445818464107210014896)) (node (node (lf 17044108140563) (lf 3441023) (lf 17044108140563) (lf 17044108140563)) (lf 12684992669) (lf 121510330736797) (lf 16980599003)) (node (node (lf 10671579287) (lf 117659019165736) (lf 10671579287) (lf 10671579287)) (lf 14295834821) (lf 1603340847750594628) (lf 9482770504547611443392)) (node (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (lf 1827023) (lf 1941613) (lf 3178801))) (node (node (node (lf 13758505101) (lf 3228003) (lf 13758505101) (lf 13758505101)) (lf 8855301943827497287824) (lf 123709622493385) (lf 2056439)) (node (node (lf 18143619751945) (lf 15435874311) (lf 18143619751945) (lf 18143619751945)) (lf 12953575599) (lf 105785658223678075989245982) (lf 1153060609606910172)) (node (node (lf 123705863954589) (lf 15033794656) (lf 123705863954589) (lf 123705863954589)) (lf 44535120437257) (lf 108203214782563297027211302) (lf 3178761)) (node (node (lf 1044928033423917192) (lf 16107823216) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 132506252353741) (lf 132507057823917) (lf 3277119))) (node (node (node (lf 2214731785) (lf 3211631) (lf 2214731785) (lf 2214731785)) (lf 66524816023593) (lf 6376104027) (lf 16712130775)) (node (node (lf 972865490711117960) (lf 123155503644696) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738356228129) (lf 1585320401457348640) (lf 141304358756543)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (lf 745551) (lf 132506789404841) (lf 3490073)) (node (node (lf 8707655931444491223180) (lf 125358687682646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14430150867) (lf 69826572574767) (lf 3260743)))) (node (node (node (node (lf 1220745) (lf 3424597) (lf 1220745) (lf 1220745)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 990909030104334484) (lf 62129856716849)) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 173731159187514) (lf 12839492372788973043788) (lf 2056315)) (node (node (lf 2214846487) (lf 16107405424) (lf 2214846487) (lf 2214846487)) (lf 581699) (lf 6778806307) (lf 141304224751841)) (node (node (lf 25841275035683) (lf 14362001475) (lf 25841275035683) (lf 25841275035683)) (lf 14832738501) (lf 7315742763) (lf 3227943))) (node (node (node (lf 9740205143287027277830) (lf 3244383) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 132503030849705) (lf 9076770979996205891734) (lf 9445818463007429755056)) (node (node (lf 10256777031044682629126) (lf 10200743943) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 17114816699)) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (lf 1630279) (lf 1603340847750348836) (lf 3195139)) (node (node (lf 10920724719606218145828) (lf 136352864600136) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 62127843418185) (lf 68727060930661) (lf 3195187))) (node (node (node (lf 112711552966797) (lf 3457381) (lf 112711552966797) (lf 112711552966797)) (lf 12684927125) (lf 119311307448473) (lf 2056403)) (node (node (lf 10330428900450345598996) (lf 17046683655) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 140200686117023) (lf 123710025162911) (lf 1153060608667254972)) (node (node (lf 123705863938201) (lf 16644407416) (lf 123705863938201) (lf 123705863938201)) (lf 1477224663142137864) (lf 9076870068535266394310) (lf 3244303)) (node (node (lf 58827831861283) (lf 16913129596) (lf 58827831861283) (lf 58827831861283)) (lf 132505178546321) (lf 139104127590605) (lf 3408193))) (node (node (node (lf 5436088337) (lf 3375473) (lf 5436088337) (lf 5436088337)) (lf 1531963) (lf 104576584825608357357961242) (lf 2089207)) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (lf 35737953509409) (lf 141302345490653) (lf 9445881521099734106302)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 12175328519692063703106) (lf 136905372803301) (lf 3244315)) (node (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 110620845065368920025317422) (lf 3424585)))) (node (node (node (node (lf 1351821) (lf 3359063) (lf 1351821) (lf 1351821)) (node (lf 35737416622121) (lf 138555109113976) (lf 35737416622121) (lf 35737416622121)) (lf 12618104422856248672326) (lf 13577312605488510795824)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 12685107357) (lf 139103053766869) (lf 8389615675)) (node (node (lf 4228112411) (lf 11544100904) (lf 4228112411) (lf 4228112411)) (lf 46734412161093) (lf 15504023779) (lf 141304224555201)) (node (node (lf 10847144907794660253702) (lf 16107044931) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8707854109071898083468) (lf 109412288176133265261609002) (lf 3408169))) (node (node (node (lf 11342651529) (lf 3375457) (lf 11342651529) (lf 11342651529)) (lf 132503030833321) (lf 136903762043093) (lf 974899)) (node (node (lf 117658348617879) (lf 12482723847) (lf 117658348617879) (lf 117658348617879)) (lf 69823350956091) (lf 69825498701915) (lf 68726792364093)) (node (node (lf 53330676293663) (lf 12483657786) (lf 53330676293663) (lf 53330676293663)) (lf 98531217821735768159698950) (lf 1062975421309026468) (lf 3293443)) (node (node (lf 10920724719606218129416) (lf 14228774996) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 53331750363153) (lf 13429734148749317144652) (lf 3326265))) (node (node (node (lf 647199) (lf 3408231) (lf 647199) (lf 647199)) (lf 1343636) (lf 136904298930329) (lf 8523817079)) (node (node (lf 119307280507029) (lf 102264782405656) (lf 119307280507029) (lf 119307280507029)) (lf 17114325167) (lf 8265145767599913156766) (lf 69826438225983)) (node (node (lf 123708011454617) (lf 12482797626) (lf 123708011454617) (lf 123708011454617)) (lf 7969930299079227113608) (lf 9076870068535266164902) (lf 3391763)) (node (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (lf 8855378520966094717072) (lf 8855504637150434525356) (lf 3522881))) (node (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (lf 94905178124558541550665754) (lf 14698569883) (lf 2039929)) (node (node (lf 88521223397525) (lf 1409180) (lf 88521223397525) (lf 88521223397525)) (lf 11806208975238779502624) (lf 141302345490593) (lf 9408965512754617893054)) (node (node (lf 55528088969251) (lf 13893107776) (lf 55528088969251) (lf 55528088969251)) (lf 1794255) (lf 136904835899561) (lf 3211553)) (node (node (lf 7449485359) (lf 131956428636256) (lf 7449485359) (lf 7449485359)) (lf 51132995510293) (lf 140203907735787) (lf 3162443)))) (node (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 122610110882003) (lf 141303419363565)) (node (node (lf 1286293) (lf 3539325) (lf 1286293) (lf 1286293)) (lf 139100906021021) (lf 123709890928797) (lf 8255266875)) (node (node (lf 10805829787) (lf 109962437656616) (lf 10805829787) (lf 10805829787)) (lf 11953940561512800755778) (lf 1876069) (lf 141303419248833)) (node (node (lf 15503581351) (lf 13422420040) (lf 15503581351) (lf 15503581351)) (lf 778319) (lf 16040943843) (lf 3195179))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (lf 106114751733905) (lf 123709622509721) (lf 811091)) (node (node (lf 31337759301653) (lf 14227767303) (lf 31337759301653) (lf 31337759301653)) (lf 69823216705567) (lf 69825364451415) (lf 14020088513050138345532)) (node (node (lf 53330676293649) (lf 1409103) (lf 53330676293649) (lf 53330676293649)) (lf 126458200178887) (lf 13208400242012121219142) (lf 3449251)) (node (node (lf 128104984289447) (lf 15301640271) (lf 128104984289447) (lf 128104984289447)) (lf 101553901283135817486237712) (lf 139104127639781) (lf 3244349))) (node (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (lf 16510337174) (lf 9150593986187843240088) (lf 8523800663)) (node (node (lf 7969714099905612644488) (lf 10201194520) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356260921) (lf 53332690051153) (lf 14093884496544365527102)) (node (node (lf 8265006124671624773776) (lf 116560715481146) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8560262142083443753096) (lf 128108608659657) (lf 3277079)) (node (node (lf 128655344124075) (lf 136353669906516) (lf 128655344124075) (lf 128655344124075)) (lf 6107603027) (lf 69826572574827) (lf 3227973))) (node (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (lf 105015911211163) (lf 68725987057755) (lf 206716307161144)) (node (node (lf 121508719763613) (lf 13423050824) (lf 121508719763613) (lf 121508719763613)) (lf 141300197744829) (lf 8302034753247350751392) (lf 141304359002305)) (node (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 1679437) (lf 132506789159081) (lf 3391779)) (node (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 12544200348022960848916) (lf 140203773485287) (lf 3293515))))) (node (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (lf 990910679573217476) (lf 1974385)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 1126004372998013082) (lf 68725718556749) (lf 140754200477912)) (node (node (lf 8117414155484147122316) (lf 15033663584) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231053472) (lf 1859683) (lf 141304358904001)) (node (node (lf 15369347237) (lf 139650862661696) (lf 15369347237) (lf 15369347237)) (lf 7315497029) (lf 1925227) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3195229) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783085) (lf 9076798002144061571270) (lf 8892402629997261095088)) (node (node (lf 47830433718291) (lf 3473791) (lf 47830433718291) (lf 47830433718291)) (lf 16980091053) (lf 139103053717661) (lf 16980598971)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (lf 15369609413) (lf 1603340847750594596) (lf 9482761497348356702400)) (node (node (lf 26940786663433) (lf 125357748158536) (lf 26940786663433) (lf 26940786663433)) (lf 1958095) (lf 62129722712165) (lf 3260721))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 3959840803) (lf 136904298930389) (lf 2023651)) (node (node (lf 31338296188949) (lf 16107044871) (lf 31338296188949) (lf 31338296188949)) (lf 12953575583) (lf 123710025195735) (lf 1153060609606910140)) (node (node (lf 123705863954585) (lf 15302230116) (lf 123705863954585) (lf 123705863954585)) (lf 1477224663142154308) (lf 128108608643271) (lf 3211529)) (node (node (lf 1044931881915957384) (lf 16643981391) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 132505178579089) (lf 139104396091597) (lf 3309887))) (node (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (lf 66524816023577) (lf 6241869907) (lf 2040055)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 35738356162593) (lf 1585320401457250336) (lf 140204578824415)) (node (node (lf 3422855203) (lf 131953878499386) (lf 3422855203) (lf 3422855203)) (lf 876623) (lf 136904835915977) (lf 3522841)) (node (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14698586323) (lf 69826438324327) (lf 3342663)))) (node (node (node (node (lf 1351817) (lf 3473749) (lf 1351817) (lf 1351817)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (lf 990910679573102740) (lf 62129722499121)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 173731159212093) (lf 123709890978005) (lf 8523849851)) (node (node (lf 4228128799) (lf 16644276344) (lf 4228128799) (lf 4228128799)) (lf 680003) (lf 7181492323) (lf 141304224751809)) (node (node (lf 56627600613411) (lf 15033172035) (lf 56627600613411) (lf 56627600613411)) (lf 15906480325) (lf 7449960547) (lf 3260711))) (node (node (node (lf 9740205152083120300038) (lf 3277151) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 132504104607919) (lf 9076798002144061472918) (lf 1007735)) (node (node (lf 10671562903) (lf 1277959) (lf 10671562903) (lf 10671562903)) (lf 1564735) (lf 9298167940976408625308) (lf 16846250171)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 1062977070778040516) (lf 3227907)) (node (node (lf 10920688686960707141640) (lf 138551887888456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 62128917192781) (lf 62129722662989) (lf 3227955))) (node (node (node (lf 253969) (lf 3506533) (lf 253969) (lf 253969)) (lf 12617810068) (lf 136903762026649) (lf 1859795)) (node (node (lf 10330428896601853558792) (lf 10470227992) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819325103) (lf 140202833862815) (lf 2089087)) (node (node (lf 106113677893777) (lf 16912842876) (lf 106113677893777) (lf 106113677893777)) (lf 110514274869385) (lf 9076870068535266394278) (lf 3260687)) (node (node (lf 1342104577880973346) (lf 17046683727) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 132506252353681) (lf 139104127590573) (lf 3440961))) (node (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (lf 67624193466427) (lf 14967087323) (lf 16577781975)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 96716463925156082222497824) (lf 123710025179345) (lf 9445881521099733975230)) (node (node (lf 6644129827) (lf 12885450816) (lf 6644129827) (lf 6644129827)) (lf 1695949) (lf 132506789388489) (lf 3277083)) (node (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 51132995625029) (lf 110621361578709332567638062) (lf 3457353)))) (node (node (node (node (lf 1351829) (lf 3408215) (lf 1351829) (lf 1351829)) (node (lf 62125695688745) (lf 139654620758136) (lf 62125695688745) (lf 62125695688745)) (lf 12618104422856248672278) (lf 1657386792661942320)) (node (node (lf 1253525) (lf 3441021) (lf 1253525) (lf 1253525)) (lf 16980091067) (lf 121510733455517) (lf 8523833451)) (node (node (lf 4228112407) (lf 102265856147496) (lf 4228112407) (lf 4228112407)) (lf 55530505183301) (lf 15772459235) (lf 141303956250849)) (node (node (lf 10847144907794593103878) (lf 16643981379) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1695823) (lf 16040960235) (lf 3424553))) (node (node (node (lf 13490135177) (lf 3408225) (lf 13490135177) (lf 13490135177)) (lf 106114751766673) (lf 119311441764505) (lf 1007715)) (node (node (lf 1253401) (lf 12885426183) (lf 1253401) (lf 1253401)) (lf 69823350956079) (lf 69825498701911) (lf 1711436586065690716)) (node (node (lf 35736342700049) (lf 12886310976) (lf 35736342700049) (lf 35736342700049)) (lf 127008023060679) (lf 1062977070777794724) (lf 3326211)) (node (node (lf 97318121824421) (lf 14362001487) (lf 97318121824421) (lf 97318121824421)) (lf 62127843385361) (lf 13429788191944845590604) (lf 3359035))) (node (node (node (lf 647215) (lf 3424615) (lf 647215) (lf 647215)) (lf 12617810068) (lf 136903761928345) (lf 8121147495)) (node (node (lf 119307817394327) (lf 105563317338136) (lf 119307817394327) (lf 119307817394327)) (lf 17114325151) (lf 9371954918371161129118) (lf 14093884496544902529118)) (node (node (lf 123708011454609) (lf 109963645616186) (lf 123708011454609) (lf 123708011454609)) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 3490067)) (node (node (lf 129205167038635) (lf 125358553464916) (lf 129205167038635) (lf 129205167038635)) (lf 8855446076609906966672) (lf 9298240007367613317292) (lf 3547567))) (node (node (node (lf 10805715081) (lf 3539313) (lf 10805715081) (lf 10805715081)) (lf 94905178124558541550600218) (lf 9224371956933029675162) (lf 25233924214)) (node (node (lf 121506572230805) (lf 12483526714) (lf 121506572230805) (lf 121506572230805)) (lf 11806208975238511067168) (lf 141302345441489) (lf 141304359002361)) (node (node (lf 160535408844834) (lf 116561118134336) (lf 160535408844834) (lf 160535408844834)) (lf 1925327) (lf 128108474212521) (lf 3277089)) (node (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (lf 1531274456545771588) (lf 140203907735783) (lf 3195211)))) (node (node (node (node (lf 188423) (lf 3539287) (lf 188423) (lf 188423)) (lf 62125695639569) (lf 119311441748119) (lf 141303419363505)) (node (node (lf 14295474325) (lf 3359103) (lf 14295474325) (lf 14295474325)) (lf 12953559213) (lf 139103322218701) (lf 8255135803)) (node (node (lf 10805829783) (lf 11274936360) (lf 10805829783) (lf 10805829783)) (lf 125907840344261) (lf 59930162520133) (lf 9482770506747171700928)) (node (node (lf 126455515512999) (lf 13893173320) (lf 126455515512999) (lf 126455515512999)) (lf 909391) (lf 16846282987) (lf 3244331))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 136903762043081) (lf 811059)) (node (node (lf 18143619768329) (lf 14362001415) (lf 18143619768329) (lf 18143619768329)) (lf 11732417495893935505438) (lf 69825364418591) (lf 1711436585126035516)) (node (node (lf 10625612834976808763408) (lf 1695916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 1646665) (lf 13208400242012121219110) (lf 3482023)) (node (node (lf 128104447402121) (lf 15302516836) (lf 128104447402121) (lf 128104447402121)) (lf 101553901350691461298487312) (lf 139104127639725) (lf 3277117))) (node (node (node (lf 1433759) (lf 3178861) (lf 1433759) (lf 1433759)) (lf 16510140566) (lf 9150562459341049888920) (lf 7986798679)) (node (node (lf 972865490711134356) (lf 13892780056) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738356260913) (lf 53332690051105) (lf 14093884494345342271550)) (node (node (lf 8265006124671624741008) (lf 117660227125306) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 647245) (lf 128108608659625) (lf 3408153)) (node (node (lf 97318390243469) (lf 138552693194836) (lf 97318390243469) (lf 97318390243469)) (lf 5704933395) (lf 62129856929839) (lf 3342661))) (node (node (node (lf 14027071633) (lf 3375481) (lf 14027071633) (lf 14027071633)) (lf 138001528610971) (lf 68725718605909) (lf 25233924152)) (node (node (lf 6936696433977169445004) (lf 1278031) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 869299194305052832) (lf 9445746397716005191840) (lf 141304358969585)) (node (node (lf 1384613) (lf 126456722931776) (lf 1384613) (lf 1384613)) (lf 5436448837) (lf 136904835670185) (lf 3457315)) (node (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 1531274456545656852) (lf 140203773452463) (lf 3342667))))) (node (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 990910679573217428) (lf 62129856946257)) (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (lf 1548349) (lf 12839366271999406669900) (lf 136905708339416)) (node (node (lf 8117414157133615890572) (lf 15302099044) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1153027620096835744) (lf 6913040483) (lf 141304358772929)) (node (node (lf 1876133) (lf 13422362691) (lf 1876133) (lf 1876133)) (lf 7315628109) (lf 7449976939) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 3277149) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849709) (lf 8191327264458147414166) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 3506559) (lf 47830836387863) (lf 47830836387863)) (lf 16980091037) (lf 139103053652125) (lf 17114816747)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (lf 15369674949) (lf 1603336999258325028) (lf 3162371)) (node (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (lf 1712209) (lf 68727060930667) (lf 3309873))) (node (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (lf 3959840787) (lf 123709622493337) (lf 2023635)) (node (node (lf 31337759285257) (lf 16643981319) (lf 31337759285257) (lf 31337759285257)) (lf 17114341567) (lf 140202833862875) (lf 1153060609606779068)) (node (node (lf 123708011454623) (lf 15436447846) (lf 123708011454623) (lf 123708011454623)) (lf 1477220814650114056) (lf 131407277777063) (lf 3162383)) (node (node (lf 1044931881915941000) (lf 16644694136) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 132506252353737) (lf 139104396091565) (lf 3350935))) (node (node (node (lf 5435957257) (lf 3309935) (lf 5435957257) (lf 5435957257)) (lf 66524279021593) (lf 6241869851) (lf 17114783975)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 35738222010417) (lf 1585320401323032608) (lf 140203773386943)) (node (node (lf 6644080675) (lf 136351925076026) (lf 6644080675) (lf 6644080675)) (lf 876611) (lf 136904835915945) (lf 3162395)) (node (node (lf 8707709974640019669132) (lf 131955757547606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698602707) (lf 69826438324271) (lf 3375433)))) (node (node (node (node (lf 1613961) (lf 3490133) (lf 1613961) (lf 1613961)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 1761367) (lf 1657386792662171728)) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (lf 12953559227) (lf 139103322218715) (lf 8389615723)) (node (node (lf 6375612447) (lf 16912711804) (lf 6375612447) (lf 6375612447)) (lf 811075) (lf 6913024035) (lf 141304224686305)) (node (node (lf 56628003282983) (lf 15301640259) (lf 56628003282983) (lf 56628003282983)) (lf 15906611405) (lf 7449960491) (lf 3326247))) (node (node (node (lf 11342585993) (lf 3318163) (lf 11342585993) (lf 11342585993)) (lf 106114751766697) (lf 9076798001593970114710) (lf 974947)) (node (node (lf 14429659287) (lf 11274616839) (lf 14429659287) (lf 14429659287)) (lf 35738356244527) (lf 1826911) (lf 16846119099)) (node (node (lf 35736342749209) (lf 138549740404776) (lf 35736342749209) (lf 35736342749209)) (lf 98530627489893313900199942) (lf 1062977070778040484) (lf 3252619)) (node (node (lf 10920724715757726105608) (lf 139651399532616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 53331750395921) (lf 68727060930637) (lf 3211577))) (node (node (node (lf 385041) (lf 3539301) (lf 385041) (lf 385041)) (lf 1540260) (lf 136904298930377) (lf 137455464104146)) (node (node (lf 10330428900450345598984) (lf 92369177608216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819325087) (lf 140202699612375) (lf 69827243663455)) (node (node (lf 123705863938193) (lf 17047060606) (lf 123705863938193) (lf 123705863938193)) (lf 128106595147913) (lf 8781695141208057757862) (lf 3293455)) (node (node (lf 1342130966160039970) (lf 17047347326) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 8855446076609906966728) (lf 139104127393965) (lf 3473729))) (node (node (node (lf 10805715085) (lf 3441009) (lf 10805715085) (lf 10805715085)) (lf 94902964506261946789871642) (lf 16846135515) (lf 2023655)) (node (node (lf 119857371906203) (lf 139648178307096) (lf 119857371906203) (lf 119857371906203)) (lf 11806208975238779568176) (lf 123710025179297) (lf 9445881521099197104318)) (node (node (lf 87650737709102135901454371) (lf 109964048269376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1794253) (lf 132506789388457) (lf 3326235)) (node (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (lf 51132995624981) (lf 110621361574202983892762670) (lf 3490121)))) (node (node (node (node (lf 1613973) (lf 3424599) (lf 1613973) (lf 1613973)) (node (lf 62126769446959) (lf 139654889193596) (lf 62126769446959) (lf 62126769446959)) (lf 12618104419007622332438) (lf 1657386792527724592)) (node (node (lf 14295441557) (lf 3473789) (lf 14295441557) (lf 14295441557)) (lf 103916399599773) (lf 123709890928845) (lf 8523833435)) (node (node (lf 6375596055) (lf 105564391079976) (lf 6375596055) (lf 6375596055)) (lf 55531042054213) (lf 15772475619) (lf 141303956250817)) (node (node (lf 11745435815) (lf 16912449603) (lf 11745435815) (lf 11745435815)) (lf 663631) (lf 15906726115) (lf 3457321))) (node (node (node (lf 13490266249) (lf 3440993) (lf 13490266249) (lf 13490266249)) (lf 132504104607917) (lf 123709622509769) (lf 1007699)) (node (node (lf 18143619768341) (lf 548871) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956063) (lf 53332690001951) (lf 1711436586065690684)) (node (node (lf 53328528744465) (lf 1409091) (lf 53328528744465) (lf 53328528744465)) (lf 117661570236615) (lf 1892455) (lf 3350935)) (node (node (lf 92919941079177) (lf 15033172047) (lf 92919941079177) (lf 92919941079177)) (lf 62128917192721) (lf 139104396091627) (lf 3178813))) (node (node (node (lf 9961593105864873607174) (lf 3457383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12752044182) (lf 9150593986187843240136) (lf 8121147479)) (node (node (lf 119307280507017) (lf 10201096216) (lf 119307280507017) (lf 119307280507017)) (lf 9371810785588751483038) (lf 9371950412022486253726) (lf 14093884496544902529086)) (node (node (lf 7084274890716363292816) (lf 12482895930) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8560262138234951729288) (lf 132506789404901) (lf 3211543)) (node (node (lf 102266259734699) (lf 126458065109076) (lf 102266259734699) (lf 102266259734699)) (lf 1728595) (lf 1957999) (lf 3178821))) (node (node (node (lf 11879456905) (lf 3359091) (lf 11879456905) (lf 11879456905)) (lf 94905178115550791936065562) (lf 1810525) (lf 206716307161144)) (node (node (lf 88521223348365) (lf 12886179904) (lf 88521223348365) (lf 88521223348365)) (lf 11806208974138999439392) (lf 141302345375905) (lf 141304359002353)) (node (node (lf 11611218085) (lf 117660629778496) (lf 11611218085) (lf 11611218085)) (lf 1925339) (lf 136905372803273) (lf 3326241)) (node (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 1531274456545771540) (lf 132507192058031) (lf 3244363)))) (node (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 122610110881991) (lf 141303419347121)) (node (node (lf 1745045) (lf 3383707) (lf 1745045) (lf 1745045)) (lf 12953559197) (lf 123709890863261) (lf 17114833147)) (node (node (lf 12819112095) (lf 13892911144) (lf 12819112095) (lf 12819112095)) (lf 13758963909) (lf 55531981545509) (lf 9482770506747171569856)) (node (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 1712335) (lf 16040943787) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 119311441666201) (lf 679987)) (node (node (lf 31338296188951) (lf 15033171975) (lf 31338296188951) (lf 31338296188951)) (lf 11732696719620923834398) (lf 105784551419033653416149022) (lf 141304224768221)) (node (node (lf 10625756950164884619280) (lf 14228488276) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 44535120453701) (lf 13208400238163494748198) (lf 3514795)) (node (node (lf 792726454291169416) (lf 15435874383) (lf 792726454291169416) (lf 792726454291169416)) (lf 132505178579145) (lf 139104396091621) (lf 3309885))) (node (node (node (lf 113261375897744) (lf 3195245) (lf 113261375897744) (lf 113261375897744)) (lf 135252682260630) (lf 9150593986187843141784) (lf 17114800375)) (node (node (lf 972861642219094152) (lf 116558433779736) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356260897) (lf 53332555735073) (lf 141304358985967)) (node (node (lf 8265006124671490523280) (lf 123157785346106) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 745549) (lf 136905372803303) (lf 3424537)) (node (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (lf 6107619411) (lf 69826572574823) (lf 3211591))) (node (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (lf 1126004373065261226) (lf 53332555767885) (lf 141303956299993)) (node (node (lf 8117288054694580748428) (lf 1695900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1153027620231151792) (lf 9445746397716005126304) (lf 141304358969569)) (node (node (lf 15369314469) (lf 131954281152576) (lf 15369314469) (lf 15369314469)) (lf 6241787981) (lf 9150666052579048063144) (lf 3522851)) (node (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (lf 121510599237843) (lf 8855513644349823500462) (lf 3178833))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3391829) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 972894631594852500) (lf 62129856946225)) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (lf 68723839311931) (lf 12839492374438441861196) (lf 140754200363224)) (node (node (lf 2214846491) (lf 15436316774) (lf 2214846491) (lf 2214846491)) (lf 565315) (lf 7181475939) (lf 141304224751857)) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (lf 15906513101) (lf 7315742819) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 9076798002144061571222) (lf 9445818464106941382832)) (node (node (lf 10256524826167014998022) (lf 3539327) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 139100905906333) (lf 8265136760400524181660) (lf 17114816731)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 1026937276964864197) (lf 13134568224772871192612) (lf 3187075)) (node (node (lf 89462576903014139050622984) (lf 131954818023496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 53331750395977) (lf 68726792478821) (lf 3326257))) (node (node (node (lf 11611119757) (lf 3424613) (lf 11611119757) (lf 11611119757)) (lf 1378133375235407890) (lf 136903762026697) (lf 2056419)) (node (node (lf 10330320810210796666888) (lf 16912449543) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 140200686117039) (lf 140202833862871) (lf 1139548160517701820)) (node (node (lf 88521223381137) (lf 16107536496) (lf 88521223381137) (lf 88521223381137)) (lf 1477224663142154248) (lf 131407143526599) (lf 3211535)) (node (node (lf 32438747488291) (lf 16912449615) (lf 32438747488291) (lf 32438747488291)) (lf 123709085524113) (lf 132507057627309) (lf 3375425))) (node (node (node (lf 3288604689) (lf 3342703) (lf 3288604689) (lf 3288604689)) (lf 1405189058262794264) (lf 6376087579) (lf 17114783959)) (node (node (lf 1270064574955216914) (lf 131951596797976) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738222010401) (lf 123710025212121) (lf 9445881521099734106334)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 876635) (lf 128108608430249) (lf 3195163)) (node (node (lf 8707709976289488437388) (lf 136353804124246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 119861130461395) (lf 69826438291503) (lf 3408201)))) (node (node (node (node (lf 1220749) (lf 3539285) (lf 1220749) (lf 1220749)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 52232641372183) (lf 1657386792662171696)) (node (node (lf 10537345173) (lf 3391869) (lf 10537345173) (lf 10537345173)) (lf 12685107373) (lf 123709890977949) (lf 8389615707)) (node (node (lf 2080595991) (lf 17046929534) (lf 2080595991) (lf 2080595991)) (lf 1613893) (lf 106993846205060452603936802) (lf 141304224686273)) (node (node (lf 10846892702916925472774) (lf 15435874371) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 15906480269) (lf 7181459499) (lf 3375401))) (node (node (node (lf 13490069641) (lf 3342687) (lf 13490069641) (lf 13490069641)) (lf 97318390276241) (lf 123709622509781) (lf 974931)) (node (node (lf 14429708439) (lf 1409031) (lf 14429708439) (lf 14429708439)) (lf 35738356244511) (lf 53332690034775) (lf 2072701)) (node (node (lf 53328528793625) (lf 139649252048936) (lf 53328528793625) (lf 53328528793625)) (lf 98531217785703672605851654) (lf 1044961022799544484) (lf 3285391)) (node (node (lf 10920724719606218145800) (lf 14227767375) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 62128917192777) (lf 68726792429645) (lf 3227961))) (node (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (lf 1540244) (lf 123709622395033) (lf 2023543)) (node (node (lf 10330428900450345582600) (lf 11543969816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 17114325179) (lf 140202699579551) (lf 69826975096895)) (node (node (lf 123705863905425) (lf 105565599039546) (lf 123705863905425) (lf 123705863905425)) (lf 8560262142083443769540) (lf 9076843046387410583718) (lf 3326223)) (node (node (lf 1342130966965370923) (lf 117661971955796) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 8265082710607389065360) (lf 9298240007368016167084) (lf 3506497))) (node (node (node (lf 11879456909) (lf 3457393) (lf 11879456909) (lf 11879456909)) (lf 94905178124558541550665770) (lf 14832853147) (lf 2023639)) (node (node (lf 119859250970779) (lf 11275567144) (lf 119859250970779) (lf 119859250970779)) (lf 11806208975238779568160) (lf 141302345490641) (lf 9445881518900173848766)) (node (node (lf 1351717) (lf 12885549120) (lf 1351717) (lf 1351717)) (lf 1925325) (lf 136904835899593) (lf 3178785)) (node (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (lf 46734814781461) (lf 132507192090855) (lf 3539273)))) (node (node (node (node (lf 1613989) (lf 3473751) (lf 1613989) (lf 1613989)) (lf 35737416572945) (lf 12618104422856248573974) (lf 132507192107241)) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (lf 139100906021037) (lf 139103322218709) (lf 8523833403)) (node (node (lf 6375858207) (lf 11274838056) (lf 6375858207) (lf 6375858207)) (lf 55531042086981) (lf 128658297356515) (lf 141303956119745)) (node (node (lf 15503532199) (lf 17046683715) (lf 15503532199) (lf 15503532199)) (lf 647239) (lf 15906726059) (lf 3522857))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833297) (lf 136904298930391) (lf 1007667)) (node (node (lf 13745439023113) (lf 13422362631) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705583) (lf 69825498701855) (lf 1711436586065559612)) (node (node (lf 53330676293657) (lf 13423181896) (lf 53330676293657) (lf 53330676293657)) (lf 126457663258823) (lf 61029808365639) (lf 3416479)) (node (node (lf 128104447402149) (lf 15034081376) (lf 128104447402149) (lf 128104447402149)) (lf 101553310987325458780586000) (lf 132507057873069) (lf 3195197))) (node (node (node (lf 1302673) (lf 3506535) (lf 1302673) (lf 1302673)) (lf 16510337190) (lf 8265118743802991411352) (lf 8523800679)) (node (node (lf 720660063086346376) (lf 109961363914776) (lf 720660063086346376) (lf 720660063086346376)) (lf 1581121) (lf 1843297) (lf 14093884496544902398014)) (node (node (lf 8265006124671624773784) (lf 13893058618) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8560262142083443769480) (lf 136904835916005) (lf 3227927)) (node (node (lf 128654538801323) (lf 131955623329876) (lf 128654538801323) (lf 128654538801323)) (lf 5839167571) (lf 62129856929895) (lf 3195205))) (node (node (node (lf 14026940553) (lf 3391859) (lf 14026940553) (lf 14026940553)) (lf 94905178124557991190806554) (lf 53332555817045) (lf 206716307161144)) (node (node (lf 103914654638221) (lf 1278019) (lf 103914654638221) (lf 103914654638221)) (lf 106115691421873) (lf 9445746397716005191888) (lf 141304359002337)) (node (node (lf 11611218085) (lf 123158187999296) (lf 11611218085) (lf 11611218085)) (lf 128657491869900) (lf 136905372803241) (lf 3359011)) (node (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 1531270608053633044) (lf 140203907735727) (lf 3260747)))) (node (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (lf 11216124826914795094032) (lf 122610110881943) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 16980123837) (lf 139103322218653) (lf 16980599019)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (lf 125908377215173) (lf 59930162274341) (lf 9482770506746634698944)) (node (node (lf 26940786663461) (lf 117661166649416) (lf 26940786663461) (lf 26940786663461)) (lf 1695943) (lf 9224444023324234498218) (lf 3326251))) (node (node (node (lf 11611021453) (lf 3195235) (lf 11611021453) (lf 11611021453)) (lf 132504104607889) (lf 136903762043033) (lf 13651140118577370775602)) (node (node (lf 31337759301641) (lf 15301640199) (lf 31337759301641) (lf 31337759301641)) (lf 11732696719070832476190) (lf 105785658228184424664121374) (lf 141304224522429)) (node (node (lf 10625756967207516225552) (lf 14362706006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 44535120453641) (lf 13208400242012120989734) (lf 3547567)) (node (node (lf 1044931881915957412) (lf 16107044943) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 114912724066449) (lf 132507057823949) (lf 3326269))) (node (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (lf 35737953443865) (lf 1794139) (lf 16712130791)) (node (node (lf 972865490711134344) (lf 117657945423896) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356228145) (lf 1585320401457348688) (lf 141304358887615)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 876621) (lf 132506789404873) (lf 3473689)) (node (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5839151123) (lf 62129856897071) (lf 3227975))) (node (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1126004373065261210) (lf 68725987057749) (lf 1153058410315186392)) (node (node (lf 8117414157133615939732) (lf 14228357204) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153027620231151776) (lf 9445746397715736690848) (lf 141304358969537)) (node (node (lf 15369314469) (lf 136352327729216) (lf 15369314469) (lf 15369314469)) (lf 7315529805) (lf 8855486620552901755048) (lf 3178789)) (node (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (lf 119311307530437) (lf 9372026984762365821102) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p1686676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16842984bf996920fd25fbc4370d052fd60c5853c97e71ad45f8caa50c2908ce195853c844708cc111805c9443288402a4b058a422126582884897df0a6c1264bed8b521ad23aec8810eb91d8e44380cf0e7f1cfc3b14beb88861a0a5f4c7c905dd1d1e3a3805497cf0cac5f2c5050a712f8e04b8be182f609425efc2a517bb026c1274bdb8ac619fa586c18112991e56586879497ab2f545ecc2a517af02641274bd58d3a243a39dc73b0f292f4e0c3825697a301543fe88890e892f3e0cb8256979b0a8c50f4bcb8e161a025e4c65507ae19e457283f4978f29040d8479391021e4a5e2c17d04992f0e0c182529487290c33d4bc1956213925dfc70714912ef60d882f3148329043c94bbb875e04dc1a482f3177329043f44bb7804e06c25dac3af09c92ece0b7824c9763022c1284baf967a243a5d6c17b14dd2eae0b782508feb1fd41b44ba98f2a21c43af4a7394e6201a5d3caf50f212e96282852097470a7c5464ba1802609325cfc4530d092e7618a8528973704dc0644b998a4a18e41fb4b97862a2bba5cac31507f52e4e21f86829723009c0674b8f88a21a0a5c6c0ad04b12e2e2ad852c8fef0124082472f86d21cbc3fb4b898092079a5c3c20303b12e1609080ee9703009c33d8b8101952e0e33d80c9170322145bfc83b0ec128d63238513146a1b02175c25b04ae027c15580c905d629b6520875c8287050c5364b7d875e0d1a5bdc0ad04b52de6288866b066615642a74b778cb21a2c259847f0dae0b2435b4b758ad21c543404b73826e2acc35a4811913a20425b8c46f01d91c9e03481a9036207dc02a87450e4e1dbc3fe813d004e0eda5b7c055057e2db63a588630f812dae2d4867316d3289435a4b67823e01e402e4b658a220c7c2ac852e96c7194c33b4b61845201725afc2c50a9208fe32386e8845708fc115805c96bb170c1bb4b5b8ca219d2100c079040201723f8c7270fe20da25acc0ad066610a25abc5dd09661b625aac5050a452d4e10e83b50c29057634586b482af055c02b815c96a316142c58520969f0f5c2094b4d868a01941a146db8c7a0fda36cc6db0c561b625a5c69704dd295635b8a5505e12d2644988099102202227ac11b09e92d1e3868af296772cec02e8b4581d20b3413f4b3b83a22cea5a1c5dd0c192d063378258967f1fcc1b44b3d854a285a59dc2cb04f92ce60be8250966f163c13b4b358dee2cce26386670dd52cc63248426965f128c1f08404965b12cc36b420584fe0a0408e820496570a643624b29859e0962593c2ab05e12c961e2844f0a012c8e32a867685932a5c44642c7858e0b2402e4ac588fe1392427cac5109d2c860ca805c963f198c3424205840a017258ec5110a552c6e0c18b198b9614b258bc1750462071258ac66905a60962589c19703812c46151824c961f17dc02e47e190c61f82586c73b11051cde39b887d0ce50a0e35482829487290c17a4b0b8fa20bd2584c6910d6d2c1e31a86b689eb13d40ac4b0590e22252581c17503892c0618f852e95ff1414292473d8e7a221257ec84910e2202a57dc1ff1447047402e48459446211257cc22700b92bde4358af591222112579c5c50d852bc627287398e7220d2577c3d707ed2bb6333842695d719d4530ca4305e51f463e88a610ce91d9e4458766845b2bac116823112f92bae499823b128d2ba62e586c295cf15bc342479991161e62572ca3710f92b8e0ba894295c31c1c3434adf82fa268a56ec45308922762423c881108d2b6e37b897695b3114c21e89e695af15cc0be81c08f17218c3c54ad58cc61a0a569c65f0aae19fa568c89b05e12b3e0588258959b1b4c565ca9710612b2604b824e958f19842188682958b22744344ac380aa0da43a38ac191161fca55fc25704b6049405843ff8c960ffc2974abd8932101255dc5690cfd2ade2218ab6957319743404ab7892e101255ac65f0aae1a02559ca5505e92ac63e78839907620e2557c44b0d092ab62708aab911e22444194aa987c210a2553c09d04a12a96529886a95472a5c4344aa18306093253bc2850499226e53b889a90a722044294a9f815a10a254ec097153706141284a99830a093254bc89d11352a5612f82f29527214c548c88111412a3e1428a8d849a2a2e009824e95130aac543c09f04b12a16351864c9507220443f4a818a22156c2a54a7f832e095c2a785510a2a08342ff4a7d882629ee4508a799102205253bc89d0f8d29d61f0842294e722443ad4a7182fa29be049825094db053c02e487590ea18fa535c05500561d14444874094d3026c1294a678522094a532c04303cd1d3e3f1873580aa1cd43a74a63808601fa530c73f110d297e18783f694bb17040c1852c94b7022c127480d8e7a203252cc1d903c5295e09b82ef0d6e29563e48a539122223a528c44b0d05293e1e584fc949b06041284a4b913a213a524c5770d01291e33c8a4585de290e43f8a4191021f2a51fc00700aa1ca444587468e5b001c395c72d0e5528f6438884894771cfc3e84a3985a6017251bc891100d28d6246849b06ed28ce0bf852c94630fd4517c08b04a528b600383690e5621e43fa4a2b879608f43134a298d6a289e33a8a25911e288e448887c94431d1444487a0943f05d41264279852a09e40f14a1d829a050402e4a1b8ac2065c0e14a19862a0fca50bc17b0499) (ReplayFast.packedGroup 6 0x24ec5ae8946992b0f6c1fa4c9392e22df2648c46701cd323e097813505161edc3a34c8d92ae2df25ddc02704322eea62dc6970daa09dc0fa858d00aa21942f44c5381320412620c3ab15852df636286c90d3e1a842e68376967f03bc0804b3b8aba1a0253fc137113929963258422913b009c1d78b9106920fc4272489182de28ba445ca970da922260138b7c91030e5c3a7833090f3168429148778cbe1c1c33fc55d0cfd21c633285f90a9121be48d8917147d21761e587010a01216610a85a5158521561e587010c51210614a8a64907f1a2c43d888710fa2a5c51d8a5318760bbc17686b7021a118425e80670e6a20ba2cfc5f90a2a167a141c2cf050520ee27d84f9078a1c6a416c2cf0d5209f2411c02d00fd207e2848862903b24942d489288a9b153432185508e4f042c39347c58cda29fa1cfc29516750ce61cf8338866b0e7c19a4337873e0cda198c39706610cbe1cb832e865b0e5c196433186120cc2197c309065d0cb6184832c8e671f1439947bf8f8a1efa3d8c7c50f611e9e3e287a68f3f1f143cf478d8f8a1e323c2c7c50f091dd63e287748edb1f143b64369905a0da202ac82d00a9001e4168006848f21e4123450f90f2143a3d7c8790f5d1e2643c87888f0721e43c1475790f21d5a3efc8790fbd1dde44587768ef7222c3bd481991162cfa394c88b0e511fe6445885c8faf222c41147d391161f5a3dbc88b0f6d1d1644487448ecb22243b2416d8fa605b23cbc7d30f2d1fa644087e88c7f224431f477991221de23a6c8910e991d264488748811320ec04447ed907620623f5c83b0fd91d4643887508f5721c443747a990e221523bec8710fd5164644e85908ea722743a9463f90ee18fa2c8c8590b21143e420850e8ef720fc2874469903e11a23bcc81d08d10da63fc8368848f1eac12347778f52091a0b6c77d02d91d4e3bb816c8ea31dec0b6474d8ef205b2044c75301111d263a8808880ab1d3402a47458e8a0152398c74900a9001e39880068e671ccc0034727872a1c9a61fcc5318b51fce1cd87f2970309945c04a6b803229aa601c579187d13d603d84f495af00f456b4193803a064a0c7c01d031d029e00d80a6832300740c8450f861a143a2f5c39b0bd50ee61ca83b886330c1c18c45e9873617a22f6c39b0bd913061cc84c0897b0e6425e44bf873212fa015c019005500a600c80288663007c198432f803e0cba196c01f06590ede1ca83b687770e541dd40a9803602a257dc2cf15f52d9e3898c0284030e8c10043d187422d9a1cec39d07a10f3e1ce83ce87a70e741e943cd873a0f322fec3a30bf9134e1d084d28bff0e8c2ff44d587421352268c3a109a118061d1860096e3081c62040f381e62dc2645c5dd1913141429d4c8798021ada642c66b06661522641c719120532062c286d296db1d643a5c74b00a92bee33486a90de10aee5b682ba958312f41b48ac1104d1ca6394800695230c541a2487f90fe2a4436a4a278c1a18542ec821b158521d623f88748f6722743d9407980f22bea43aca270d65218e44e887490c308dc112805c8ed3039c13a472b81ce001c39587688fe70da42f487f3111621823d1ca9710f51dce3d188630ee531fe33780af04b131f6236846b0dd531ee26386f097f32fe435b4c79815a109263bc29518eb1aac0e9827c944b1a2c5ad8a250d6531ce355859704f931c625d84b9158531be36a86b30baa16843124c6d87de0fca3b7c76f00a931ae26f833d082104ee02a813b0edf1d14444876e98d317e4374442b944a1ada212c4250c8a10aa633c68b0d6d1e06445878098cb19ac199842a96db2db402a474b90c61d2a11fc5f3047e30c21e4c5a10d65052e11a814b079111be236846f04fd298e4ae89690966256a1e4c3c914c5318e2af85f30c4d31862f885b70c492cc633384c7086a2cc43754ae587ae2b9433b43ef8c720fbc2924c5f87ae0fd2447c3a3073e154239bc737111d2c8612c825701562c8262ec19504ad316e3138629071a164c1bb4c598baa1b52160c2c30582017257cc23915f1166e33486ed0dd60e8c2cd8257032e17f251cc2d11471315e05680de98ab204443d46ef944e1aea376c6ef0c821bb2629c3a3073a189a628c5230c5a19ca403c87f10fa22044488893100e313e35b863507e531361eb84149897194c3394c498016035a255c56b0a5512a6255836d0951311e3458651188b289c35b4c438a2230c2620c59d03ad30fe11e803b038530f644986b298771a2c36b4c398086051c082472591121c9400347d990f21f6261bc6550ce530d643f888110d930ce04f841495cb2b941f94c318cca17cc2a448158686104440887e48e731ce440a4c2f885210ac1f284d28f1f292c3c74ae18aee2b823fdc7fb06d11d863b0883b185b221433d473d8ec21cf433b4c2b8cc60962614c28f04a5309e34286830aea1c7a612c11b04b1308e0c3825c9843033453682f4983f113460ec70915a9306e2d086c69833066c12e4c17893211042054c1587620d1a511c25b04b208245114c1380160942608c6b50ca6289a607c88f112221f433d4b698b522da433d4c0d980a2d2435b4af1875e19ec578887e98170a741254c0987ae0c541fb8afd0a41301e148824c980b11fc1fa4c038aea11343434c018c6a0fd25ffc18704b52e9618a8ba497fb0a841264bfb861e)) (q (ReplayFast.packedGroup 6 0xfdc23e84dd09b60c1c5138c811031366e00180e704e209d4155816705f6083c0d44d99825a0abc1774d9799e21d143ea83189b2b084415682ec9b27364c4c186f512f9364e37c870f141d35de2e586c69ae7099433b887d146e34ec43d8d73110e1cfc67888850fd61d1c3988d7f0e521f7c0138b81075e0d241a383db01460c441988d7710c536460738c5a85731a5c6bd82b90191363e10b813305e5363609681150191362e40c882b097a2f241c08aee9b130f6423083f49b0f0ac416b8697152e35d43d986cb09ae04dc6828b9b0e422e44179860304221d2c3ac80a9000609141ed80831afe218c2828c5a9b0b34ec6a64d83848605846c0c28b04e90ae634b8115057135fe3a287470faa1ca41ed83f507ee35f61c083189af7042c08686d69af31dbc09f4d778a1620626bac39b07321b4a6b9c30b061a218a6b8cd3b0e8e1ca41ed83f508fa136c40c85d90da535be12183ee9a93032469d8c9d0e8e1d2c3e98d4d0eb235240544d6d8d2e12dc15c43ef82e214241f788629973185430783ab197135ae34b82b70bc21b526a6cd4d1ad3090c12287289a9b358469e8d4d173135860b8872907b6218c28e83f69aa734f42948d4d862e20626a4c3db07ea0fdc5bfc47d06310bae1758b7f1259247648e837697ef19845fb4d47813235160c0824a9a3b05bc5884cc7849e329615288ee96ff2f644774b758562337a175cd0313b623ac4b38a110cc60bac5068b751302097c6ab8ca51356009c68e86810d0615a42ae89ff140e0c542828b7f13ea10dc4f4865b06560d143f287ef0fce292c6848af50a7a067c2924b7f938e2654463890d16fe022c6634b7f826e0c54013825f019e1d6c3af8b7f146e2bd43be87cf07ee329c1a482f505de0f6c0b883b104220abc51f4d1d8cc6097c6ab8ca513561bec3898a1513ea0ac409b82ef0f961d746b08b90998f35741274ca58aea2d9c340868513ea1bec21d8137142a27a41588d0511360bba5bac6631392329438a8d1516ea1a0c2ba855d13fe26ac5038d49062a009c2828525109a212c39f87eb101a0d241a283fb065627a421b89f509ba031c486809f053a30ac18282c3858608aa175c66312ce23ac4ed8d1d0d0635144c0825f0432355c6a389ab004e34243f7880f10360bac4ff8ab5140e29fc4fa843713d20f5c195865b198d29fe10c825f026e29fc17a42eb85d60c544fa843713d20f5c6b083f69a8f11346b44d4593b634744758d4d1a8a28541628d4705fd35361078d470609351665286630d061a046a686970cc635246a289f5089a10dc4d589e9004e0c541eb865907ee2014407880b152e1e5c3be8a3d03560d245ce81870c0a095c15586d49a8b354c34b89c7132a231c2b1843b140e27a42ee86570a0a0f5c2598d450da62014421889f07ee34ec69e863f062e090c1228a2c9a3b23ac68e8a150dfe1bf46b4c2eb13e9359e0458a9a9acb02644864d63843206a2175c98105d635860458d5f9ab6093a6aec2a112950bae10c86631aae097c09b82f50f961e4c1758187035205bc1268d5b92963566150890c9a3b347410c894b13020a6c6a8c1810499347636586030cc623ac6a889810e3e097c1588d5705da33343e58a070eba1e4c65a8d1d135532d62268cb49aaf0a141268d558302252a6a6c9ff1a9a24326a9c9ab004e0c541d783490fce28dc57a8ca69aa324346a7c29d1519353614e8a989a8b12cc32c866310222a5c5a78d45013e352e1558c2a9a9305bc1268d478536252a6a2c69719be2cb45038cb713d1350e3c481929a83177432b86d29a7f138c30486d89a7b168c28385229a770f6423b83f49a7317642d1860e85730ae436b44ab863612aa69bcd23151934d600881048483061c0cc81a903b205bc0ef81e500de0902699c65913cd34c618b8ac29a5f2a8c3074c538092314a696c2a31a57026464c4d298042033a693c69f0b721b1a692c0150a5d348e152890a9a4302644854d1f854a23fa68ec02719fd346e18282ff0586088a68cc42104b5345e0c3809f04b9345633186809a2725c41bb4d119a2217144e08b7c9a230a9c2e2890899e3006c00c80ca885333c42144d0f85660ad43984d0d87721fc43fe4d0b95ea1f9a677c29f19dd331e2088cc7068d34263cb873f19fd341e5c281009a0b1a5c1588b2c9a072a34680c2a3054a23c267fc1b1035e05bc0c3825104b6022c04f80ca99fb04dc4814cfb84be086409b8a7f05e533e65468cf7854a242267aca8d19e70a8c4984ce384b2338c12d4af795ee183a678c0af09a6108a677c2a511e933b634b8b2c99d714442ab852c99d3022c673c285049d33960c38abe99c708240cd4ce1850a1b1a66fc697196533762b7843b0d0929fe3e788390f961fa43ae825f14fd336e5eb890299b315242a7820b0bfd335e3698a7b0821335618a852499a711f43fd4cd18b42333e2ea860e999b1a5c1588ccb85da332644d8cb2998f12b4662c3a509f9330e1d883a7193d33061428cbf849a06044674cbd849e32ee15288ca9973176440c4b2d8cb22cb265bc43b196b158c3424cb38cae177436a4cb1919e32be0c08b10995b1cc43ef832e99571fa44364ca98a0a14f2653c31517313296045890d053a04140088c0a994717143644ca1938a2df264fc4b1096e2b0a64ec023026a033a64dc09904a532660238104992f) (ReplayFast.packedGroup 6 0x4bc5c880c9019e044c08a80a1021e138c270847d000e0bcc10c83b910021ffc396881904861a640e48276800f19dc44187ab10fa2bd4443879710f61ecc6b88d93000e18dc31986350d320fdc3fd87f10f7e1ccc3ea831902e2148c30581a90516059c13640078f6635c43dc863d04ee09c43ee87fb03920a2c00387bc8fbb1efc14547b98f6635c41fb81f30fba090c39687250f721f5418c8d3d0b460a2c13981a50b1a183a3eec7b3166e218a0f9c7fb0fe21ccc3ea8243103e0c620b2c2650cee221c51d8165026e07cc135c211055a0bca0f9c2650cee221441c81370b1e221c39f8b91173633c443d8bd503e609aa2c7c3950732138a135c1371a7635c43a287470e961cc43ea87fd10561d642878d8704d61a6440c450f87ae0f6c054426b9a7635c41fb8d8710320ee418c84e30a0e130443180a304861cb20f9c2650cee221c39f8137172233c444187ab10fa2bd451d887b1ae2086458582f3050a09ac36385a10c1e18541cd83ab0e8a1d1c6a487d51b0a0c64577416584ca19dc44187ab1a7635c45ea8d731b26163c109851d02ca20641d5847d0c2a0e0c1fd416584ca19dc6be8213110e1cfc67888830f5621f469d8d710fba059431b86330c6a0fdc6c387fb0fe21f5418c850f03e6183c399851f038e06243a64d7d8426220c3d588870f2e009c1d781af03f2184a0f9cd3b1ae2361c3f887d50ff61efc1328677110e1e5c10983f707ea220c3d5873f10f61ecc18c850f0c26183c26e851f019206a4145808303e607dc136450f9a7635c46c387f10faa0fdc1328677110e1e5c10983190ff61efc1fa88830f561cfc43d88110f6607ec2ef81f503f20cbc0d4851f0c2a0a2c26c84dd04da10446a680c882cb209c10982650cee221c39f8cf1110a20e43cb887b0f6634ec0b283d707b61304669850e8a3b176c30785a119de1b1a287cd3b1ae21fec3df876d1a7635c41328733031206a40738d8282cb084c443873f19e2220c3d5887b1a7635c41fb8d870a3a059443182430e5a1c943fa87d50bb6184c30783af0b460c620b2c21311061eac44387970a1e06240b281a88a3b084c44187ab10f6000c12288630a1f143c2c585870c1d143e10988830f56221c3cb87f10fea1f5428786130c1e0ebc28d83188a1f084c2ef81f90a1e14740d44d7393961be44b7458f84ca19dc443873f19e234ec6b887470b1e18d434c87a19b0e20622c7c2650cee221c39f8cf10e9620ac3a380550f861d143da887d15ea21ec6b88d850f42163c12187288b1f099433b887b1ae2221441c8d3b0b1e0f5c2608cd310321d9c13288870e7e33c469d8d710e52072443d87b301ce0af413b4cd3875611f426f458f8ece1ecc69d8d7110c6361c07388190b1e36023d0c003048a35ca110c2650ce2194434b867710f6221c43e87b3152e28ec39f8a371aea33c415c8d7104420b5c15886d70daa363c6c487a119a620842f385e51afa12f441387671032361c31e83db1b21361e1fa838107ed35f66b883d715de0fd41c08d698e5e209424348219b121d143a58821105612f41eb8aef07ea0e042434cd38562363c6b88a97057233c46c347a18ca21a5c6ba86cb0ce2180c6b585d90e421d1c3a584d71b15088613286510cee221c39f8221193a1e84277c2650ca219dc443873f0046033c0348067009a21f451b8d7110f633c444187ab0f2e18540d78613036216142ee815f09de091466944ef82be35c434b84ef19a71ca43bdc787032513be0af83db07ee218c0c9851f0ef61e1a110c4ef04421e863d089770e1a25f23d0c7110e1e27c2110c2650ca219dc43e8a371ae221ec54b88870e7e0ae467886971aea1ecc69d8221172203243d082b70daa33b40fa85e51a9a09dc31e8243048a0fd43998cd29a9b34ec5d1c08301521d543b380e68f4335c434b8a971aea1d1c6b48765952e35d439887df0e961d6469d88110eca02a41eb84b30822218c3698537065d1d963a38d7100060f6c6bf83f710c60c5c283881884430994328867710fa28dc69d887b152e221c39f82b919e21a5c6ba87b304420adc36b86d509b6179c0fa83f50c7a0f6c62d826f01ce1d943da828a84430994328867710fa28dc6b8887b152e221c39f82b919e21a5c6ba87471ad20994328867710f62a5c443873f05721a5c6ba8cf10e8e1d9c3a287b50f4221f451b8d3b1ae21ecc5d183db01ce1ca46c187971b02059c11081a8974734ec6b88a971aea0fd4431847d09b620642c586d289df0994328867710fa28dc6b8887b152e221c39f82b919e21a5c6ba8af50d9635ac3a38d9b1b3e2e0c5c880cf004235a43a587590e8a1f543a386031ae209943388ba30e4213bc054872917922bbc6a68d7c89df25b404f8d7100060f6c0518d7f07ee218c4ba830f0a0a10d44bd833306a213bc2124d9f84ca194433b887b152e221c39f82b90d2e35d46788d6b1af136766c484bc9a9b35c46a6850907b2218a6cdc65104ca19dc43d8a971ad6180c43e8a371ae2221c39f82b90d2e35d457a86cb0ce2135c5bf8721053e32026b8c30b060e0fda5bfc265172233c43a287d50e8e1a5c3288d851a922f245bf8aee990309943288677110e1cfc678887b152e0ae434b8d751ad61d143da88830f5621f451b8d3b0e8e3204185828b0f6618f43b383db01ce1e5c6b88d831b35320669d8d7507ea))) (q (q (ReplayFast.packedGroup 6 0x2a5c3288d6b110e1cfc15c86971aea13bc43e8a371ae22bd45bf81371a023204649893285772f54123cd010d890906543841283bb0864499400785d6001c0ee850f11a207744a7871112ba099437c89690ca219dc43e8a371a76221c39f8c9d110a20e457a887b152e1c3c4b1895511620a7c12082bb0426091c36387650e8e12dc0978d3e848f25544a888b112ae091a3b2c93112aa25442d085cb12be34746a942bb84ca194433b887d146e34ec443873f193a220c3d5888510721fac57a887b152e25544a888b10eca17642f082bb096e04bc36b84e319a622745c186330c6a18143fd87f501420fdc39987d90632254e0b885228ecb1b54307868918350aee4aa89511162255c59b85a10d8e091e344869f0d421b5436b83770bb20de464f4241929e0a7c388895d04ca1be44b486510cee221c39f8c9d0f2e0aac1208247041e0bea123c94f053e091c0fb8bb30351091e4aa88b10575090609781131705077667988d103ba090404582531a6a23ca120c26516b6221c39f8797147621f443d86510482258c386895d026e2e444a980cf1736258c6168af5146e255c12381a51262171436386470d3e1a841bb83bd0956257c5cc830f072201244794247813e28dc4aa88b105e60aac15982b51a1e298436386410d1209743b28187010a091c0b181a894c31714498424184ca2d6c443873f185a220c3d5887d146e21ec54b86510d960b5c4aa8951116219c430182190e42135c12082bd025a29842d086c70d121b5c36a85e11041298632886150c1e13742ec85e10e8e208440c86950dad090610c826516b6221c39f8c2d11061eac43e8a370f2e21ec54b82d712aa22c415582b3056a29844ab85a10d8e1a8434f83770d12190445889550c06194413288f310421b4c2ee8961126209040248d0704b9298615982190c2a183c26e85dd14c130b60118133019d298615a82191a1e1cd43c48803076e009c5db87dd035d07764b486f70dea25744b188d104ca19ec44187ab043204dc5218285057a2f544aa88b10d8e16845a9860f03f62984045825311e604140ee893094c309945c1811316dd001e0038a6096db061c0b781a8966f185465c83b50e8d298653088ce95b7022c64c4a619a5a232a40fc1b1035e1e243eec15f03251f6e6c483f50f87361c6b447bd84c20abc09882bc800f001c3dccd0114b51ed64a0818313d91d8e0f886d48ec311dc2704637815203322f6c01b00320332287ccef14b508860b7825282cb0a14129408382ca1f2a003c2eb04ca08840038023010618dc2f6867b02661d8a041c2650ec23272003c265000e143c33d887d0c6e28dc04185ec8c6f1be438889f68bdb2b6c4c1450f86ba283c38689f686bb1bdc37a89f08107099410c867b11061eac0b0808305170e541cd861282c30994157812d0579020e132867b11061eac443873f0f2e28ec43d87b3043235c45ea808306ba361c31e863507b60a2c0b082ed050a1b1c2d0861509bb0df41bd83fa82c333c415682dd0e8e1d9c07382750e5205840b381a88517099433d88870e7e33c406482bd055a2db4287408384ca19ec443873f19e2220c3d58797147621ec3d982191ae22f54041863d0c6a0f641ed828b055a365414286c70b42183c2ed81f50ff609dc3b680e68517099410c867b110e1cfc67888830f561d143a5828b0eb2143c5c040838f6608646b88bd507ea0fdc04183670d36119426e82ed050a1b1c2d0860f0bda07d40fc8277035e090c12280270e4a0a2a2f6cbd50e8a01543bf828b10ca009c18a8bb70bda06bc0c5817289bb086415687450efe0a2c0138315176e06bc243c15f02e50a2e3fe83b70c2a168468086c6810708642438083104a183c3a585a119c23652041c487104a1d2c2ed872e800f0994003880d1859001e1458bd504ca35c469d80070c6218ac316862f07ee361c041812f09ba364c33d8b8310f6221c43e88830226043c3d9873f15ea1eac13882771722033c14286c70fba16843ed87fb0632163469e81a50c1d14762e589fa89bb099409782af057a2f5433d812f110e21f44428a3b0e7e2bd441c82f305de2e440678d8d034a0a1427186c7077216844008523071f1f6418c42bd8432298433d428b84ca35cc09b858f04d720d40b2ca830cf5020e003862f1b0e0fdc32a8d3b1ae2135c041813702ca09ac46486f5118509ae1328761026e09945c8867b110e221451d883904d609b63a2874b0ffa20ac1dc84c109c5059616b86550c5a193c5ea82650ce2180c10c87210cf62e0c521888710fa220c00d828514761cfc57a87ab0d8e0bcc5c885a105560ab46cb85230c1e1d1c0b785d510321bc42c1816506da17341c788f1127e040426780ee82cb19541d0825301320ddc26689008107001c3178d8707ee0fd432986550c5618c46c982650cf6220c3d588850fd621f457a88870e7e21ec3d98d7117aa059404182130a39020e678874500aa1d1c44087b50faa1f0c15e808311120c62041ccf11a7a168c0b88729051609bc138858d0106183c0d280ca82cb099433d88870e7e33c444187ab0f2e21ec3d98d3b1ae220643fd87f10e8e1efc3ea8d7d0632059426e80c91a9a09b4145827084db084c0fb81fb0352147c30741658426184c30a81f90a3e06a2003cd3b1ae2099433b887b110e22143d98a3b0e7e20e4678816500a2) (ReplayFast.packedGroup 6 0x30b467886310c5e1954329826f07ee0abc3a28d9711021ff401383bb068d289e4fd89ed0e0228023eac65105621b52084cd2d1b3604244b98a8f0d22099433d887d14a61ad449e85a913a618ee14d8a988447010c160863a843726c415582fb18fe088a084c2650d2219ec43d887d0f66294c2ed810916d21ad435b85a508fe11ec10d808b011a289c4bc89b9120a263445f89431a7a1fec08280ff0e66038c12187d504e1086e10d8a27944e2a6469ec29d053623c2605c0991205289e49989538f0623d210dc2650cf621f451b8d71110e1e5c43d8a9712f226e44f687fb0e0a1e1450086511ad60ae410d8d8a900325ac45989790e92254c29047d5855618ea044c69104ca19ec43e8a530bb625bc4bc85a910021acc23d80888c77302c0ed82fa82130a143b88a990211176e24185ad0d65121e1ca839909bd084e185830707e5042614282650cf6220c3d5887d14a628dc43d8a970d22369408482130b5a16943588dab117e26344dc82650cf6221c3cb887b152e1fec3c285db13da1c1450086511ad635ec6bc821b8046086c0d784870361176e4c689b90fe21f5443e8a37025e04d46c58d7d1b51084e45f898d13721a44359847f08f6120c4f68705140219446b58d7b1af201a45134109850a099433d88830f5621f452986910b521acc23f847b0906368452d808984ca19ec43e8af50e9228dc443873f110a21ec6788d710bb6084c10d8d790212041c5c080cb034a148c69e85290c7618b431c808903e5369614282650cf621f451b88870e7e20046d285ad0b4a1ac46d38dab87b2296c1fa4da7931a26e43f887d514b62e446d34da994b6369e18c83fa9b4b20044c689b904ca19ec43e8a530d221acc23f847b090627b43828a0114b6099433d887b152e19446b588870e7e17b444187ab1722033c15c802305d6289a6d1c7fd076d2006132867b11061eac43e8a530d2216a4359847f08f6120c4008da1872a0e6c306480184ca19ec43e8af50e92221c39f85ed100202341f88521061a254e2838a2c9003099433d887d15ea1d24443873f0bda28dc6b88da08e9314244a945db84ca19ec44187ab10fa185430780690bb604240838b810e920eda3b8c933050a351404c88f48e932004396824507b61d222edc13f1af21dc42ed88189b43099433d88830f5621f457a88870e7e21ec5c88b83019e008c6d08213034a148c69e85290c5a18e45618aeb03e5368630a860f076e20043ff87fd0e5a206405085db0e89367e28885590a59366e0b0828704ca1a445b48d9393a623fc49e878383062ff20b0c28704320994348867b16d20584521888710fa220c0998a3b0f2e1cfc51b8a530f56365435a86b70b5a169423d828b1b2203040d781b1003a057c398878302e536466788d711585363e49c88af126a2b0a6c5c9b9131a22fc5614d2d800e34b26c2c6c90b8616d46c1c6a1123936065eb88ee9a5b34b44964d7395de02a2696c8ef1a5a24426b4c24307010b0e18282c305fd358614e8a5a8eff1dfc0b94d5382661cc2646cc8d0199353626384fc9a93003c0f34d1d8996131402e8043167d345e2638a4f14721bb2003c0071a23356c5464d078362057c0d742b9910e1cfc43d8a970ca20ae2670c58d03992db65b6854a99a7008c65cc193035d324e43e8a3710f605c41c08d60991f01241c84c8d9a2e06ba640c6530a71314e0c6853a97a302346b7872c966f34f46a985ab10312bae04680a117051f5e16282568f7b027c390c669058a0962388c18319351be62d585a30a3e1fec39983db011a0fda244c16f19350e06122872c85d72f441db408793920dda003c2eb000e23740438d1f13622df449e40879a3e021a13bc13705dd021e4ac8087127a1b1c34f86a111fe314c0724087810e274c2e5893c810f24f424489dd0ca2099433a88830f56221441c887d15ea21ec54b87b30b4226bc4c388b90b8a17342dd89d71ad6021c4b9871113a235b4072845f166e086c3a387350f322ecc69e85230a521fec31d850907020eac0e684df0c1a13943688c8f169503964d88376810f1944132867510f62a5c6b588830f5621f457a88870f2e28ec40887b30d2e19c416b82b104322dd43908aeb1b1e1b5c30a8d3909ae04b43a287fd010e2edc294837b076d021e3a5882b0e8e1e6439887890fbe1a5c0b8872d0326073412281af04ee009c05d80e5010e0cbc20a84bc891309944d789b111721a7437c86f70dea25cc4e889d7043204dc3de867b057a2214441893d05560ab441c87ab0d8e19a42d085cd0b762d4c30a860f0e8e0eac2ea87d70de212b4270848908be0dda003c00719612706350869f11b60dda44ecbd50d890aee291862d0ce9001e00382eb057633cc646893085770aec4e047a1913a1e824e0cd0113812dfe1e084fc96bb027c5ff4a618b8a17343dc49c18d921b1434f86a11a22325a44ec5bd0b921ee64e083768f4327ec4dd8b5c8a3b171428e47658caa2d3a387c3c509f9143e4a385bd12850c0621a897485770aec3dc830089df008c0d843018ca2099433d887b152e1a5c6ba88870e7e0ae46788d6b09de1cd4417874710fa28dc44187ab0a1e1e8415582b11a021b242d0870f041e0c043b247a19ae235d436b86d51b1212f42ec83d70f411d9664981dc8e1f33c439a88030c2a13741db8d791721143e132867b10f6)) (q (ReplayFast.packedGroup 6 0x36546d6848308f611fc43e8a370e7e1e5c43d87b30d2212246c88db301160fb432882b101fe0bbc07180b5000222d46da41619a5a120c23d847f00060224132867b10fa2bd4084816112de25ac459897d11ea25dc49982a10296022c04683f11786094c4bc816f0b4e14940edc7f50a121cb20b0c48308f611fc358808904ca19ec44287eb10fa28dc443873f147621ec3d986911b5a36546cc822103b60a8447d88ab11ee05842444221890611ec23f86b10f661a4449c88af126a363c0b0c7310e96161c2c485a70ed60584046872d01ce0bea0edc2650cf621ec3d9887d146e1ac44438a3b1b5a36546cc8225090611ec04488850fd62bd439f87970d220eec1c9808b07e22f0c6c58221072a0e5c4df88fb0686094c082899902de076c1e28aff18c626f2110cbc31b160884244c8ab11ee2b0a110c0ff01c6000418682210a49000656187fb0032007400085ed0f3e06bc0e682e304e50e4e132867b10fa28dc443873f1b2226fc47d83930e22362a1c9c2650cf621f457a8a3710f6292c408839307d612245cc439387320e4c1cd8397146e0fdc26d851b0c6214e420889bd1366144e2f98d1689b728dc1fb851b062a18fc4cc8655078a35344d943bb890611ec23f86b10f661a441b183650b0e16242d38161011602345e18905117e03fc398872d01c60bee121827482c31ecc1328cf107761cc43a5876b02c235a44314225890611ec23f89b51b4a36bc2d38d7c82c318f41ed87688113058449985a912a625e2001c2650cf621f45298af5110e1cfc3cb887b1a5a1a4408486b50d660a14143847f08f6120c4b7896b116624cc47a8977100202244be814b13061944001414b92e2099433d88850fd6052c2db8225074a0f144b6802706920c3c18a89790306144c298422589fa31841128d1c8297099433d88850fd619c40a584fd09f60e941e283c108b625b46898667004e2e041a383e5013e0ca4216414b898a132c6898049167d0226132867b10fa2bd452986910d6a0a1c14286b3090624cc23d880108fe23d438880888213042417d814a88d30a8449842fb92620a8447942b7826e0bd210dcac3025a0ad417741f384220acc176414b821204fe4798d2b12610426696810911ba04fc6a788ca827f234c130867b11a60a1c13088d911522354348887b110e21f454b8a3b14a6365435a86b708fe0e1423d88e1027e239c38088ed0ca20ac43ea82ef05da16146bd8217158504fe46982870d2221f452988cb0d6a16a4088c8cf0f06238a084c2651a5a1a440848111130e26bc4eb867b10f6221c43e8a970e7e294c23487190e0627444ee865103e62a3c35b838508f223fc14e814b0ff624f414e89b1027d052e3488585127a1b4c36a84b30436273a09fc13f046a35b44d789b11172327439a82b70dae136c0678021004e26740a582c105f504fe045813e88d3099433d887d14a6221c51d887b152e26bc4c388b90d2225cc1438d951b3236b435a86b70e6a0e1423487fb08f211844e8870113ba19441588c3a88d325cc14386910cf621f452986b50b4e364a088c2650d2219ec43e8a5302222a3c35b847f151a0a746418908860334f454642238b620da442f41f38d222a3c35a413f84460412088c2650cf621f4529887b0f661a446cb897d12de25ac45983010d6a1adc23f838508f623d44bb87011306194423487fb0eda013404683ed0e66090c431816b04ea09bc08880e6809b0da442f87f510321944132867b110e1cfc3cb887b027e013401180cf00ce341c0d781f30b6111a62d389330f0625e2180c8b312d625bc4be82650cf621f457a8a37150621ec34886710d5e0a1449988f50eea1ac43bd89790b4e16bc3c289770e02260c3288bc9011602346b780ff0e66038c3fd83d907e611a418a84ad097225b4180883a9793099433d887d146e221c39f879707ea0f641ed87fb027e1ccc0118d0700ce033a3c2c96b12de19c426b871d0d962b6c097c2650cf6221441c887d146e221c39f8d3b179232745ca88190ffe209c1dc84e509be04bc260477b850a1c423bac933050a22cc4b5896f12fa099433d887d14a62bd4443873f0f2e21ec34886b308fe11ec24189770e02260c32888010007000c3fd88190fea1e1409f804d0046033c0338d07035e06c40b981f38e5a09141ed88630a0a1dea09fc819104e1fec3ba82650cf60ae4328887d146e221c39f887b152e364409f82b717222e0c36b84bd07ae2bbc05181f2900325bc045808d07e22f0c400400384ca19ec47a8285116625ac4b788870e7e1e5c0018023019e019c24481b08007099433d82b910f62a5c3288003056e324e2f286d48007099433d887d146e221c39f8d790e8e1cc45c88b830fa61d5c6498d7f0632000c6b94c9390fa2bd42838c930a45365e43e8a53146e221c39f8a3b10f62a5c40882650d220a1c6ca86b50d6e11fc1c2847b1b2e36646d48dad1b220fb46d78db10e0236cc32882b105de1b5c05a8db5003e22d420a8ac09b6b21ec4088ac3107e0c2420a4db39192265c5614db1918626445614daf917a262c5614dad842e36ae09982f49b530e6c4da89bf0faa1c044e54d978d2216142d387d51b2e36946d38701129a0a844874da792120a844a34da592060a844a04d97944e35f46cb894d0e22243a6cbc70112121c444a34d7d8f6a302c12943bb84ca) (q (ReplayFast.packedGroup 6 0x14e26f3c60918821a4c36a4c2f884a30bc0948c7e9bcb05ec0df4a7d84ae096c155809f14fa1b626f1c19704b536a66d48cea9bc30f845874ddf8842153a6e9c6931ba51f8e3f187df0e6a343c2f086d89bbb0f5c2084ddb868614e46ecca4b0fc9375e159821505e535be6b783429bab0a9c5eb41cb8e92072a201c3e10805374e34a8ac29ba3023c1274dcf82de008410781bc9b9b14543264095812a101c00680dc9b9714144af4c41876a31026e4c6631491149e31c85269b8f09dc3e38811152e104c31a8b2c9677197c59d4dc58cc6294240bc505102d36c62c98db09b87197c2b286809b832ac41794dbf895a1b9a6dec3af0c252f6e32f844717b52ece1428bb2952b04dc54a4dbb888e2b52427c84f0a7136e6049824a902f204c40b8af50efa1ea42928345034214f26dbc53910ae214c3f688a1082236d631a89709b6728dc4094db1841a17f26d7cafd07e52ade3848443092e1a0c3228403002a2ada6d4c0170a55367e3838d9b8ad234526cbc0150a65364e3838d149afb1fb442b4d798cc62e3a6b9c663049e1afc3414d6f8efa20da6b4c25f04322eda52dca5b0dcd3586525853c9a9b14442a74bc7978e0bd2695c13105dd29ce1438a729a3b15ec3424d1b8f561f3268bc72512653376330843114e93276104820b0dd1320e18a8b9515fa14a2640c20303ad2d8611e8b6097a70c54282865b0656302457788051016292c3be85390c0a0d0a5e8c175051e09325e4c33f0c252dce09380b08e9f14ec29c818d0e9e0cb2048c49901221012587c403147f005420240a5814a028c51f4adb863e14bc325840680df01bc59f4acd8da62a8c3064ab982ba2ace552860e94e70a146a8893094b7175429c4a57947a225435a49718cb212cc36949538d6a2a943064801819a033c04f808b04b609440c3816f034d0fbe23f86b71126211c404888d062a2e54400878507e616bc2d3863d0c5e0f6c3fd83ef0e65217e44b883911262024446881108fe02d462f8d61121d20ee14e824e904b0fdc53980ca90030c543eac5210c720fca3cfcda519b51e161ec847b039a1ada3bfc56f0ef7113458f4779959a137a3bac66119b91db604c89068ed3026447c436788fe0d9c3594753872a0e5c1458cab068d1c961508a8c8e1f0ed409a8ac488bf097c23f845e816b11fc1eb86590966301420980b509c114c637f8ab8890b11fc35988931012211c242451388fe0ebc359834909b71fa44494485849a093c0b7808b0a4618e460244699012211c294852102de18e4125846581160fda231c47f14ad117e3488287026e086455986b6872708645b9438194a61ada1b3c89310120fea136ca5b18090736449813f90120fca088c47f1889041e2888a5c800300044798469020d04260218104820f04fc000cd2d0212000408388db06ce233a083c8dd11a60a1c34882610cf621f452986b7090611ec23f88cb0d6a221c3cb8a3b10f620443d9811111ce041c13681898542233a083c2611b2a236446a87fb0f3e0e04157818905de090c0e6810704e50e0646c88d51032209c47082611b2a22a4561805f042e0bd4176806105560ac40d788ed097e061c46d866904ba027c3b288df1a2e02bc5874189855e0624177426d8b4e238c38888ce8223232c4698261050e1a445b4811080030424000826d136224f41b3c29b1a3509b600081091a5a25cc6cd826512e60a1c4eb867b110e28ec6cc8dad1b2a1a4443e8a530d6a1adc43d87b30702274c13289730cf6221c51d8d99117226bc6d68d9500aa217c2d0838510f62a5c49e85b103060d9c2c285870faa09b40458bc3054223fa136c8b9135e099433d8887147636b46cc8d950e96209444288390e7e21ec5258485135e22e413281371486033c0d18027133a09b46cf86550a7627521c0c8b9135e01543ce8731070a0a1c4c386910b4e2b0c23c846308ca27441c983810777090c284863e870307341c08274872726c432886550ca627744e7851313a900061808000857309141ed863e844b07e40f881a8838f060c2984189820e09c2097c1f10fe5022631c853c80071c943bf400184ca19ec43e8a53146e34b434881090006022400086b7050a0a1c4be88f512661dec4bc85a70b5e04bc22f83d907e60fd418a808b12da041407f804901c6344c3bc84ad0e1e25dc25884af130625d4333814b8be21a94373412f916625bc132867b10fa28dc1098af5110e1cfc3cb887b0fea1d5c0c4812f0096008c0a5808d0e5a35bc683865500ce18da0a5c02307f6033c28f8067036104be132867b10fa28dc109896f126622cc5618adb12fa25bc132867b10fa28dc10982b9130604bc0a58976831328dc10981c7011a1cb412181710a1206220e3ca3704260fd41fd863d0c720f6c28f872d031306240e3875284432f4c0d4416187360e5c2818511190226f2026c18504a50006696848308f611fc001808904ca19ec43e8af510f61a440b0800112de25ac45988f51266260c328822104461fd45e8804c84430a842d3871112f10006241847b0d620224132867b110a1fac43e8a37110e1cfc51d887b152e1a446d68d951b32088411280010542243c24485850fa9000634882650cf621ec54b8225110e1cfc43e8a37110a1fac04486b1147636b46ca8d9904420eec000422587361f544e5400184ca19ec4438a3b1b32) (ReplayFast.packedGroup 6 0x206e2bd8e248cfb382472b867d1da2206c4738a0f0cba1bf471789f113ae0a0c0ba894685073ad431586911db637ec25682cf15f62f44615812116e20a0a40dc67d1da238245b38e5113ee198c71789dd10363ad412686911bf60a44487481b82ea253233eced30cfa239c38388ea8cfb15ec58f8ed30af61dec76f8e09088e19f4766881b0e0e33dc50b481b9d7604dc4868ee3103628ec74282f090370f5c09b84b30cb215ec407881b107a229c5a7841109c6341404f80b906520e946fd825b15de0a441878e8104993b8e1588dfb1dc30a4450b4edf93ea1c1c4f84ed39da6382276ec2e115593b6e09b8c5e9da705ec7694ed99c4a237276bc2511dab026c4654eb584a23ad41264c5f88fe317a769c57b0cc62c7c128824d1c5e11341428c0b01161a2c7138ec3813223fa704ce571d76237c3318e2f139e395c4f2870713d22d9c4ef847f1ca227ac3458ec3026e26cc19d819d1c120934128828501162ab458384b70f921d6c41982f109ca0aac1598c2b013e031c0328a6a9c1305d43318e09127d3aee0bd8eba9da33b443838e5114293b4650686f3141d317e27088311066204451b8b4f0172317a767c5d50a993b364ed870713ad29f61eb8a7c9b6b252c379894c94fb196c2598db50bba061c53e4ec98a0a16a47648ecb811637e2764c5a91d7e212c423880d11263a6a424c5a910923afa6dac5dd0cb232246da8853013e228412c82ab16ad3b1e76387150e162832763c97d0e0e260275bceb713061bec4be4ec58e261c5c4be47a78f4e1fea6d9cdb3169d3b0e4ba871513c9217e23f82850dfe217c6338eac9d831bcc3404ebf8b522d5275ec175119d3aee107857b006a071275cc65719153ade37f8715141d3ad61428eb38116389a758c9770e2a27c2757c9730e2a275a755c6851d561a02756c29d121d3aae226871e9d530a8412543a387460e843734ea78cc225d45b3897704a2022c126828515c226043458e2712e6026c47a4db589661774644885710a61fb44508db508253a963a5876b1586039c34c827092cb0a4c14f8965056225fa70bc6690cde284c25989e6911f04dc12f8b9082430484058488b898a1a9c37542df8d16195c2ee815d1572223416f888a8dbf11fc35b45ff837e01d40e041c39b86065c2b285470bfe223c30d81c28bff145412b86df0bfd34660cb8d191c2d2c4e51b8af51731223e0cb8565111e385c12d8257024a0834016805c884315943428dc3032e223c12d8257024a2c4c2108e170dbe08343e2805d16c200b450d4b13832e096c2b28685157e03540bd8b129b5323f41bb4cd98cbe14442ab8cd90a92164c6d44ea38d1619642d48d2f0bb2178435a8e0b111a0ea41d98a9718e21b5a750c65f0aca1a1274fc8531142215c3f68659082218d43694db7865619642598db70c6618e466b45518cd6159c19985509d3b1a8c35680869d3730043594e99858a0bf274bc68d0b4e1ad274ac3f70c721482422c8450cf1076e28381da908b21142914e938156037a748c0e102360372747c1970386038406e811b16c13a363c487309d1707c40f6853a820f15540834e89894a170c3634c858bde14546424e87847606fa742c285142d3a0e1188b889d0306d41a94e7f850a2f1273ec12b1705310e2aa8c42811302242084e7b8c4a1bb41e584cb00b939e60558b149cef00241284e7588621a12739c2310c4139c637e8bf685ff15942bd8336844f08e4113823b0cba1bfc16382ff07a21bac37686a51b8617f2424c84902b92c1e5298a3708fe2c1c6024e6f913609da65bc65f196d39b609b8e6b88fe1382734c137165a033439f88a69ccf1b5c56584e09ccb0cac6264abd81362af2697cd2f0da9398e0658e61811a1ca272fc47b158532ae30a8cab069129a61508a689cbb0dec5614e5b996617746974e5994a61e4272bc6611c11395632e86fb0d01394e4088c4c9a17148468583429ca3197437d8a489c9f15c43424e4d8c8a101a725c6b70d6a0e1423c87f48cff197c33f4e498cbe155c3424e47842e04e417a4e458ad21a1a700c5dd1c01390e18a881494a3197437f8a509bdf19746f74e4194a6204a39cc73909bd38fe25a84af158538f63d4880a975714940458baa959f198c5674e3b8cc638e62b8868097e32fc435d4e378ad21a0271ac41f04b138160958e049c23257c0be8e1087bb0f7425c86590bba0cac66b4e338aae14446d44e3185660ad45614e2f8af638aa716c5a51c59216610a8859158638b634686b49c57111c3424e298bc217645614e2787ae303623f8c0c9c4b111c58f4aad955a1ada711c40d157d388654b8c3a9c3f169c5614e1d85de29b40664aab95561ada70dc009002607025a1c3af168538663318abe9c2f15942a84e158dbe083416a4e1382f63846128809911e5383e04e8be0818b0d0406283fa9c1b061c29f45138b520c541b380c50a25382e2d48bf29c1310ec68e4e07886e2c7a702c5a9075e2e9456288391095380e2ee82b3031a38066598dff952614fa040c081014d1b8605684250dc209626fec6b31556137a6fdc9310e4a23ca39cc73908212f9632b85dd17c92f9e32c85dd17cd13a62748b0e9bf30944127816f050a148c6fbc8490d7537d6331825a9be729ec20b4df182de2a9a6f7c6ff0d0537b66be84169bd70ebc2714c59952e31626f4ccb30c66))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc28b824d06de165415284a70d8102fe05f841683732f8432e8e810d3a0e8c6e186830d020a7c16980b104b606ec0dc8a39013a003c22b83030dce17f41ba859907ce1932181c4ed09d601fa14fc65d1d0230ac5b9859a847323f430182c50cba3a042cd83a10d020a7c11c81b900ba049c12a429f858a166c32e86830606309471a8ace844f1ae44498809108e1f52094c8fd0506235c32e8e3911c629244738dc311ca0a7c674849111c20a1446d822711d61a7436286c317e2168409488d2844f23f414188d70cba38e44718a4911ce370c472829f19d21244470828511b63aac12788d3013a089c46e8e0506091246282865d0d06110c5fb88dd11be302452d85a911d50a7e47e8dc311ca19743418a4911ce38e4471828311ae177c475869d053e234c65d86c50d86168409488e109ce1bac6d886e682531a74282865d09ae0ebc6df8ba511ba2b1c24888df0cb60cac42785d50251213e427860c9b7f0ebc4258847107221b430a860d05d217546df8dea94b70cac32d83d7062a1a742828c0907ee168440286c11496139c52d429f91b60a7c5f8c2271d3104a637486e7025213422efc8fd0cba29244738e3911c616a46e188e50a0a1a0c14188d70bbe23841d78bf111ba2b1c46f865b0656373c35a86890c6a1a446fd82cf0dd61ba425685d5082235f429c4dcf8b5214144468893112a292c3f488470f5614f41a38ebf0c2a061c6e74bf188fe37dc5d245df8b52141446a88a911b2110c5fb88dd11be0c545d283d70cb60cac421884b108e342c4088a4b101a224c1d483b3082a104429c83f31c5a04542ef8e5e91fb1bcc37f86fb0dfa23f447588d311ce23845f888e3178a06244654bf18506235c5f88eab94e63a9e5e888ce97e316a45f888dd1daa2f825f8c3af17e1313e51b8a53189d2fc623f8bf10d760ba444b88391589352e2d4865d157e061c32d865d0a0a352c29e809f10a2096452982cf053b0a7435a48fd91fa0a0c755817b04a21bcc6b282510116093414286fd0dfe1da4758809d18160ebc47a8ea711fd3ac604c82509d5f16a435a8893108e14142908313060e2e9444a87ab1b42225c41c83af16a6254c6f585d70bbe23fc45584ad1c7e33744804ead854223e23b4c76904a13aae37d89a702f61b2c76885710df627ec2b28a030dfa27c41288a77013a275c23f8bab11261adc3488dfb17a2251a47ec28311f93a9e09b8ac5160e20ca47ec17b11f92c0e4a18cef128923f632e82510842027432e86850dfa115c12886fb1606026447e4e81832a0b4412b48fd8cba1a1437e845704a2093470d819511f92c0e32e82cf0836107c61548fd8dfe1bcc1548b031d0202bc47e805c9d0330ac47e8a389c5f369c1274e1594e62c225d5c505062a20244238bab1729352e32d85a90a0a14f4428885714a61fb435a8635082933be2d48a571d7d106e35482cf15f6095c12c8195083617f42cc864c960708bc0168b029797065c2a5825704b62dde0928e1490bf195c2ee85a90a62183c155886904ae292c0c38c888a832a9435941678a0a195c525868b15861cc42d385e30b221e242a08167031d05fe32b82b30bce1b5201ac03502fe0712146cb4918090a0e141828d11d619f665d8a16851b0a0c2bd828d0ef62382298c68b0b52396a146c283051a23b472b88df0cfa15ec76c84b30cb20f5c17c880914f230145a7808b013e093c1428d4b16ed0be623f84b30d16224c41a88a10d66137c3028970851b395c14188df0af61974717868111ba1bf437988e1051a23aa14ec6911bf50a364658bd7052237ec348817b1d690a0e72b857b0506198c58f8e2f089a0a3429889751d4e25cc4bb8a17050a3a04045825102ea24ca146c57b0cc60a0c33e86030d960a347558cef142d0a362bd8b1f089a34543318e2f0cfa395c5e58a17053a0be42108259013e240c47f828d1bf61a5c42f89e9140e196425985dd169e29ec369485f853a217c48040c38cb2030a753c983130219747604e819c4e1a446fd8bd1126514c62bd853102f63ab41264e098132206a061c4b301850a0e14186631c112ae62d48ab89c1338bc664c8ff15a31c9449e42838cfa3aec14186630842395c68e844d13be15ec3408137151a2b444f4847f050a0ce44f18cc904a2022c58387c90eb620cc1788ac505560e9412c809f018e008400a8352999305bc0be8ec913c12b4637989eb050a0a4c6fd84210d2e0ac466489e2850715ec568865d0d021bcc1418d59929605d46ac824c99ef0054128428399ee2b4433e8e571c1216a4740817505053a064a1817d050538265478ebb19ee11fc09b83d70d76226444988971476202441c82f107e62b14155830f074a2b4432e857b19ee395c1418257032e06d419c83529b670a441274cf795a215ec32e86810dfa2ebe6d28a1695a30b5c33e86031d7615ec5688baf142e0a143318d1d1d56113414982a51bf6108467e8697056227bc664ccc905e12ebe33189f7089a3472568c2d70cfa180c2bd8ad10cc62ebc7554ad18cfa04dc16b86031d7615ec3318eab142e0a141498dfb1a0a0ac45684c5f8d460a4c13f481b82f6092a33ec57b1a2a382433e8eb71d8e3b1432c8eb10966206c38a88d301863abc2238e2f02f63a9a061c3d718be030c05e8db31809206e33e8ec51d623adc763868b1c1205ec40d8eb513ad) (ReplayFast.packedGroup 6 0xa4c50b4b938cc22e4a71ac261182138ae384849f0d8938a620d848500b93886226843706692d564978927125224ac2ee8b5b186a183a57bcaf716a9385e09582f29c0b023c1254e03817606ba6fbc09f170536b66e78dac9bcf114427c4dcf8cc62dea6a1cd431a1d368e3f88da29b8f177455c4dbf93fa282c2d48a109b670d641a88563067136c63458b2c9b5b0cd42a94d7f8832281a4bec97712fa25b44c1841912f5355e4f285a913c135362d485289a9710fc22983349a331bcc34e838d8d860e343624ce98c561ad260aca1313e61c045054025804a305264ac08d19291e5633d8795176d0aee4238a8305752bde2ee8af6913b127c44e41e38092078a66bc627070e1882216c3370859330e54186789977011c0f34cb5950619ca64fc6d703f61b4a09ac1350046033264cc05510c9325e51b8a531d350f3e2bc83ce8d5b1ab4642c0eb04fd31c63a58759015131ae13b8e210f8d31063458e9702ba1adc2d78479158530b601380cc984b098433d4c09811e36ca5f8c99b19992e9e2ba8e2a96bf19945af476f8ede04f25cecba717392f4e33086829777203c42683f7112214925d7c7eb06852eae2e385b7010d177e22885de9753192c2954b59872a379a3edcd710fb52b1632c8ac48173196c05c4b0384be2eea572c65515c9273633789cc89cf159427349c98cd22722210c66d0841174e35486a50d4e2142197c47f0d161adc4468a9712e220441eb865909661044449880907e6225c41c8c6b165a07ec5a781130736006c27084df00d21cc43ef832f06f61d143fe85dd0771173e2e7836f0ba5216610e8858960335c46bf482187322082400c66310011f6e1cc87da95e7195c7014ae38ac23a3a568c7011cf52b162598dc68d73196c35c4aab8732330a54fc39b1c5129861ca8c4094bf0e6471f40a58036029252dc39918e1295632c8cd694930e6464f43dd8d2a0f7215ec2610579122647d8488800f067400344298cde10a2437c8ad10dd273621e8b5893930b4c61249c58b8e3a0a11fc665047d1e1634787849377097c6d6457384be30b201ac573006926de3348e808ee319bc54f45bf94e61dc2255c5bf095526c632f8cb493370a1c6ab4881803e220228ec51d192d0246222809092af198c70b48fd8abe321228ec5bb14c1143e28e850e8b3f1a942cf48718a2a21c246dc93b06ed21464ab8376909727141bb46ab8d563a72406c29519311f560668ba9034d1ebe3838af28d8338f41fb46b986560f5c28283150a4a210c42588110fd6203420a834507ee027c010808b01b91a1e321856f160119762dd86c28c3b29b406445df8aee1c4c34340918c8a02422cac2a70b761b22299c1970cda156c6a644ed8a0618e452f852e83b307640f04491858231fc02e4485832a0b2c12b44198bba36da1d0c6611ce908b61168dc90e2615dc1418491163d08b63318dc90e0e10642bb8e75045a26c41d0422d9b921c1c20c822d13920e862bb83a0845b372438384190aee04a411689cd074305ec276824d04a208c45b0809918fe0b34154422d8cc608b4155868b1b921c4c2bb828304ae31fc0cb83a10b2a14cc4db84848a6711fc2bb817b09da0934128861d16c20a1400a86b70a66224c5d589ba8b2b15dc4cd848596c213b2116cdc90e262ebc242868b0aee180c2ca822d09d9165623f813702f613b453b820f14a9144e3b6825089db05ec12884eb80120712273c6631a321a121d8c3b102721392119c5050465121609488ed1b921c1c475868b0e26238420c88d30aee0a0c0ce86711d56099c58f87ad0f5e139c242889f14a63af435b8ed708fe2372273c66311b622a446c82ab1a1e30ac12b805f032a017405784919c1e115a242c577163e1c1c475868b0e26238446b88d511b22cb446f843111ba11fc35b8893101205ec128808b172a0fec6028d3b11c60c44317848510321b542f188e4890b15dc0be8ceb0a221874297800d038902e619583150a0a02e20e0ce77038102e605c853c8837096c09282568173214442b8a370fda2bbc05c8c4c88331c546e4429f8d161b4a094c129053b394411cc94702ea06e66d3824c825304a432e88fd1c720a0c34086831b8606e411c829d12f20a7c5fb841904a206dc55f44198cba38e4182c09912090a7e4d189ed075e04dc14f8457013a2b8c128429f8c061974218829f13a637ec539847f158a1a44555429d847206e432e88fd0d06370c3018129050616a414e843708620a7c6fd8691060a26844ce84851d5a24da182c79f1bf61a44289897313aa04dc539833715a23aba14fc41b059e38d214ec29d11fa180c14f429d850a06e447e829d0cba370c3408e39013a09440b781b702ea095c1678dfb0d222c0a14ec1b911fa370c3018283053a269414f828511f20a446fd869119de05bc758429d825223f46e181b90c060a744e789d506560a7c1428d4a853f1974340824d036e0a7c12d82d301610a762d48dc3060a278c5d288471202224c704828505220a72182c5a91b860c141d0c90707420e8e1508944874338244834305974a196c5e9832b108602e472941b983723562181c69d0dd61b9c106830483731a7447e8dc30cba1a0c301828303723a0421b843106061b9c182c5fd06de0dd42c986c10d860a9425343038cba1a0c21884370d3a370c3408e39083e133420c825b0c9a)) (q (ReplayFast.packedGroup 6 0x257414382b11b2a319c176815d18761b5424182171499115656e8e9914c624bc50a8261182611542248f4c88ab19c47a4845494c72b7474c8c1318da1124531887b1ba20a145ad82611ea73ca44964a639d3219b44088a9718123cdc08882ab05620964531895b12b2027c3b241118d1630ec6d88a631242273c143826102213d460c0893e98db304c56e867108aa2f7460482a10ce621ec54b8c6c982719b4069808f18253d3e6d28bdc9e9b277460489691e970a1c34881109e932f74150894c9e8f0a846364f4590f619ca6bbc2971aed3d0e270837d08ee2062695c2b51a553d062598ddc995b0e5c6564f3f8036007c62688ba9e7b38cc4864f3b920234144794f398e62343c10882f29e6f27a4682896698db24fc6828930972b0c5457a8a3718da2e52798c13109c138ce345811095bb19b456e819704b603445f04add9c66242c7198a1313e63a645088f331e622b641978adc9e633cc44ec8bdd1e6b0a844a44f33811e3cba798c3e90cda034c0478455182702b406b808f18253cbe1428f2504953cae0478a9a9c673cac7978903121e352c632844b1c6623fc229843f0126093c1428f2d117626cc4c489211e62267a719c55d1a2a19b428885490c3238ca797cf2b11ea3cac481890f08a623e422588ff1a96336421f8093049e0a1453d8f2f117626cc4c489211e6327a44f0868b07dd3cbe1428f2d865e243253dc24f05460a4c6fd82b11e5a027c49f84b319da29ec5a74f2d849e0a4c128866d04b630ac0cc82d5189304746244f2b8896114c21f866d1ba2023c15282910542034c1428f2b04a237ec54d800b01ae027c6d28a1b1192265c4e5892f135a27745008a150d220fba50dc697143612cc68288a50fda2d3c49e4a1b917626cc4c48921133e273c4f483ef13c103560cb866d04b6106c06a8a1a8a9f065c3368d4b0aca153a795c285130625d44bb8973065e260415389329e532484197891e84f703a4336839f00ba09ec0cc825681a7034c0a34f278e0e1a020a3c14714393c960c089489e472c7c341855d0e3d1b3e09b862b08fe118c3678aac9e431a7c6e64b2f81362cba78fc9dd0cb2273a6c9c9ad0cb2267a699c90f0cb22402632c55d1b252de64ba825f124127366998a12805f10f401745fb885619ea267c5fb05a21bc2017c0ad066627342ac8b7918ca21c41f28199099e017401783769d1b00747464c698d4a31a2192c325038d3c76507865913c93c6e50a8657140d3c664fb865913bd3c5e50a865913d139ce2b08e729e2b1a9c26686e6963305e458c4f13852e1b0a36fc62b0dbd286e5908a1a9e23017451a8c7e9de73c447794c0d811630320acc05902b12ace51a825704b20664055805c807300e45594dbd80720172559c14701c1286655986b489e308646de44258c5e28621e9c05907a506ee2288f13015a395c58f8683066e10942788dcf0376037a789c1971b9d3c4618a8b048a9f153c2a68257041a070a097c585025d33563168cd49e1f0ac46fd4b1d864a2c72476c8ed0cb2237a0e6c1cd18cd3bae77586570cb2278a786c8ed0cae23923ebc1970fad29962b085f30a99159e21a8567066629942a74ba3822e2dba087c10f17453c2e78586530caa278a785c9e70cb62812784c6f50d893c1e07583769e0b17241bb4f03861e2c725afc3b909bd032e04580ca8e071c0c19985f30abe2d7a780c6f70e02283277fc0790dd93bf6630884a9df717cc2af861e9df308645214ef78d52193277ac5f700b93bce3158bec9de30d6427d4eef993a066a776c9d1093e23fa30bc6030d861b1430b85b50a3a11ac3734ee7861e3b9a775ceeb141109560c382ab04a93bae32d89ea9dd31a940434ee788ea102a772c9010cb6241a714ca030cb62792617c93f0cb625125bec4ad15590dae1b58e2895f30dac57c449186d612425b0c36b185d2b8e1b58ae295a30dac5684b2186d62d82161c36b05850dde1b5837694730dac5be42c186d60b0203cc36b00f128d61b58a38858f0dac1634a2386d62c82430c36b10c128761b58a2284570dac11547c586d628d20a1c36b028508161b58204873f0dac1cf43bf86d61f1202ec36b00b90d661b58a1c863b18bc315847f169100be017831d077e0d62771c36b08de0dda76fca3d0a413b6e2d489529db3065c2738565090a070c6504ddf8aca158c48c473b8e7606b2650cddf04b51976650849b091a212c34f865c9daf28444fa843713d12f4e3898bd28a1f143c4a585c114190df6270837d09c53b56502857714053b4e3848bf69a37346c1794ed18e121a0a2d1c21d042a168c2d58a489d9b1e246874ec98e6e319a762c17d154d365e2d08d969d8305d464d4ebb8656104275bc5ad0d753ac604c804702053abe1508dd09d5b08641764eab86fa2b0a74ec2650cf53a6e04182ec95831a4c34a837f15813a36746819296930c542d483f316921aca74cc2a51ba13a3e0958d2c9a37346c3094d51813e105a653c28f1aa124ee0b7808b194d0dae1b5893a9d0f026c54d4e839cc21d1a740c181013230a273dc093049d2e363378b8c9cef127c14c86c89ceb0a4c1274e53830630a265dca650aa5079602381e494d306045344a4d8b0a296a41dc09d14990dce00b840882ef05dc65d4371813620ea136c28504d90dae6a8837106e60dac1508da89c7f15b40be8e869c7b) (ReplayFast.packedGroup 6 0x252406ec2a1121503661a580970616009406c8073049e0df414282611ee6047c4aa88b112a2338c4b340d986160d2c29a802501b23a6406e837d9226248465a8d0486170d2c04b830b1812242a185ce751ebe0094039824f18120a14130867b10f62044185890109660df448688fb19c50d2e049834a89a70a4c126434b804a0d2c2698a1313b237ec508828700e60cbc4f34a13804a01cc4be891f139e2564130811e92fb25f433b8261122624844968287065d25f643d8885152e20e479b815914260442269c07309a627645088f7113cd134e03984d3123e26bc45c8987139e276c1308f7719c5134e03984d3124224b4673832e89a701cc130867709a612cc604897c89a727a471982851ea10d2e73a834b084f3a64485434b804a3a6403988ef01bb098462440738cde02b406e80db00e6287206cc0ad01b1047e68287a30cf503663378aa907c20cdc2138405080e11ac1a584d3023e0362671c68b09662c8c623887b110e22142408479152e28ec41c817f053e34ac2f18ac302720bd403584e294270ac44ad4a09874a13923b0c4b10ec10816355820493ef292c70649eb9bb20d12360c3d7062a1b045f3415989663d8a08ec11d02b20b524eecb210389095654b82548e6f1cdc35b49ad907222124c1ce991e660cbc508497d910a20e443d8a971ec62432012cbad004909564088a4b082218d431c86d704aa14f2224c76507bf315433b41658daa05fc2f18a48810318cc366853a804b059401289f714120f7c21f866308a6112c4f589ad13ba0f5c195808119c6285423f8449011603445fc8c0504b618cc40281871ac11126504825102de36bc0c28a0087bf00941ef89dd1e92243a1efc0251426260c4fb8081142a11fc4878a15125e098433d887d14a6302470a896881033a64487402582ca02cc040896f116624544bb897b004a25fc21f866308a6112c4ba896d12e612cc4be83d706561064208881114f220c4450881712f238dc763868b08fe04ea012c165010225ec4bb89151ece25cc2198449012e25d44b6824f004a253c14888f4804b36dc2f384b3065632d4459896f016635b4339887b110a20443f58411082e00941ef8f569ecf02044bb88b312de02cc339887b110a2a5c41c8f7513021a2c23f8f6712ea12cc09d4f759d3223d27b2c093153536be28283151b5e1492040c0811ea736946e889029e533024481408182ca02044938f29125610fc229844b1242246448f84b307ae0cac2088a79114234146fd8a4d19c63d4a794c0811e52247c21980971242093c65a8d051e5b244c14888ee996b32d44504f2981020fa4796892d1ece3ca414389131ebf30244774f2d810231b674c88ee81030594040844b1992114c6368f5f1eca3cb4671c663050a093c0688ce29ecb30246e88dfb050a341419788a5140e26ac3f6832b1e813d7e6368453087e27a445d89b31312267c73d868b050a0fbc4f08f2b120131b62298e99149a37ec6368d05114a1fb47a3cb571e8131b674c843f120102060b280811eca3dd463689d9012e093c79a8f5e98db12cc206826118da21ec443888510222a5c51d87eb06160df47bb81f31a563de42248097049e3d1c259890d120e23ec47c829f188e0cac2f184811ef53d1e20682911e8d3dee23c802515853de613089d513b626bc14f8c470bc6120423c8ac3042e04e45214f77850a2b241428dd111fd3dd60408f67139e025c1278f7392023da6150893e9ecf05947b44f659d323d9c2068f5f04c23a6447f8c49012e39d2624c67b0f463cea040c16518923d940408a111ee30cbc7b6cf3312150206259840d01660984636887b110a204454b88391e823cfc3b280811eda38cc79b8f6f981224327b6c28505ba138423f8f6b9ba22432040c87b152e36c40408a069ecb31240b28f6b02ca09847b28e331ed227a27b2c2851eca19bc7b64f65850a05947b28f6d9202023c7a8cf51049531260b28e991892242a7b5c9e71ed319bc7b24c499d32098433b887b152e3d9c2068c489ecf3a647b3866f12013d9e74c89011ecb02b46714f63865e11fc7ad4817862a205a7b0c86103cd3c4e3518f129ebf242c22588fe993f279c22589ce8277327c27084df1af601a409d4f5d85da0bbc10b876e9eb730ec7acc2dd09c10c2e184830b131212cc2084f578e961d640534d0d80c21dba5abc907065623e21bec01b003e105a040c39706120f5c259887d146e21ec54b8b57165a1b6434986950bce02041cb88851072221c51d82f306fa3434108832b0fe504c63d18b5a810304c409c8dd30e96361c3ac80809a1b0bcc1be84e3042e343222ac25d04fa080e101819a82cb05940bd866d032e096c068825082cb059422a88f49e7b0a1473d4add8cda09641558a4d19da253a0b2c455120611544878add02ca19ca636c26116b5059622a816518da024c12782511e9a06041544c6d90f62a5c624ca4d1e75059622a890f0cda02b412d81990866115456e8903015a09646368f5705aa23bc13080931e7a31240b24f3d9e7a23fa7abc0931eab093c7a6c28f11e131b612c8a4d05aa024c609cc4904a129361498e7a88ab11544c18c13149a2f74531c2a1126529364bb89751d3226044b9832f050a374222ace9915ba11544fb898b117a248c4fa8c1304c21a2c4ef8b5b10f6221c43e8a971476294c7a789d11812))) (q (q (ReplayFast.packedGroup 6 0x136455586d3019a06b469f8ac31cc2162c0b4886280ab04dc33b88851072138425984e510fa28dc64a88870e7e0ad4158805500ca01ac0668b0b01520a243db875480ab04dc33b88851072138425984e50b1e21f451b8c950426221c39f888305660ad41588d0f0e9601543a387570f761e740548289173603345858e6117ea288455581a306be0dec0e783f30c7a18e43a84bf5826e3be46eb4aab8e6a200c510802707710eb61318677110a20e409b84e109661394666887d146e084c4438a3b02721d84179887b152e2d745ac89790daa182462481f11e721d1c3ef87570f6e0eb40138aab0512162c76f43ad8cee21ec54b8b5d0e8e21f451b821305720d7c1bd83ad065a2fd24bcc2130c6a25e43df4c938116206a31bc7570c6d316e3df87638ec628823dfc6970d261a5414487bf0ff5149e1bd837f0a4d1cc6045804c85730ee43ff87fd10321d143498c92819319dc443873f10f61ecc43e86d5026e163c25b874b0ed61cc43ab874709661d8452481650b160ae40738c5b048602a473080c89e0f009c12f8677110e221439f87eb111e0fc41a44bf58cee21ec43e8a4b146e0fec1f98e610c722fd276fc677110e21f439f82b90c6d1cf6462873d0bd92ac655882ee9baf0ad409b826316b6221c51d8dd7110a20e443e8a370e7e13842728c9515e212cc1da8d0f0eae02a476eca6b01992aa6179821d15513a4e4668e9317c13b1e0b288e49d6b16143f94ea9856237ec5d0c293174239d2749c09911952d7e39a8a4910062d7a748c5ad153d38562888bca9c1b17243634b2b8d462caa6f9c6d51be61b5a11bc647073e08dc4204e058af62c7a69fc309000a3d040544a219442087a1d5c47d07561392554cdd705e62aa425b8d3e9be712dc54f4ded8d463c1c6f4c4a50b9a1b1a6eccc490da9370631a86930fb536de34a84b11eb21b5a110c2ab05b608826d8c08f1d512d960c28b649ae71fac1a34d6d8bba292c54b8de89ac30a1440d4a3f87423584563497d92fa2402201ca3f080535862bb871e8073023c01c8e9100b935464498527908e202429383f29a57242c0ba8e0499c723e472b8900999b12dc7984c4985e61e9627281f10f4904e609c82f316c301ac2724b5d87360e6436c4b59948a2d6a596c5b506ed2c3657a852490cf302c6a24089914a228c3f687a901110a061a6825081130cac04440ed84fa03b414043ad94c217a43f98867075a1cd256ec94b050e24c2554ca9f1ba61b5253ec6d90dae1a5454f4123854e328a076c12301d929ee04780da8a3b16d428e42e78d160b9c16c8edc85cf1a2c61d8e67113e0b9c1c04a63811e394a50dc3e501d91e96035805516b21e9410f49ad802e0d524c1c2191b8237aa4bfc68b0bb62a7a4bcc37b07e525d6034876e92e705bc292496d901618cc76f48b392860c5449b478f85462f0a209cbc312910d3600b8406847b0d3419b4025804a243c4a6808f05422c3412541118efa220a012cbad0049037e590823d0156287474940a7935a19ca012c0251ea502563c7853e804b029c3318025163e1a0c06f8f230e3e180c2b48575066e104c088809704a20604499809511e111963318c2b04ae027c0c38982812b025c127866318120a846fd82b1127e12cc68288a511461fb43d48095126e25144bf8b5d046502564fc89a30656104420b83d5013e0252088c6630d060444763897312f625e44b689750d163ad40b786b88223044448088ef11fe241c48288f916ae205c53141118cc6023c6e88c09050a0a846fd8a1b013e044206fc0a7004a3a6408e80df11e9047604b8d7312ed037e0538663004a1a0c3838e99163e293423285630ade037c48088ff120e22cc48440df963e02b42098c2b069a047406f4465814e00945268dfb05621a5c74c8a7d1c9225ac5548b2d113e28dc74c88ff120a23e41eb8a7b062a1192554c9cf012629ea53ec2b10d2e0cdc2098901165a22943f68a639e8e23fa509c285153109564088d5104a9260e119832b1bd925fe259894b128a24dc6d8832b1be525f64838909083223e2459ca7d120911c610c8ccc8827198c0a3c0ad16c104ee49f89370832251a053c0a71ea504460a380da814f029c012811112f625fc4b58975027625cc04b824f14c623d209dc4b3116625bc059841313021a2c23f867310f6221454b88390275104e1eb8f450966204454b8413013e2b72088c02502220c2c4ec8471121525ae049807288e3023c4c1807313cd0f9e23883e68223024c088824f0a6f23bc15089108483005c205411184c22d6c1208261004a01cc29b8c4910f62a5c79b887d14a625ac7198c6708ea04444bbc40b12b3005c128411182220ac44ac496b850a0a1c5ee897d12b114de1308e9918910df6130821702722c2a1a5c28f129509061278c091e99029e01280a712ee27cc049892300e6277c794895d016626d445e82b10d2e09844818e9913ea0a1c33a887b110e2a5c51d817f0dae12ec7ae40d9851e093a053c0d9014e023c47a40a781b225fc4b5896f004a0d2c4a7807312ea12cc053897304a205bc0c289790ce621ec43e8811152e2bd46768aff05560c3c20383d50c8a0902053c4b30d2e02cc339887b10fa22144088a97107235b47a0876512e214dc04f85e30572036c053812b1e861d521a5c0d9181223d206cc34b01b20c2e04b824f023f) (ReplayFast.packedGroup 6 0x37ec170c1351195056601280a99196062465f40559a06009402a80a905560ac417082d902b2098c12f89c3132623145088dfb12561a2c23f80c3155a319c4f386d112ae22344498c7f04ae1214525880900ba061c0cb8c9500be2814687872d0323143429d415991d623a423f8ec8819302645f040a9819204dc131825f1386264c4628a110d1611fc73384b1096e05640548dfa82b325245e8892a8193009447488cf04c223340ba8bfd119502a61438c67111a226444b8a97147620e436a87a505e101560128d030e3a015405480c8826b0a445458c0681530ac409a81370e7a0d9c05480b592922f446fd40a988fe1a2c09b82b3056a067433b8e3310ea21ec443887d110a292c54b873f146e20e46ba8f5b02b2084c64a8dd70da202a423f80b4815304dc272837f0ec228dc64a821305660ad411185870b120cfc03283b1019e033405487550eb21f4c730878b0fc20c641968190867f28dc64a8213026e0acc15a8d0f0e8a1d1c3ab87890ffa02a41dc80cd17360d0419f8e6103230fcc29c863d03221d321b3c2b106bf252c4b38175051e089664d890c826b233c4688175051e326c46540c9833a032409b873d044a1a2c23f8463050a0a1c1b38b5b129237ec48581750132394c4fe8135106220f44198a971476294c36a82f30d66175410785a11b7e2e24312862110820f3a09ac949132611fc3458e6709620e640ce84e5074a04d41af8a0b04620da45e0889f14a61acc2d0862503be18a40e981d10ac218021b4c68b0f8e1f2454b8a5318dd0d7e3458e6709620d7c2d48df305930b2435943679cce12c41cc887b110e21f44428a97147628dc41c82131781089609b873d033a26544e38a1112960eb45ad8b5902ea11f423b887b110e22141428c49152e28ec39f88390dae0bcc55484b70b16018c09cca2f019d032646a88a911d623a4467868b08fe19dc719887510f6221c44282851196168454b8a3b107230ec36a81391b6e333404c85d51d222f0c47388e31ce616bc7634055804a340c0648225026e1cf415982b505620154496892b1222245c48d89130d1611fc33b8875051e0ed46eb887b110e21f44428bc3152e1cfc51b8839124a056464a80b58ec213940e785af0b4e019431b87f480ab04dc39e82b3056a0ac402a847f016a270c4c9890b129237ec1488099178627f415c8c671132225c51d8839056e391c10c81ce8573242c04c8f2e839f1cd4401847f0d161d84272813515860ee42d383151aa21aca09ac5af0a4e30f205ac47f0d1604dc15982b50cee38cc43a887b110e21f444282db10222a5c39f8797146e20e46ba80b5192a084c3b084e506fe04d427781ce846f0974336866f13c5073e15982b51a1e1cd43ab8803015230b41dc41358b4a298202ac1370e7a0acc15a82b1132a271c508894b121a01544b38b5b08fa11dc43d888710fa221439f879715ea20e415c813506fa2c2c77c8d0f15861cd43ab8803039e3c1c27189ab096608dc283852507e20fac5cd8863010a02a211bca0d129627fc28781830ad608dc52e41cf88fa073c5c883b8826b0aac16d82890f761d2c02f8023026a0e7c0d3809f0c82308a15cc7bf06fa374a112c2b3056a236446a88a911d623a4466868b08fe19dc7198875110e21f4442828505ba0b6c46587971072233c272837f01322f0c47185a9172a169c0d8806516bd03260128d030e3a2fd409b873d019224b4495891712361a2c23f86771cce21ec443888509622a5c51d88391781032660081370e7a03243e387c90f961f3c54b8a3714a61e4c541883916ba2d6c3b089931422282c345847f0daa1acc64a84e50baa16142d083a506fe18941b487fb041e219411281a90bd2062c39940c9980204dc54a820f0192243448589090d1619dc5048c5910f503266008277152a085c10882b9019222845418b5b14e62842064ca73026e1cf45ae8c490dae12dc3a587bb132a28441d6828916b611f4442883901910ae654a8211042e09dc14281370e7a0ae444f88a51142294c41c8a830b1e1d845ad8c491326284423f80990d663334272841306fe387c4fe42b984d22a541088217041e09dc09b873d16ba312436a86d70baa12dc3a587bb05120ae44c98a0913210ae623f86d70daa2a541088217026e1cf415c8a0b0cee21d44428585107229241bf84e4857304dc39e8a950422085c5ae86d7096e1d1c36a85d5041e09dc1428a0918b6026420989fd1a7e11fc36b84b709622d741b38c9719060c5c41982b909c9316e23f8211042e022c730841313fa316c69fc5850b5e292262dc6b31126211c3a44a0988fe19dc43a88850b4220e4504862498931a2c4ca8a11075a11f43df4c01826e1cf4600892d1256245c48d868b08fe19dc43a8e6710f6221c44285ad09622a5c51d88391551300609b873d057a08644c98a11152a1a2c23f87c70f92399c1af8a9714a612c42ed8df297eb236446a88a911d623a4466868b08fe19dc7198875119621ec443887d110a0a1454b8a3b0f2e20e44678db70daa04e46668e910b0a02645e188e3172a16bc1128b5e978333346ec4aab894a383230ec61d05e51f0e3e18c008f3b06c411280c110411d4650b8d808b172d7462d44d98132055a1dac09911dd0d7e10e83b517820bca0e7c3ed0cee221441c858f0e8e221c3cb873f10f62a5c408847708fa)) (q (ReplayFast.packedGroup 6 0x1d54339887b10fa22144088a9715ea1fac5ae8c3b02fe12b431e8f3f02ce0524047875707ae0cac20a809f01ae00841a283150a1d1d5e4f0831515fe05bc6d8893e82cf241447b8901062a2e9419584b9097616bc5a681668eab0cf40a7874d8152242c4a482a11a550cf6054814f06791cf679588ee8d833cac48546b9924a09844fe463d887231e231bc6b51126211c5418ba50ce627f22f4c33d037629c428741bb8b5206ea287c90512860fae0ba8db0867b099c17fc26105cb244475788ee84cf2524757890a83771a2c16f82e51cb5053e05483b100aa19c43318451171e2c7c7688713067a06740dd8d1d1c9e0bfc13387ad029e28344ff89e913561ae40b78bb10d81053e02a8663171e1c4c29a8a8f07d60f5c28789bf132227ec4d3814f062a2014446878507e63a5c24188188a1f162c4c689b90a1d0cf602a80a908a2198c5c787131da214d41d885e90c6e283449689ff0efe26ac19b833d0d2e0f767b78dfa867b08642ee866300aa114476889c7132a231c659889f114a228c51b87ed0f521eac30983dd13d201cc6e787710116061c1ea853f067a0fda1eec2190656187425d8af307b918de05485e900aa198c5c787130c6e27ec7958908829f198c5c7871308a2204454b8c3b095a31e44f2832b0c7a31340a7809f143918f61958c4d013e29ec48446378d160ec405485e900aa19c426b85dd1966229c44f88a31476294c3d487ab0bb618f472d828b0c26169431b871d0e7a0a1453b8dd1030a241239ec6b705e211ec0348da28e3b0c2418685388c6f01543318b8f0e26114458f8535067618dc2bf463d8bb60b9410c86b71c5a245c48d826708f61ec43fd46378d1632cc45187ab0bba184c1d28a13114a1fb444f8a53114e28ec345805508a21b2c16b86b705e211d40958de7095a187431080731b9e02b4264808f185623c410482e105a918864808eaf127d18761eb8eba8bd3015422886631da217a4300c94b1d5e24322f4c0550cc62e3c389858b0b1b251c75789088b17217c2d482e505bd15ae0cb86631d4210dc55f45278aca3a8471083be8a1f1a2c65982df113e16b42d28a531032143623d86b689df32c447544e38e262cea242c2e1119d0f7619585dd07ba184c307853906fe0ecc2858ac288fb177423e43eb9aae0faa009c8d111d6004c73a447d865631346be853e88ef05ec495441382f623ba1fdc57f002e36ca1f5c9e505be278a1e7c66d179d0ec654682b1075b37ec1d3c28f052223c21b4c17b067f0604488419583e2288202ac0551b4a0652188cc0b15350b9e099874685b30a84481419580aa336a050c08d01421872061cacb1bd50156061805502de09346808d5a82cb23ac1318a10818f0a4c1a540c591d6097c116892c818701540b780c306221a2c1b440c38d961abc16b82d90e3a0154188826308fe0b9c4ab84b70186279c12f892b138623144c981370d1605bc1288a8f0116319c58388930f921d6c419889f101213941d284dd018a1b541788609041e01ac505833f02ca158476a40c584be0aac159825704b231fc0ca809f00ba031c02f80c514d50c4616c82d70d96009418888e8873f0a1451783fa862311fc6608ec885b31a2c02a816f05b20c441b4c36914ee118a1b4c13708fe1a2c15982b506d20944126858f1cda1394045828509662c1c5fc87c90eb60f6c15b8b9b00d6006a188c47f0d5e01540b786cb05ae009445488d519820cbc63388df111a0eb454b88d704a2022c1cf8dfb05620c4461d42d988fe1a2c357805502de0b5c3658025074e04dc12f80c305ce0e6425b82d904a22a3c0458c67160e2fe444987c90eb620cc44f83db10120bc427286d503e201ac304801b0702031406343a788fe1abc02a816f05ae1b2c01288a911aa330419788df075a235c173839f1bf62ec4188c47f18ce223454b868b05621b54258889710720ec444988090f6630141fd863d06222d2c6f9816503ea16343f9439f82de093414888ca80ab340c02a8d1085d31f2c3ae87931001073e09a890c82b305d45fe40558d960b5c02a8d03004a1a2c23f8159039e330419786b711be225c33083ad1072235c1cf88cd045a239c38f8bb5075e38e41748e0b11c50e7e3458cc111ae236446a88a907de238c465809915350b861478aa0839f056423f868b0d960b5c02a8d03004a097c09b80c305ce0e6425b84b105b22a3c35b888d1132224c44b87b3152e28ec39f880910721b541788213192a13940f8806b0c120e0406283a70036031c1cf808b1bf60944170822d02fa230c0e789fa85c322b443782431d49006e00d8c7085b3097c061813708fe1a2c36582b105b237ec35b8ca7112e20e4170439f87020314063808b049e0a44477822d12110e061c08283045a269a1c0c921075a2462170c2d7073e24445da822d128d056636582d7004a05641588dfb05c21b2c16b805502b2340c1b48380873f24fc1d68936870339b42598137056237ec155847f0702329c488893f0cc2395c63f8485126e01745da894702f600b42bb89dc870339b42598137055611fc34586cb05ae0e7c49f866104b2095c04f8187075a24dc01380cd0faa1d6c16d8380875b198421d8c26873f0ac46538dfa86d311fc4198a53151e319a0acc6cb05ae05643458a8f08c50cfe34586270c5217542d082c90da903d607a81e6865b) (q (ReplayFast.packedGroup 6 0x9c18a8507195605c41d483b314e21acc23d87f515861cb409680a094e3223444c8893152e28ec3f48c3b05e60d1452d812d1101141e5ce8d6887f31a2c10c80b905da1f1c3e487cb152e294c3c986d502ba17542d085a90a0e1f520a7c14f0c462a3c53843db9132224c44a87971012211c3d581af0e92185401182eb0e8e120c18b8e610e520f6c1fc4a7180aa135c05c853509ba0ac46fd86cb0d9a1f823d6ce2119b113762d482190d161ad444c8a3b05ea26ec449884710121e5c15a82b30e922fcc19681af003a350a196c01901821374175414f8c460cb40a788cc8f331a2c4468899152e28ec36a8c3b05da0bbc2f0810d043a1dba0a7c0550cbe19c43d680df029d0cb631180b914e20cb479e87989543006454cc01d035d1e6610c80b900aa0bb43e48a5302ba16a43cc45078cbe141a3ccc0df0b2324147578942865b1644143832c8b230864345865f05da1f1c3e487cb152e294c3c986d502ba17542d085a911c6141e2ab851116da33aa0e5c2b3056a1d1c3cc82b1043238c454f8d390a0e21a4435859115ea072a53dcc09120929c615882ab0c46015432f8dfb04ae04d4465845114de2a3412485e894d7009c0d746ab8d5632140434a618432358c0d8818d05d7008c01382ea94bb148435981a107e2033a52bcd7515460a2a04ac01f0032007404a81ae94931db406c4a138eda394a504c91105421d424eec1f305de04347ae48758b52371c5d98af68c4721d449689271252177434586630c462a3c35a888d14962a5c5ba8cb31bf60aac12b8187191226f649282e1122121d643a898f920e0e8c3b6824e90eb21d43f949578e4a251a46fc135121121d605c821917e237ec0e782190cc6217c4204865889a2b9a420c7e1107b0b84478880185222a623f0c90505220c16182824e8ed3027c0568e6513d1063e766818e8b1708646654485890a234223ec477037d02e623e80b889db11dc12540b980d2098c05c825f08ee094223ec0690172098c69040dd929205d406e824c8377348412840bd951e094404587ba817301a433180b300aa02f43848ed117ee113423e822d1b8638ec0dd86630166280c4d389e5017227ea0ddc055017a11f45e686631da2113449b806900aa02f4384847d1c76370c059822d1a2a198c5fb84ed04a239d412781b71bf60a9412d809f120e0ac466f88a50fda39940dd44ed80d2198c0598055017a1c245fb847d1c76370c1168d15157e061c0db84d31bf61db415886971c020cac0dd447d80d2097c05e8cc700d2097c05e847d04921d4223ecca5049902f603486cb0cc602cc02a863d045a0a0c29380bd134a269c4d5858b05e32b7c3b440bd80d202cc02a863d045a1f840be8251017a026448440bd80d202cc02a863d0fc205f42b882511c36061c12682850116198c72786cb045a149c13184d71002231c4ca8a071dae17741eb832b107a0aac6b687c7100a13b429c847d1c023a7c05e869305e2361c10e821514b520f63318c2b1007095c04f818708f92006034817d04a2015436580b3045a149c3b6817d049a0a1412885711b2e0b7a3f0c05500d218f4059822d0fe61f84128824f02de05d4142894b0d161d844a147f3928e1c9448447e1811634443458a8f0f761f564a187d38e4a24123ddc5a9062a1ad44498809108e3a5231ec25f0d9624b43458a8f0c7a138c4d886b90d9b33647108e488d7324644948925103a0c543b086b502de224c1288809108e022c74a463d85ae097c33180b3124e18f43898b671c6e2fdc48c892516f202e667280b88c7b249c547892905be188e40e89110f0623ba2f4c19902861dfa25cc149011e0382113c3150d1616a475184b90976089c10e8483153d06ee0dd854d979a24fa0ddc9e913c206ec4f242558c66292c31e825485ff292c5ff8ca884f730e413d80fe83ff1a1434187130afd01a60548bad01523d9403440df88a23922034c0a901be01a42f482ff00aa07fc33686cd08a226c476889aa83ff2814503866301571c245c740698152037c17f80550d1601a433882610d722464493866d067a24841eb87bb0156066412b825b059607fc106809f12260a1c5b58929078a157c311854d0b420ca435a8e4108291eee04788ee80d302a402a833d076202a406f82ff00d2024c12887bb1e4902ae227814301b603840558dbc8f7701544d8878b11f11eb64958ddf08a21a12360c9e71362267a034c68b00aa249c50288c1137a263c4fc89e3134a2d9c50182190b5234bc2ec85e10f5a0944673816f0d6a2fcc446889911262a5c51d884718760bc429484b9097601a469842ff8d822eb417f47b18cc6114472746c18d82015436687a58cc6114476880930f162432360c7a50d8201542288e4915361eb604789068f4b099c0a7c05508a225ac02a8663171e1c4c537816f029e339c3c589090d161d84482478b94de11440a4877f801603823b0c3150b52295c6a6414f8116023c480890512120c545cb8afd1a99037e054814f01be1d823b8ccb30f46312a3b0cbad0bd21b362138a108c7b1b3429c45e984c231b4496433d887225aa06fc14f01520ec42f4833d0c7a14d402a8759089e00f406f890902f6023c6d3824a8eb323e41f589368eab113c01e80df8af20f141ab817b0672071433780de8c7b0cf40548a710a6a0cec19b833d033a1a2c05483b100aa) (ReplayFast.packedGroup 6 0x2da447140ed8b1a239a052c055014a089c07641b985de1b540968133153d03b62a681b9014a03b402a8513816615ac0be85128a9b1b2c02a80a501da06e43d886cd11c90bfe2e587c5163106e605280ed00aa06e43898e3a85e31c2471d41b9814a03b402a81b90a32053c17841b9814a03b42b880551c0e06e20e0c57102fa07020dcc0ed014a0bfc0be81b885ff0294076815905fe0cac73f8d6d0f8e03b405280b905da083c2b8851902fa21040df8dfb030e1a5c70042ff85620bfc287c8df1bf50bfe33182ab10060962076c2ff01da02945e6894285ff03b417f80550e1202946e18bcd12890bfe17f80ec89df0a9471542ff80aa1c245fb8055014a053c17f8bcd126d0bfe052854d042b0f5c18a86630a0a0bfc10a808b108625cc12842ff87ae2e5c10a8804844f15dc56540ed844e03b20acc93f02b22402173c5a10c3d089e052857715cd0856195881118660bfa0c7c12d05cd057e2ee85a90d1605744248dc712a6223410e8215072a292c54b8c8b0daa00740af818e81db029411c80ed014a13bc3ea80a500aa1b2c2e4850f1bf60ac434b80a5017201542d48a730b2a223444c8893152e28ec3f488471aea1b5461d82ed05de18241d982270ba2053c39288f88ba30c543dd80c10691089e4a288af13623a8449b8437044e24fa2e4cdfb0d2e2dd444f8a531ab216562d48a730d69143e2938a06817b2a3c05e44ef97a23b84478414f8af61dea076c0a501da37ec0a78bad11cd053e052805509de053c47189f908a23a820a7c0a5175a0ac434b80b900aa135c47588a911b2053c660879889df1a5c0528b75113e294c2778bad029d13be28788e2829f23ac6608bec81db2f445d688ce817b02f40b78760814b03b4052814f00aa1c2448882a3130903b60528055029e03b44778709093e0a946c28e2a81db029402a814f0e1203b414288ef1222127c715884d0b2a360a076c055029e029427780b901da3072234c49f1d1d03b638480ed1bf60ac405989250d5e0fa42268919062a23bc24f82a51a5a1b2409585a105de11a43e5429799662a4c5f340ed8d462cac14b82930d861b141c6848d01d90a5e35182971e2621342dd86c5091a2472052c14f014a307c02a45b9928e11c44a240ed8ba2165c07640a580aa053c05c80a50b9216e43848d9a8b931c24142898511e2127c7158d270d921a842e488da8b731b2c38487ad116e16e46fd8305093e38ac69386c90d423c124c2c84d15d21a7c35083768b731a8c59585b8916f0a941498dfb060b24242388906814b13bc0a780a5060a1db654682a511f10c1602a814f01720c12360c84d17310c161828a8d054a2412182c02701661c2418a8d010cc6093c1268c6517ee2afc0b78187035a1db43c885051619029602a814f0e120c14052828511f224dc24f8a38814b269c10c89a3116e26144cc84ef00aa053c38486710172198c68a857f17ee14d43608ea907ae2d5c17680230f8e1f244088a97174237ec34b8d6b07761b5c05284bb195a3132182c4ef029e02e4182805496bf1b145af86c297331a7c3508da8909b126c2e686c8860b009c42689fb0cc63aa45ab828506092136331802701661c245fb8ea917320a14127824d01162afc0b78187109a06b44f28791146e2e5a5ccc663004e1fcc5abc21916ae0bb25cac6a305261b0c362838d171f16d45bcc48d06ed270615185c5168e1b2424d89c096db127c15386c88f5b1eb45694b5f8b762d622dcc6c30d8a0e342dc8b59891a36a2595c49f165513be02a814f0e121abc6bc84ee95e7050400b8861171129564d983d7072e0e6c1cc8a54829f053c407ca0911dd1e6e3898d78829f053c579880e83eb1cb4395879b04e607d4670440f8fde229c1a2840f18751dde51d8797137607cc3a3877702c605a40d64af38aba2b9a407c055029e2d9c0a78af3101d292651d873f0f2e26ec6838747014a398a40bca491289203e40b880e9627009c3e387e5111a26ec6cc81f30692319c74b8eaa902f01540a7871317ee1f545898663102e2bf25abcadf0f95205e40b8b4b8e4a24da40bc663004e0c5439289450656205c1a28b4b18992bf648388f9120a2d5c57e8027062a0d145a5c09f05fe1f92589c93f0e4a240257ec3d7120e23e45ab881708292bce2b48ae780aa2b2e3898d14901f203c0a7410d821a1dba407c66300aa1c4c5c780a88f4b04b46a946239a0e32e20a7c7a5029e24b431180b900aa1b2c565880e909b0c546b48b130f21203e50682190cbe1b344d889ff1356009c18a8d09101e213456f87cb05da0a14127824d011605bc5cc4adf8eba1e4c67f4acb8562073c6fd47a5829e1e944754aa999d633442a547a580aa1e940a7c14f0fe51ffe740890884f70a5413d414f8c46053c3ff4aa38c0e0bb2538c36907691ffe3ff8054876b24441da8c288fff1a2c36586cd151e26c435c414f8d16086452b814e8a0f226444988950f2e20243d581af065a18521fccd2f05e61784096813307f225fc23d86b2814308643e687ab0c2a1f2457a87490f961e4c3458d2f0bc20fe4359847b0bb6176405c805509ae02843fd88190f1a1ffc66983b687f3086405c805509ae2264449889514761e5c40488470f560bcc3a48615025a04cc1968e8d035d0ece183830d0a41053e311814f151e0fe2050c68b043234bc2f085d90172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c43d8a9700aa135c17286d50dae1784410879d031e0ed60b88e6085bb02945088a07138e231c33683b5056a0acc05c82190cea221c39f879705560b74646802307f31d1c3db82b105110ed615889670556029450880b90cea221c51d821900aa0bd409583b392960dee486829118ea359435582eb893a1fda0c9c7490c2a064c19681ae839702940328a11017224b45068675110e28ec10c800311d6072c17682851ed50b9617285ab0f7d0b9631986150a420dec3df41cb814a284405c867511061eac4438797147621ec4088219140e231c15582b3056a19b40e5825904ae0bd404f80ad030e27a40d78765189a01843688bc91959019600180a501721a2c03289291322282c33b890910f6221c43e8a971476294c2e88c4703e60574241847b05ca3ad436a42e585621722113c5d1121106e633a80ed90f6221c54b8a3b13ba1b5a032c68b014a02e40768065115a245c495867711de21ec443887d152e28ec51b8a530bb62444150822703060ed4129891301160ac414386d71b1206e2113c68b014a24ac4928b6b050e05ce5388912805700ac066406581da1a2c00186cb014a0b5c38d80b900aa135c10c806505ca19d443d888710fa220c52b8a9714761cfc3cb8a3714a61eac0b982bd0daa1b5c176812b095a089c358821315421784099812d0432063c4bf8d890182341c73041738a32086415982b507660b742f681730d16176c10c8023004e0bac79c86150c261f64358831904260fcc1ec897e87670ad4159868b0bb602cc1f48ef918ce38b44dd812b08ea11ec6c880011b1e022c72942e5814a088648580a18f062522032c2190d161b2c05282d70e3602e40508675110e21f44418a570f2e2bd452987ab00ca1a2c05c867510fa294c2ed88830f5622143f58a37110e28ec43d8a970432295c02a82bd0daa1b5c176812b025a04cc2ec85e1095a089c2d486b10c0a22fc4c68d8b0f4a296c1ec8d890fb222041f980c1068e0c62032c68b0bb60ac4298821900c9028610c868b014a02e402a84d7132623144e189fd1b7e088405083f88443270c15c84dc81db03b417288cc81db1a2c00180b900aa086407682210cea221c52b8a3b0f2e0ecc2c682ec8b67205c4b043b38a32135c2c682b50566086417a827b02e706bc0d88d0703261e1c3c0817284f700646864221814a3d9447440ed8432000c05c80ed0cea221c43e8a3b14a6086c143868b017219d443e8a530bb6220c3d58af5110e1e5c51d887b152e086452b86cb014a0b5c38d805504421b5c17984ad0256089c2d48530844f289430a84751989088610c822100cb34e4032422193f2238c0e5c2850cda36e40b7822080cb0acc10c868b0b5228941d987490c2a11ec3fd878d032606bc00c80650395086e3458a2918ce0bb417a85a908ea0ac409589f911c624144a1895f011e09ea076c0a50172015426b89fd1b7e23a47b689c3118a08643458ab902ba2fcc2f0889914760bb417a82b512e9000e05280b900aa135c10d851901da000c49688c7132a271c5088a0d04322d8c2ee88830f56184c307837f02721a4c34a87f110b616ca09cc5dd04322d8c44187ab0c1e184c1bf887d146e221c3cb873f147621ec54b87711a8205fc15a82eb14c2341c0b78227050a0b7409c422793763a0c41040038a32029405c868b000624a44df899114162d8c43d8909152e174471a82270b0a251c36a8e810562258a2e8c2870b9317244a3422796c621f4529868b1c6a319c1c2847b0445000e34580a5000624ac3b882b11222244c0c183b4800717743458519014a02e402a84d70432025452b822705b619d43b8887b110e21f444182b3056a292c51d8797146e294c3d5871d0bb6184c30782eb14c2169468385cb0d62325400145cb9376397c63342db929237ec6908e52844f0a1c23840ed814a02e40768a11141a23ac5b1887b152e2dd41ee40ed843603b405280b9044e24ac33a891110f60b8454b8b751225089e2ee868b014a02e402a84d70432025452b82270cea21ec4438883152e28ec3d58cb302fe184c15a89750b1a0bd2113c94905c216342388dfa8437089c10d80a50172015426b892d118e26544e38a1113fe283410c86750bba21ec443887d1106292c54b8797146e1eac6458d390c26183c0c6818b06fe0b6c34a87f510321be4396818f15d6298216dc37f0ee2350415a8a610a3e1be41ec846107e5086e05280b90d160b6c49488c3137e264450589fb128e19d443d888710fa242454b8a3b14a605fc10d82870b933a044b1454d890616bc359421b8d1638d462389bb1d2e16bc23d821a85b7153414382db0a631f844af42db8d1614d405280b90d9616a429882db16a914c62d485050bba1a2c05c82190a62183c57b82dd10d221cc4358a4b0e7e2bd45298a5d1915153634580a5017215344fe89251822162c6238ef90b4a16b415982b508f604cc6c5459199862282113c535014a15f405c8055044e24b450889ff141a23ac10c86750bba21ec43e888314962a5c51b8af50f56322c5ba8613030e259c1d280c70b2227a42cac66f16f516465f2832907ae2f9c4d5844f069e0c3c57f889107ed089e2c6822685b70b6c10c8771125516361428e7b1981089e05280b9044d15362ee8ab90432057a113c68b01da089c2a68c110b5216422a6c92b13fa086443a422791d2) (ReplayFast.packedGroup 6 0x180c00186510152284431586310026086412f890b0d7237ec158828705da25243e387c90f66294c13886b701c611d429846b98152180c00186510a27252469080d88153180c00186590c561b2c16b80a90a26149c490892d196e2a3c35c8ab50d9a1c7a289c0a90c06000c32b862b00261b2c16b8f1b1dd6249c72b89a5017a27e471d85130e3d02a630180030c9e02a42138dfb0562266c3ce8cb70f5a2d2c47c47ad8026097c0138b568f3b19643658d330c431c9449f4427826a329c47840a98c06000c32b898e8027004c32886cb015218842138e990f39188665880a88a9f10dc768431d8a9e3a82054c0a90026194432c86570d960c7432782d70c4227345028b8d015a096c0cc80930edf1dbc16a46218f3a023c310843f00e5037e55a80df0e3d0c763d68a11139a25ac21c8ad913e626a4049831d13fa394c4a447ad98121e766998799887e25aa293c5270e3e370a3cacf0d11da23a465b88d68f1b0da412541bd96ba23040de89608f032d7445581bd11e519f65ae8931115e06f2009c013175a19f20dec697021a1b5a009c0b90f021f4433e86030026000c05c81bd1e7a0bb23c0c67d0c06000c05284268cfb015430180130006029405c83e911d21e04465849f0cee1abc4438a3b0cfa1e32086c2ef05da019c086478d919a34b410c8e168f03180c00183a911951dc61ca87708e9b19b43a646178d3a185a15dc5a905751dee1308ef885bb194416e477184be29821fdc3fb0af90a26345828883970a540e5476f824a304a0e1c66d03851d863368bca8ea3195c700474d8ab6385230bc6f50c2d1d263378ca08df31c345ca46e18e1a2702358cd010ea1022632d8088861b196c65a41db861a076a349c2650f29187633786e08003067400046098546219a293c4e30a4d020631580808bb719b455945d18cd21f5a153c2a71bd1172632d861c8b57007c65642338cb608ca2c8c69d1e11133e33484ce8acf19a477b453185423ac2287c43717a513763338f14890b19a459443f98cca31a21dbc5c517550ea604c8e7486cf156419a41bd843231b2032c66d1409004e0018013056206f2009c0650026000a032c2b1000601940dec8d11d3223ca032c00300aa06f403242eb893e126c24688f118ea36a20dec2ab050a29340de41d1856a0acc1fc41bd8d4609fc465849f0d8e31cc6f688ce80cb02e40328675110e1e5c00c8065056a0acc00180b900aa293435184d711b2232c4668293093e086436386750b42221c4418a3b0f560bd44ba86148033006400e88ad043206ba009c2b1175a004a065c60f0c260dfc1db40c7815e0172009c6af0026134a032c003014a23a44b28e7a8007000c0328a0d016a0d9c0528a11017219dc443873f0166031c50381970cda096c04f890d0196388c0528a11017219dc4438a3b05e604b450381d111061eac44287eb10fa28dc43d8a97138e2654463805513d206f436b86d914fa1f8c31a85d51b0e0cc42a880c113560ea41a341bd93d2281c4e3899509ae12b42b389ab037a1b543078ac10c2506f650388c70baa17845408881104227fc0608a908197083c4a58175054206f412580210195031e0018065141a0d9c0528a11017219dc43e8a3710f62a5c02a84d70bba1dc45ba86d912ce252c0638dc102ea28ba01ec44f007902d60018065175a23aa032c0a500ca282c4df88c30006067405c80b50cee242406e82851d82251a06ec68b10f62a5c36a8887147602e402a84d701ba0bb40f8883e81bb1a2c05c867710f6221c54b8a3b18761b5417682ef097607c40338a20816b0194158850e80cb02e403280dd0cee221c39f887d146e1a2c43d8a971aea02d461d8a530bb61b542ec85e114760744175808b17c2000a175cd8d1b1236420e8c133043a0bca06ec003014a03720e5c6ad04fa07440e9835905d6212a05ac0030562384c0018065016a3a1434580b90cee21f452985db10f62a5c6ba82b50566311c23d8bd10cee21f45298e2d115e24d46c7885902662c2a032c003014a02e4032874d039613741f5868b0cea121443f43eb850e0faa26ecc0917a223c2242c675110e28ec5518a288397015426b80b9014a000c032874d0d1622a446a88d9090a2344143879918ce176c0e544859d4e000a032c00305560ac415982b500ca02d201ec03d0971086e10d895e80cb02e433b887b1022121403288a9171a3cfa242c28509090fae47983eb15b912160ce848506d236e2242c8cb1d82233a032c0b90cee1a2c5b58c4708f60194708421b82fa2ff2032c87d14a638b434585db10f62a5c6ba8065043a21642448d8b1b1e298c46a406590fa294c345887b152e35d44438a3b0172015426b806505ea086c3b7805f090a288c3368a13128902d615880a501690a26349869505110b7636a86d70bc22082144c6350f85072e23d87d105da0bbc42c85911af5019605c805509ae177433a8887110628ec3d582f512ea184a001c0a50172000c032892d132a271c5088a0d043219d443d888711062a5c51d87ab03960b7417682890bc2183c36a861306fe1efa144c92d118e26544e380a514220b7417289ff017219d44438a3b04320bcc099812d05da0a1443e8a3710f62a5c02a84d7031e1edc4a5828903061a5c12986d701162082172c0b90cea221c51d821905e604cc09682ed11061eac43e8af5146e)) (q (ReplayFast.packedGroup 6 0x194405c8887147607cc43d8a9700aa135c6ba81d100c203b43c08eaf115d07461708c0911e1007600e801f8d2e1a2c1ee401d8ca202e45b1887b152e015426b8d75003e007445f895f031b0ac4076401d90f62a5c6ba8a4b0a0a00740768061856223cc7578930803f29ec32880b916c621ec54b8d751496015426b8505003a03b41d38f6f0ca202e45b1887d15ea36e40b78aff062e294c6338e9708f6018200ec01f003a14f2030c65101722d8c4438a3b03e621f457a879710f6204415582b5171a36e40b78aff060e206479f8747042e0bd403081b0827304244758e930ca202e45b1858d0d16232c46c88a900aa135c05c80ed056204d446841098d960b5c084864f0c56195c09c88e9139a2814056896b087210f4040825b04b227cc4d4892b0126066454d89fd031a2844526876e831b270c4c988c51eda0fba09cc1090cb2001c365818d027231940a3418d82121964317862b0c9e001c3658139028e15742718b1f1a2a063418e8b9f1a9639ec21f89211b260a144ef8989117626cc4f483ef08fe1b7c4f088930a2220242a483f30c323c0a0c6c62f0c5623ac4708795198211fc36f8bf91126022c40484251536238a0a3c64f1e1a3bac21f8683163e1c4c2ba8337028d04e6473879913c90426052826711d103661588cf48153022c3c64095825634d2040c66d1bc5004e04c84ec800f001c35880a8800f153c00386510152004c6ea89488027001c328854f1215001e009825f033a02a435780b307d2015426b809501b219dc15e887b110e21f4095812d02662a5c3cb8a3716ba0064003800108ea127c10988f311e20b9434b890502120b72003c05509ae036404a8013057a097c33b88870f2e21f451b88830f5621ec54b8b5d033a0064003853501021684336821914760bb414280a90d5e1a8c3638475093e126c24682131b520b94790890507aa0614518410981161e3a040c013025a097c10c86150c1e17843d2832d103d001e009825f033a19dc4438797003221ec54b8b5d11061eac43e8a3714960af4099812d00aa135c10c80a90d5e001c23a849f0936123410989071b52177409c85830c1e184c36c869501020dfc0c68488800f004c15e812b01521abc05983e9000e0864009825f0cee221c51d82ed050a220c3d580a904d21a8c36385a10c1e17742d940d9812a01542a7801304be086405486af01660fa406c866d021237ec34b81d112160a9424f800702560d6417981990f8e1f2c54b875d0f261b5c36a84ad0baa080c4d48b9111222eda101c333086a32ea0f4c0270a2d07466fd86970cda14d402a84d70026097c10c80a90d5e02cc1f489e707ae242c24f800702560d6417981e903321f1c3e487cb10222a5c3ae87930dae1b5425d85d50bb2064c0e885110aa60d9c2a541d1946e264c46289fd0fb60eec05b8e610f0e188a0c9cc4d019a009c01185aa8213153c05483a91215036604a80550a9e004c12f821901521abc05983e9140a03646fd8b75114e28ec48582f3093e04ac00340d98a9e015406c8193059a0b2c02e80a9052604220c9c0a90526153c279820281b302a4149854f00aa036416682cb00ba0426485849f06b2242c4a48d210211036619c80a90526153c02a819d0c0613cc2be855101b102561588dfb012a19b429a82b3055601542a7801304be08640ce80a9052608dc33b888710fa220c51d873f0f2e28dc57a87ab00320a2c28b80270046064c3f08511150a0f541c7419384320a2c687878901520a4c35182b3056a0aac26b801304be1abc0e882f505d6306c0c9451784be323431187890f4908de14986a31216127c35686c718e6212c1538948812b0ac46fd82ab00aa153c009825f033a02a43518293012a13cc33b88870f2e00643048907093e1ab45558d2706ed02560548293033a0aac04a82b10a9e004c12f82030cee221c3cb80190c1216ca101c2930d4606743378455015e317c4a48c750302145c1298a850132286a04ac19d055602a414986a304fa080c62f80550a9e004c12f8219016604842c080950a3213cc33b887b110e21f444188110e7e28dc3d58f3f0516182411b83d7071f1cc42b983f71b0e0e3c68746098432004c12f867711061eac14588870f2e1cfc43d8a4b05660ad402a84d701521abc2ee871d0c1e184c09c837f0ee2374c0b78a2f0ae513ce054890b0d46127c3568aab1a4e212a04ac581033a0ce4158854f0c0615f42d980a905261a8c15982b500aa135c2a7801304be086435785dd012a036433b887b110e21f44418a4b147628dc3d5871d0516183c30981390b420dfc3638dd308ea25e44dd40d9852626a44a4865d01b20054004835309e60d522c0c2ab033a02a414986a304fa080c00980b318be048412e86430a9e0864301833b0b02154458d860902de1a4c4a446099a4a094a2a8c0a90526205c0098219004e1d4c02a84d70a9e097c05486af0bba02542a886770d2621ec43e816f149628dc129871d01160a2409c455193ce27f45f3832b062a27aa2a7c0a9014a195c16a8551196e1db433180a90aa2153c0098ba11bf60ac467d86091281154636580a9014a2f6469942d5995e2512054c6030006194432b862d0c9e1b2c16b80a91422273450286b91256065c12b841b02f61e746fd82d5050e0834540855113fa36fc77989a88f3b242c6908a668d73) (ReplayFast.packedGroup 6 0x2f720ffc021162d06ae0d5816700ca0bac133891903fe10844d241ff9232267c3658d9300ca02cc29a809103fe269c4d0822d096631ac47c82b117ba0a446fd42eb8d960b5c18582e507c210c405982eb0ad62af4477430b8a6a0cdc66e84310d9608dc1f084e9158d099e0d5816704ce0c2c210880e8617241c1d18bdc85d7249c48382d981362f8208ec1ff0ad60474494428f90762442133c0650a6a07fc048865704ce06e414782bd096611941558c6a857b0564490428f816608b44074267847224a20ffc4430cc6383c0ff41ab84ce059c36582d7035610c41f082e5157a23e20d5c99f051e06ac47c428f88860b6447c426784ce059c1f0843100ca097c36582d705ca2b1c3898abd121216a410c82bd02ba05bc44c824d11e228ec1478f0f05d90b96218866305bb08dc791833684cf059c13388f714d224d2133c2671be2019415e8107035622ac47d82dc83571964032825f17ba0a446fd82b10356369216ec659004e097c67e8903178e09042598211042e027c63580cd056a1d6c5298c40820f198c221810712120b6604d849912ed0af62d48d691cb20572133c9011ed22f7212ac73b0ebd0476221811c8483198c615825b0556061c1778a41035908de21881d187c206f666e842908d6100a0dccf4f120506ae2598c6a83130f042e38c8e82cf06e40c4806501661b2c16b81670c9e195c0d5845703a227540de852683a3195c00381d1140e06f450641d1800e195c32780b303a227ec4fc89ed045a3b6453986ce83a3001c32c86570c5e067405986cb05ae2a3c0e1847f0d9e073418a8380838727c44f781bd8aee065c27387490bea070a0dcc18902ce332468880650c5e06e4492891912462a3c18a847f039906e63ea825f037206f44d086cf030229da0dec6590cae18b43158027062a06f440588090efa28f4449834519aa14841848397066205bc2d387df049a29dc72582d8837b18bc1fb83f3011611fc6d2824e837324dc3158941126a22bc49c847f07de109453b880b02de28f466a41ab8d0a3a844ea80071da906260c486cb02ce063638984e317ee3baa0c4ccc902e7001c3f94167814a33220afc6cb1e3e001c78e41478d4635da0a1c5c516d904e66ff86d4823b1c4c33f410d8e262aea084c29518ee037e35683768157061c195875080cb0424032810d015627645f1892a81570434032810905ae037c055844b17c6047449640ab8cc61b2c48f89db063a02ac4ea86570049037e084810d00ca2a3c06f809704a22f8c19f40df8d960b5c48f831d13aa195c01285df0f62275c4e980918cae057a032c1090d960b5c032809101be2764508809704a204e44b589cd004a125c12041398d9610cc22289cd0049037e04881090d960b5c33180df0156009409c844b023904e63cc8f1e81bf0424032809113b6025c6af40918212019446e88eb013a32f2032c10905ae1abc048810d00ca037c0b386cb0f36009432c814702723c8a032c66300c9037e08686af02121b2c16b80df004a1c7c32c814313b22734219896a82871a0c09cc43f193d037e08680910d5e042436582d70272037c54e89d881bf037c54e89d482730434048810902ce16340b9809704a204e4228809700e60944127868b0d5e1b2c16b818913621e2c1a68181066a192c1f185e90552095c20d855305560b2c02e84d50baa050c07080771bce11d435b888d152e1b5432c893e8313025c128816f08a201cc345819d140607fc10c85a917e61ad41d28893108e14a418780331b6505ce34589d713a6275410c8ab90b5226c42ea8bf30d6a26745378899112605bc3cb88471a9a148c1a085030356061c6d6409182121b2c16b8657021a0094048879b02cf0c2c4ec40918d960b5c32b810d004a04240b3866313b202444854167821a024c54d810d012638bc10c885f0fa9043608488dd119606245ee41078e262faa06ac183154d00c60498651017219dc1258031050a1a2c328887b152e35d400388ad1e5a0ac406e403181aa00c45714037812609a40b9866d01aa065c571803706d501865d68926803f018430080610ca202d402a84d701721a2c00f81d10cee059c083818c803f1944030805509ae02e4086868b0ca219d40c68eaf0d1621ec54b8d751156007c479418d90f62a5c6ba8add126222bc0c64167910e28ec43d8a9712c20ac41438d95037904e60c08942821b194402a8093021a10e4039410d8ca202e433a887d012628dc02a8f550522092c0c0893f07ae092c0a4800b002212e4082844f08ea22cc1f940618ca202d447288eb0cda01844668561032e106c5908ebd037d018634588d91152194402a84d70172232c2c68bd70522234415881b8803f0ac414380ec803b04243288055017204e400e801f125a243419e808f029200f44f489ab06562d8c43d888510221fac3b480d700420d1418a8b3913fd007e0848139003a059c00f8bad0e79007e00e86510172015405a801f0a6a08dc1f5833d0eaa08dc328805509ae02e433a887b110e21f4442881114962a5c51d8af50fd635d40bf87591e7e01843ab85c90656043436882b11b9614e211bc6510172001c48d88ad12260ac414380dd0ce9059e0848139003a30245d688ee80c3204448081670b91007e29a86510d1624b419e89e90cee21ec3aa89ab0656095200ec58d0ca202e45b1801d003e))) (q (q (ReplayFast.packedGroup 6 0x6be0bf808917be009c12f8cfd035e06e617482f2835f0864484417f956e02220afc2a31945022605981ab02fe115c04441399e3202944e840898d2e1b2c09c88771dd6029448f89cf13a2275412f8027096634147348089013e061c6fa413982be0634052891f139e274412f813883571b2c6c980a5133906360af80a513ad05fe38486cb02fe063405288ff09de0a9424f869f0d421b242e180e482ff1c2426b815f014a23fc77684ef054a1b2434f86a101ca173449e4139896604dc4c1412f9d520212087cdc913ad02ae0ae8c67070a118409740a182fa301a042c0ab12160284042410d829a2872071c47b07b22fe2042c0e3015602144f98a11035e37ec158828703721a2c032810d08c5038e0558a1113fa02144f9892b13520ae4485868b1292270c462899307de29a44ec4085815627f426b81af1bf6021407189d905ae043c54682d90551043e0ba8aa681c702ac0038a0b033a043c09c865701c504e6087840d0156043450889a900ca0c5448582870f0a001c505819d0562270c46281391b320bbc1768133041e06ac003868b0a0a28840bf8a931d1504e634589c3132601943e387c90f962a5c529875d1876153474b89490e5e05d4150882b049612f40458d8c821f02ac0868a111352019418a82870f0a001c505819d0562270c46289930d96279c4e6810f1b320bbc1768133041e04e40d5ca05032e15846f24139800e1a2c1958a210bce07b409c410f87ae1a2c3e387c90f662a5c51b83bb18761b5457784bb011a07d2086c0071416067436580b90cae2734071ca05032e15840de822908f90216055892b01562524042810d13b1021605581af1bf60ac44fe8a1100ca097c4a489a9004e0a1c26b868b138623144c9831512161e141508b130f662a5c0e081c3081a0214095812d026606ac318862f04e20734071810f08ea03fc045882483571a2c61d86d5097a20a441587df0e960cc42f281ab0e5d021612f828705de38743e4810f14a609c42a68e97010a090c51641c380ca097c05589a914220a1c4e18315118a264c3c28b13152e0fa401382b10d1602cc36589e7139a116c1eb8c3b0daa073425684bb08ea120c0e1812b09f20e941a487ef0fce28ec57a8a5303e62d442e541c3850e0ac41778e1d1476103a0e0c3150f0a009c12f868b0cae18dc0bf8c3b0b5e169c40c8827031e0bbc70e8a3b081e045425e41bd833a02040cb8561018e11dc2ff41b99c1e27620d7c0ab0a2506ae18985af068a136c35a410d94d2242a083c77710c502ae0328107015626ac08689f5037206bc6fd81ab0d960b5c71d8a3f0e9a276c78d80a483570ac409b80b313d23cdc25988a7114a28ec41c8deb141a08b40d541af837a19842b88b1f1db206ba0dec6cb1e2e029476289da837302ac086810700ca24b40e78dfb056226ac12f89f5026e266c12041af8d963c6c05289db086206f20d5c99b04ed043605581070356276c22181c3015624b405581ab13b6110c4d5810700ca198c0868a0d035e06e46fd41af8432097c158899b08e20bb450387cb0f9a1e4c3d581ae837306ac4ed8267121906ae3658007014a28342878f168157041c0558ec5038202ac083806504aa06ac6fd81ab0d960b5c33182dd037106ae36582d70cc60b740d541bd87c20cdc0de41ab8d960b5c19a81ab0cc6155c2888ad30a921c7c30c8b1c835706ac58f82670ad225f212ac1c10156041c0328431107a37ec0dcc1b91d0e23ba0dcc28704be0ac40dc82770f8e2a5c68286211e7507fe2c2850b0a7107060558443020e07040e1c571163d01de03b839c835f086428885570cbe009c0d78d68838307040558443020e198c08681c2835f06bc0b781871551070e055828f020e39246fd82870156019412f883b0b71070641e8106815702ac083806501661b2c16b81c10ae2070c4e88e3b02fa04dc38f8a77045a09546fd82b105de1f2c3ae8bc504a2026404582a903fe033a12ac17d14ee274409b857104a2022c059822d163e115c12a82ab059a0bbc59087cb038a1d74694425598fe2c8427541c3814a195c003857101661b2c16b8e3b163e1c7c22b822d03862a3c36741c18156041c032883d1bf60ac414381c1133a274448f813704be090617787cb0eba359c44741c1814a18bc34581c108c60c420e0c25f1536303449141ab9002240a0b3c47f155902ae0838065048237ec1588287016602ac0b381ab02e6095448f40ab8ae21a2c36581ab0ad6381c77580a5133a275c4e789d501560702120c1ab04820b8449e4241800e090212ac68b0d96275c2c586cd13a90906400890883571c4c6cd416784be18f448f411d8d5a1aac1db8b88820f059c0d5810708620f8436582d705ca2af448641078356041c49689e91356019405982d7023a27d4120822d121a35947708dfb1e6e0ac44538a3b1ac209da120c6cb141a149c6bf411d8356041c49689e9135627fc0b38065016604742b58a0706562f9442988a116ea0d7a083c1ab02ce041c4fa82eb135627a40328137004e097c12a82ab158a027c6f8824084ab019409b8663004e097c6158257013e37c40c382550199041e0b382eb035626ac0328167004e041c48641ab8356059c41d8942820f110c55e86450136019412f8107049e2d5c1488f0e861708644448bb9152906ae0d5816705d7027467342678522) (ReplayFast.packedGroup 6 0x28ca00fc0c5016a007c49640b5803e03140328651016a01a400e802509ae23bc4888c4701da11d415582b112260a5463b86ad01ba2472062c0650ca201a4003801d033a031407d89c7118e252c33b887b110e2a5c51d82ed05de019c17089670d2e1b546bd819481f703140ce802509ae03b634580650ca201a400380610ced031601880c5006206740328651021e02d2072c31b06ed0376191818880c30194328887b110e2a5c51d80e4803b007446e88ff1d5e24f201ec9290e1a24440a188ee803b0074018803d1d32241201ec031003a019432880690762009433b803d00ca1944034887d15ea28dc4438a3b10f62a5c0038e9901ba23e479e806081bb3a6447882a3162224ec1274061878a113c38682ed05de083c0958b2509fe123425686d90baa1474312403d803a00c400380379d322422018c01d004a001c47386e1119d007606e83b1006e019432880b500d2009433b887b152e007c00e803112ce24344968a070d2e0cf401e81970ac21b5419a8ece8063019403083690061039636a82ed05de07c40338d7b043e1dcc09e403781ba007400f80650ca200dc05a40dd91d6236445480650ca201a41d8802509ae039446882870cea1a2c032865100d2001c07680dc81cb232c475868b00ca194405a8069004a0a4446780990cea039443e82cb059a294c430835900ba2034021847501f60f2413c40e59196233c14882690212127407240c585620aac00f801d018a0182087c01d006f00dc030402580ca194436582d7004a015446e401f80ca007400f40e591a2233c4658109013201240c485c715e60412062c3cf1225030e4ad82911201029635182930d8d024604e84068113242c79a801280cb01944858949054234846a24009888e15bc18f83550016002456d408593762b0a040c081033501960328a8c8103198c55f805b04122b3a032c081010a10ec7028091052637ec03282a50102021421d8285163e15d42b188ef04be0c12042c08100ca02cc04482830af6024406182850cc638147938447031a03140038293139e02146fd4089821e020405284470122030c142806505260a8c58f8ea91bf615d42b1817f01ca022404289ee821f0244032825f1949029604880a501860314032825f01220a1414982a51bf6021448040c58d9604e2052c15f123d024604080910af6031471280a4818b0204048857b1c4a020403280b301220a0c72b810e814b030c04086cb05ae276c09780a50cc210ec7918f1a812303140488dbb0101031604086cb01860b5c38f85751c4a02460b98ad50122020421d80c5031905ce06180810d960b5c38f8575163e1b2c06182d70e3e020421d80c5818a043c097c6cb13b63c5c052410f81860a14032810f13a2273c04283ac821f1b2c05286cf1e31031604880c3050a020419d806501661b2c16b825f0702031448f832f1245024604086cb01860b5c301871f012215bc68a40918102043c2bd86cb01860b5c301871f050a38940ce800713b6274c6e1809113a9043e061808100ca0a1408784470c061b2c16b871f15a9043e00389db13a6274448f868b0b52097c1c940c38102307c06140e588e22442061c0c301021134072831f021e09247268864821f1a1c43240e581022d9c6d383a71bf60a140408b6701ca356c040844d050a043c0ce8d1d1362191455e89050122241a087c69705620a1429b821905da1f245298bed12860a8448240e581020194059825f050626c4496881d12520b7c49340c3818623fc150893c818702045b381728103020454640858562030a040c0811a460212044c9df13c609dc44d8b74810302247078089010a03941788e3b02fa043c38384d301022cf447f40e5811204bc04280650d960b5c072810f0cc22efc0d781ab1bf61a5c04089d31172261c4e889d7026e06e44ea8dc30aca139c1df85470ec106e61d785dd1966229445188390f5637ac5a185a30c25020616b8007014a195c50184e7079e370c5bb8080835739d47618007014a195c2108a02821f02240428065016606ac22b8ae11d42063400389cf13aa10644e840e5811204bc04286cb0e122fdc6e181ab1dd602944e789d313aa38f46fd8697052e043a044c08901ca02140dc815f037a247a0dcc08901ca02140dc81bd8d963b4c21881d11c920cda0dcc0e5010a367c032808501120394769825f025e1b2c0d781b913ae274410c83af061604dc68d83290bba33644ea41b9800e33e2072c0e5010a022476986cb02be247c0dc8707158d06e61f084310cc20e845638237038615fa0afc007014a24a432b8c65124d039604281b90e0e022456381b9010a1c1c0de8d1f127a057c3d7846d0d3e039425288fe837b029432b8c6505a906e60328089025e02140de81c108622cbc0dc88f88387150c32686bd161d06e62188b2f1212009c2188b2f19fa097c10c81b8838306bc0e08909054a06bc0e089fb13e2275c09b825f014a0c54316862f049e2eec045873f17210706013825f000e08644e988b9130e274454a8137075e2c0c3e68bbd1306346c189851f0f5612dc2588b53153d06f60448ed3010906be4ce8007134d05fe5ef8908811304bc0428065174202246fd40c39cde3412044c08901862f7c47c40c38112030c5ef88f10cc61c1c34182a302be100412740c382fe06bc4908929124612cc68281370185)) (q (ReplayFast.packedGroup 6 0x226451d82f5112620245f9832d1491038e30189c3118a264c3578dbf0b5a16945e1808b00c301840718ac282070a8400940ff89ae305450586eb0dd2222c26580fe819f0a8426b86af000610345998013019e1c0410c81031b7e34845e141038d6a2a9406e403b964200ea06ec40d199e037207fc5f70be20d6402e884b01f712740228b3e81e319541ef8ddc81db262445d8ac281d71aa43748b7104f903764f989e70cce31ea06cc0271a0d033e60a8b3313cd031644c88970e7e20e42f68ba31cd502de4f38e51124102a632a8448814325344a48129122102560038e971586120c2d786ba80cf1bf459940618ae629b44dd4055874e093a026cbc30fa500f65298007146e1adc35d8c4f04261a341c1872e8063120c75b40078d1e1432001c007151e019432882630cee221c51d803d05de04b41768067000621ec54b8031014621f451b87b300aa135c4638967132a1a5c36a86d703e203743d2818f011a1cb43b38243192209c2003ca8f00ca19441318677110e28ec01e82ef025a04ac1768067000621ec54b8031014621f4529800707d202cc3458c4702ba1b5423a847b090607c42c280011442087c45a87a6807b00c400182b112ce01945478263188e120c23d847511e6254445882b3056a194433b887b152e028c43e8a5307d202cc498803d018a04ac09980011586244c74b821a807b000c158806504c600c44b388f305422a3c623848308f61a2c4a888b105660ad415586510cee21ec54b80a310fa294c57a88871476022c04683f107da2f0c4af8e9703b6172c3fd886312261ccc0b183cf15fe2582001ca8f00ca19441318677110e28ec02682ef025a04ac176806710f62a5c01880a3000621f457a8a3700aa135c04a88c7121a2654148803d125a07cc06e87a51296022c046872d1ca60ecc4ff82cd02e2142443c8036807b00c40328651012a000c02a894b121a0a440ba89c5007a0dd42db8060812b2a3c032865104c619dc4438a3b009a0bbc09682ed00ce21ec54b8031014621f45298a370e7e1a2c623815d0daa11d423d848303e216146c8848901160a4404a8252809b019432882630cee00c402682b3056a0aac547887d14a60154054812b02660ecc623847b09062f444788d8f014202d674b894281530e9c026819d0152033a051cd750d16271a026c2ab0062019432882630cee21ec54b8055009a04ac1d9868b1aea01943288055006209a4155804d02560ecc5478263188e120c23d84750cee21f4529815d0d160b8c1d388870f2e21ec00380a30116023406083ed016e2a6417182b30f4a063c3fc80b4816f23bc48886ad18ee0414024891c816b1e5c03282630ca203642d883650b0e1cb4431816902c6069a051c0650ca2015401882690556013409583b3151e098c623848308f619dc43e8a5302ba1a2c4438a3b016e0acc15a8a370e7e21ec54b84d719e236443a58e970b0e161441586d31b3a0f5c5778863137a0acc39f806504c633c43d287d901462e0418c40a3856a019413180bb01461dda026c0650ca2098c33b888714762a3c15580b70062000c43d8a9705ea083c05a868b1aea013205bc9bb14e1013654780650ca2098c33b887d14a6015401880030556221c51d82f5041e033c05a815d188e0fb41f8848308f61a2c046873f0bda0acc15a8af510f62a5c525881109ae001c510874b0e8a20ac42d804d019a06940d180b70b62161c2c286d30a76064c25e40b783b61492026c08b074e09a405b80d901d601344a140eb9ca61f8206cc2b500ca098c32881db020d033e0328a8f04c6194433b888714760bd410782ab0062000c43d8a97016a03143458d74818b01945478263188e120c328867710fa294c0ae888714760bd439f80cf00c628dc6b885ed05660ad402a84d7000e0a245108d0f172206940d187d901c6364474b85870b122c0418c86db02d902d61d3890d129631dc0c0811c80632a3c03282630ca219dc4438a3b018a02d406c82ed000e015443d8a97033a0bbc033812d09ae00c407540dd96ba35c406e403196ba34040188931115e1a5c3b140318e1a2d1c01886c081d7019c328867710f62a5c5ae86af10fa28dc4c888c312c6242434b82a50daa07c464980dd8ca20a2441086d6818b38f405aca8f00ca19441318677110e28ec02a800707d2031405a806504c602cc357893105620bbc23488f0816b1abc032826301660a8c05a82b105de04ac696849f093624245cc8b46818b01943288055000e031437c8946818b0a4c35180650ca201540038b470ffd02d64b1870d168e213434f86a110a100c624f803080d303c4129403b807601fa01ecd65010e123c075803c80c3021c0c081d303c900f608180ff0092010c1024037808e06047b040318e1a048a012c025006224b4143891280630a140be83eb044900961428bc511de023c7298910803f007c0188007006e00f400e801f00ca1944034802509ae16f4386867710f6221c54b8a3b03e601844788f130f020ac447940618e1a135c0328651093e39dc0918931056219f201ec01f00ca19440348007003a009426b8677007a02d4030869701ba1c34062856d05fe24c206ec909128e258c24f8146816b0aac1588519016a24244b1849f0d460a6469386ad0f421b1a05ac5bd0e1a1f1406280b51225031638685bd0f8a2cac47780b58ada) (q (ReplayFast.packedGroup 6 0x97c14383e90166226451d82f50256140422d815f02c6318a0afcf0b02bd05a637684fd0bee0d620b3c5a10d4e1a9442583c109961b8c312816390c225220afc3c104be279c4468899102228ec3cb82f5025613f42568e03169d04f610789490b8e018615081e2801f135c02584271bf60abc1568287000a1a241558e71132623144e1892b027a097c10c80e3001e1ad40c383db044227f2007c4271bf60a1c15682af000a39c44c988c51386012c49582ab027a1a9c352884b06f20214344890b093a086412f84c709ae038c35a8899112a28ec39f87ab05ea04ac00780610baa1b74662861080c3281410c89c3118a190410181e91351003e15682870432097c35a889914760bd43d28789031e0abc283800f0316398403040e39216252415080e2828f131c320864904ba2bb40c3843514d626a2042c7910f26294c3e580071c5a021209ec4c709ae000c35286a71096282c60a86ed0be617dc04480c7121603d61ac849d149d022626386410c922cc4216404b800a0aac2138dfb050e1a2432080b3079e095c12c809f0096022409e8339030e0fa4502845913ce27cc713847f01161adc128888d036e06d40be89ad149627f411989a88113190412c809f136e1a9435386890166031c044860301ea04f6094817b04a2022c6058b070eb62e6a07ac6af05ae1c8c4f9859b026e11fc5be408985ae02cc14e8c7f033a212c505847716420f0c020802d04a2136403f404b8556001432082590006109c6fd82870d12012c0448603136e0f3c05980f5140a06ec0b7817d19de27f207ac6fd0b36032626580b081130674738808880970f3c320804b1ca21bf40a78e71140627947148e39134e08544fd404b89ae190412b89b70d4a1a9c4258a0b182a0f04690890b04a212741ac81b7036613f43718cd6801f22643cb85a514322fcc28385d70fba1c9a002c4270006003c131800512d20ab4157867b000625a414389971396232413180b3110e21f408e8a3b14a6283c4a689690d220a1c35a85a10d6e11d448783e901920bd40958001125e08c402540c992d2243c1508691050e1ad42d086b708ea265c4e588c907d2083c025892f042e000404a813d1401012e1508176800b003c1318671084e1abc15582d70cd204bc1438691055a0abc002802b0e461bac256804b136a262c45e89f1023a19ea025c13702cd00ae348828704c60fa405980c5110e21f451d8a530d6e1ad423a847f0b42250402582f50256000449182310055012e6d28941120622f44c589b507d2083c0158923042e000404a89ed0f6a03d45e1402b9b4a25040bb8902800b1a441438263009600140998147019204ac33480b313ca00ac09cc4ad0271051e00281330256012c348828704c602cc263802b01932da4062887d14a6001c7168031028d00ae1f489090056194c33b887d14a61adc23a8001019100ae33486f1140600ac2fc848f093a1ee2002c28704c60014521402b94060f3c267892906b20002002c04b0d220a1c13180b3000a00ac33b887b10fa20445298f3f000e1adc35a8475090616840a1821d16d216940a3cd8b09121e0c6c74143841e0fa44df89911212251c6d38ec11252085c000809513f604f65e1818301e900ae33886551e1627941e7877b124100160258691050e19a41318b33098e1bc4062888710fa1cfc52980070d6e1ad423a84830bda00140278363137e23ec6c7877b16d20a8448d8bc5137100162d088850fd621f452988870e7e10341318003016604f410e811d0ef6182c3a28309000a0c1c3a0801b068600aa09ec20f09ae0fa44c88909128e369c09e8929042e000404a8359144e081c0c181de827b05dc4a340c584c619ea025c691050e19a4131867107d202cc380812316661bac374888b095a17cc2f88f0b0cee21ec443887d102228ec5298f3f0d6e1ad423a85a100da012c17a812b0002217422d80c502722402062c12b0796098c0628139950e02a2062c05706ee2484022803a80db0e5c6ee89b280970f2c02f83e90096053403688f71202241c6d480950b920e44482831b11f1012e02f86030002288201ec13704c6000c09c81ef007a012c08b80c51cd61b7c6618834827304dc13182b716161f2452986de807b11fc09b826300062dbc15f87c1007a1f244198b61056d04be2138dfa82471c0437586e909963bd2035c13708fe221441c84e510fa294c4438a3b04c60adc00386b7100e01ac3468e5c823b098c443887d1476294c0038e2d00622b0c42c8daa801f003c081c003019f243c392894c801f109c6fd82af055a0aac1f480b3019e198c081800f025e0474091412f8cc6042408ec6fb021e1c94484845f0f3d043e4a3845f1281003e0678dfb02060474007810f11de1a44143817504a2240c7598900801f30ac33182d7016604241b486fb049a09441508157001e23bc72b89b7018e08bc41183cd070e0dbc0ec40c9819224a2091c25718561bac3748d1515aa3274093854508ae13442ba83750bf9047635782d7021e0aa4546410f81922822084cc2b0dd6107c56a41038cc602cc03386fd0dd6132c56740cf921619a46fd8691050e1abc16b80cf13e604dc23f8aad095a1bac37887230c32186c2fb85f112920a840238a58819f19a44e188c5132637ec34882870006135c4a482a1019e279c07f810301c6041e12f82190d6a) (ReplayFast.packedGroup 6 0x1c8c01f86e8819709a415682af00ce04dc26b800513d20aac1f482d70166017c4a580d90542032a06cc157095234b2065c0051a8e252a02fc9c7118e06745a083cf136e031c503805f0ca628845854067800a27a43338995138e231c15583e9016627d459984c71e021c0437885d5007e04ac09982e3031e1d143fe8d59125a34b423a867b110e21f44418797146e1eac64a80cb01b21ca201fc77b125a0f3c4db8f110bfa05ec2ce85931486252c107803f03c1008e00280a513d2199c4ca89c7118e0abc15682ab1422019c0848c2b026e1bec12b809f141a061c6ac892d14fe08644d582b718421dd43e5802313fe1d743c9874703520ed45cd406793d227d40338a10814b37ec06f86690206001407682ab0006045c62f8293023a285c3798143025a04cc09b82e319fa26d445e89f312462d145b781fb03ee19ec44388830f2e1eac0d4860f02de168412980f30149050e00280ed022e0aac1498669023a1bcc50b8d370ef629c2097c9f30ef6248a08bc005039d040e00280ed0556040c33380671666131c37b86f114220d2c301827d0b3a081c2fe83cf125a1dec095837b16e1040e4f486f705260e3436186c504fa165c5bc40df8556001408180ed022e28344b18909052604bc06f8c77128d04be1538946823b09f4374838d0d8a167477141178cd2001407682ab025e047408b86fb0211047607689670dea1bac37484cd0be22144679838c822f001407682ab022e022c334811d121a0a446aa8252822f19a400280ed0556045c08e8137055600145088df71681047637a82930dd21b141c6811c825f03b44f4895b0dea0a4c2c8838d0d8611bc596411d8be23b8a08bc66713ea1bd414981138dd61ba41c684cd020f17c41bb410381da3c0459989e913ca256c149838d0d862e3c2c840ed8d3a1aa44b340c58cd202cc12c8121074e09fa035c39900d9012e35286a71416279c4858085109500f637e8dc28057044c08b80a880331574618400f936603b2002c1030056003c13180050d4e1a243208427055604bc14382ad055e00f433d83e9016621f452986b708ea0064000812b0ef5006613188870f2e006448d8917023900f614383cf04b226dc04f8b85018a21f45298e2d0062001c35b8475007a21ec40882630ce2056478580a9189a3cfc1cc8309023900f6788805f091214c46c7402b801e109c025802b12c627c44618991137e0a1c15682af00d60312015c04b001e109c01e82ad055e00aa01ec04b001e109c458895512ba29cc01e404b801e001434484270096258c15682af02ce242411382391252230c13183e901661274000812b02aa1ad42d081431485012e00282ab001e1a943538427020e0ab41578377020e0a1c044813d0e02098c33886890c8e0fa405983790782012c477867b110e21f451d8a531376001c35b86b5091211d42d08e9711e2241407184ab08b613da071c70109961b8c071404b8782041c143813d0e02098c35286890c820fa4059849d00c212b426586e30096097404f80a91242000409581550d6a1684312820f148505561318c0e809712741e08671170e012c488800106b207f40cc86251e161684514413d8e02098c33886a50d4e1a241f482d701660f3c78589b70cee21f452986b70d6a11d42d0813d02aa0f041e28da908b63bc20aac7010dda05a427e84f713920554100845b0af2215209ec4cb0dc62c8456840898e02098c35286a7098e1bb42fb85f30112031c02f83cb021e0ddc1318701098e1bb42f98089013e1754206868906f2021445588fb0cf623bc483887b110e21f43298e3514961cfc52980070d6e122423a858709fa1d3c0958c2c821f1c0426386ed0bee17cc04480c7015e1a943538b2106ee06741e58701098e1bb42f98089013e0214209804104a2208c0458e7c820f1c0413186410ba6039c4ad88f302720182073c5d3010a23ca071c8610c49021638084c700c30f0424e81688097171c4308060801f109c6fd82af055a001435286a70d12012c00780850c06038c073845f12061c9408740e78c060a1c00189231236245c456891d026e11fc55683790d6e223444988970f66202441c8c950e1e2ed43a58747123220ac3b581071242389c2578a5f1cc2039c0e482fa820f11fc2068cb70eea13044938925103a34ec2828eca81c727cc22f892a810b003c02580050c820aac1f480b3010a095c3f986fb1caa15d456a84571856345456a841f0dda082c2a2819a810b003c02584271bf60abc1568287000a1a943538689132623144e1884b13e624ac1bc813708fe1adc44c8897147620e44dd84e50e8a25243fe890b07720a8469083ef0099003e02580050556109c6fd82af055a0a1c320800f027a038c61586fd013e095c56a8187089a203c12f821902ce0de408388f7115623ec47c808514d5059e35286a706ed041e1bc87250432097c0838d091842226409980071c5a363a083c027126d038e1558427000a37ec15682af0096003c09e84d7050e1a244c988c51386279c49580e3020d04f609e87f30c82095c61580b309c6066c02d80b082c73b9457e413d89ae000c35286a70c8202cc425892b141630541e0890b093a05a4265813d016209720afc20f0c4a171c4a4413d899637ec48586a70d4a212c1438689030e2e1c09e815f02ce1ad20afc6a70d4a212c485849d0782))))) (q (q (q (ReplayFast.packedGroup 6 0xc61378273048a090c395401b800a006c4868a1100de00c44f4803b13ea04dc5228b22807701bc01889e9000a02cc32a806f07d2012433b8a0d1e02221c51d82ef05da04ac107894b00760b4c1678a35009a00041e5848f18c2021a01dc041007500c600283e9016600c44fa813700cd00c6263866900922834780803105a20b3c51a8359000203d4247804b010d01be50b892c803701bc00d407d8caa19dc43e8a53000e103443d88111e7e28dc1f4800108ea2b9435b86bb04260e0c346869112aa2b0a015c005005501be0028bd711ee22ac47d867b110e21f451d8a5305de0bb40968133041e008c4788909143e23bc1088095120a17040c18d491785019e04182ee80af00fc33d404d86da03ea024c2191d3500b61688669146a0d6407a8a4f091e00b43528376808b0b443348a3506b2293c23a848f005a1a242fd40438cd2351c075401b9216004c002800307d202cc00d8043081a01146fd8691009a1c046fd86910cd2012416982d1146a0d6403f83cb098a1b9402b87c914a61ad435b85a108ea01bc312405785da083c0af8efd1291013648580051416086417687c914a62fb44a48099009901264458dfb0d22180c07f86a5109601841e086e302be0bb43e48a530d6a16840718948808b004c0ce86690d5220b4167806704fe04841f3825d08aa159c28a8c80803700144f9813708c60bbc34887c90f9e37ec00d8839105a022c7368253095a06045b88afa8087279c4858013000a000c26b8043182a1c0410c82ed0f921f3452987ab008a37ec34886b51b7e1c444a4404584d21aa4167805701b9010e4f384c71216004c3348045009237ec1688a350d220d6403f8a0b04320bb43e48a530d6a1adc2d08dbf08ea25240c184fd008601f40f3407f86b2293c07a848f1096012e352802c8093242c4f384c7008a37ec34886691666012c376888b00261a94301821910960bb424e87c90f96294c3c986b5028e16846df80af170a25240c28049171208040804045859e0112033c0990395017e2bc8a2a80af0b6c6df40458d5209fc13e86ad01d21bac37686650b3a081c42585fd01ea017201fc005110e21f451d8a5305da366401140318cce2ccc44580851dd100b637385f106ee12745bf402b826e118c177862b0fa1008e018800710b1006e5088b0713e5001600d8003121e000c00d800517b2285200dc0030166001400d825f00562f5413182ab0046242c016805e80470a94011801280570594094892c8047198c379803e80372a3c00d8023055602940158057008a33f43bd806391e22f344774045800619a45ea86f70089015e334800317aa0aac065804582721baa01fc6e90d8a31f41c680630d8500ae15580030cd2029432a8bd507ae103415280670cee00ac43d888710fa22143d9881114761cfc41c8f3f007e015c54480a9189a12b41cc83090de2031c0228137056e0eac5cd877b03de297c045808d16de1a6440d825310de0eec4888183124901161cc804512b9018e2c98376807f1034052865500060a9403382ab17aa19a401f867710f6204479f88870e7e292c0158991137e27c409b8b0b03de01fc0548b9b019a12b404580630de2206c3a385d5125239840d181910325031e152827d0d5a167410381d7054e0dda060c59d040e17f2052c00317aa103415580b300be34da03fc669150d01a6152889c808b001400182ad0089015e099821d1615011651b87470e6a2084730882f048612fc34d84670c7e05ac13a40418d4a1a9c0438a0d0cd219547808061095a096404f84488077283433486550ce210341f481231e02016402b814d07961bac374888b095a17c42f98087093a011442e845b007619e443d88110eca027c60c4023800a344200dc2ab0046006c480804113ca02cc0018bd500be279c152806713be04dc3bd82bc80cf1bdc44e405f8cd21bcc6158b730dd50106001866917aa240401fc2a500cd006e01180a50556000c5ea8b35055e0ab4134800507d202cc01f805f003604ac09b82e319fa262c45e867b136a0a940c7888710fa285c3cb8a3715ea248c6968475192a250402089ed0e5205c46838b3701820f641fa4041854a1c4200dc2ab000619c45ea8b35000a1dec020812f11de1dec48d806908ea2bc433d8a43110e21f410e873f146e325400d8edc80d30a943bd800317aa0fa40598d2d0d8e244415385bb06ee13341f2847306d201a202fc2ab00062f5459a807f026e33f4152805e80ff0aac01f804100062f5459a866704d200141f482d7016601fc0ab8d2d08ea031c15186bf0dd612b413584e11281031e0018bd507d2031c065c6f51211031e59a8667071a31f4253407f8cce0a9403382a51a8e251a033c6f51d1216443748c7d020d017e59a866706ba044c4f840419682027c0bd825101162e0a01fc00317aa34dc016c6670de60422011c0a504d200141f480b313d2008c35386a5010e00fc508802d1ab224b402f877a805b0014134803f14221a9c3528087055e0ab4155802d0081017e09581371a5a243424e89f48083001415583e905ae02cc4a580410e4a0362020ca0d0d4e1a940438085121900b65068b41136e017c05780c702562c84020802d078601fa01fc00507d20b5c0598e71151a35646ae80d8804700144f48667014a0abc156826905560b5c011867100ce135c09b80cb0c06) (ReplayFast.packedGroup 6 0x8f207accd9131d03ce2ed898e805f00bc4c740ef879e263a076c3f9131d03ae2e8898e81d33bec4c740e78e06263a071c23f131d037e65b898e81bb23f44c740d997b6263a06bcdc3131d034e724898e819f310c4c740cd90e2263a065cc63131d0326199898e818f17d44c740c58bde263a061c197131d02f62ab898e816f19ac4c740b58cbe263a058c55b131d02be2b2898e8157158c4c740a58ab2263a050c55f131d02562a4898e811b17cc4c740898a22263a043c5350671021629a8336810715544c740818aba263a03fcab5131d01f618a847f169225b41f940758b52183202fc675110e28ec02f82f480df11fc5844069887a315a033c3e108661012031c4471bdd0186330843b0d05007e43d867a8003000400f405f8f2e28ec17681a90362042c0fb827a80b710cc03940598a222e2a02bc2c5171901560568484809b107419a404780ea0d4a022cd1711e9010e58286b2807f198c5cf403b946e294c643403785620a1c34580650ca221ec443887d152e28ec5298c3b0daa0bb40ae8607015500c635a86b7070a07fc111402b986a19ca00cc2a1006e011c2988119020900462b78b9e801701944a4870b1265001604d82510cd200ac02a8409030a102c5f083e307c2093c15082a505220a141b8800b002200fc0028447182e252402289330062244433b888710fa00ec51d8a53008602d44a54005813619a4015824f05220154205840907c609440058011007e0f8419a8005003100fe069804d01ad00661f0866908ba006401f80b1021a03f200cc141162a048407e400581360944015805508120614127801107c60f842058291000a112c00c80fd02422c54077405581362562026cb8501f9012e56e89328087233c4a0894b126236644dd848108f236546c740318caa24fa015c03100560ff45ee80f905420a4414284a308ea0dc404d825117c2002c07080450cf600ee43e8a530092252a018c4a1092600ac1bb83fd07c22f7407c82a105221264251809b12922f84334825115aa2c7c00581850df603842e78abf0062167c0cc81d480630fec1e9819a80572f7415084a10926026c01d866906ee1a94021864d0b3225245f0866904a2005c2038431089600ac55f819b00b60b44018403b8cd2124c250803b00860dda01dc09b00760a02024c04b0d6d00ee25183710cd211d424984a117ba0a1414882a10076252c024804b8d2224c2024c6710d6e1cdc44986531e162a0c219867b04c6239201dc981129e344c3488043007625ea022c045122a0994469404584c609844664041850e019a00cc04107c6192c16c809b06e219a4133824f04a22afc15282a101f203dc00b801902b6046c50e401980b201ec0cd81d50032173c1c8859f06ed010e3528dcc8083026c127825101f20dca01fc3e301dd00f60be856d038900ee2158c4a80631bc437e84d0805b0e6c64c85ea805719a47778abe8027065c53240058cc61bf45f54003951e000600180cf0002097c05980050252203a002c00104c6097c00180b31216004c15080a080030004002802b005a33f4033890b0de6000c0028cfd00ce242c331800117aa0fa40188d1505de1f3c41c8d011212240c362838d08ea129c5da846b11f2158c18140318cd234546808616805b2f64000402b800600045ea86f700d200ac48586f71a0223c468c8b5e8057000c00086f700d2001401589090092018a015c00300021bdc0348bd5005616d468086c2805700ac37b82468057126c5ac402382960dda00dc55d1ca900066888001000a006c011802b120633f423182ef0d221f246fd8b0701160152015c0230cc6001473886fd15aa113447c802700562d5c484402b8dfa24042718e3702c5008e0028023026a37ec34884630f3d008e33180051ce21bf456a844d004637ec348802d00562ad44ab82191d5a1f243e58a5315be2fb401389a280570674059802a805b067405984e30057020470c4023859e0a44021401b8002198c002801b11de008c206802b1206118c34486911bf60b3c062402b8842241c32d86fd029e38e447c82151209008e7288909000a24046718e71120633f423f8ab11769006e000800517ae0a446fd869108c63694331801b17ae1bf456a844d0a6e1bf4150840d007a38e44a28937128630bc10a401b800a006c1488dfb0d22118c6d286630ce239c437e80b71242279471c814f13c202f44cf401b800a006c1278e710116336c583813717d1006e70489208003006c6ad800507d202cc08f802b11ee22ac47d867b10f6221c43e87b31476294c17782ed000e04ac096813300460e9c47986910d6e11d400080308057047c00280b3052200ec01586550cee221c51d89bb05de0bb4095812d042201f2015c2a1127e001402482a1052200ac3348da51262369c38084c7010600b46ca8d9901121baa01dc2a10522047c002803b081a195433b887b110e21f43d988111476294c79f82ef05da001c096813312621a440358935007e00c651081eb006100ee1508291023e00ec4988da7126a24e445780568077047c015803b0d223694380804105a6011451a84c70dca0f2c490805f14562c844cf856d0ac218944f18f0b0b4218da020c7010cd202cc0208921027a1bac064825880831c04334888b098e2ccc03086a5021e247201dc291005619a44ae80c30e02131c02280e70dd5)) (q (ReplayFast.packedGroup 6 0x228405189cb07320e5c3de841681b703644df801f0082028406d88d901f221ec33c82650216246a07cc12307320e5c4088a97082e028c04f87211395036e0bf809702a2036c0cc8127032a08ac61f40d9803e010409189c701aa26e41cd83950b5200ac30640d581aa24e2067c39b072e0e54339887b110a220c52587eb0f5605841a18bfb0c1902fe09180918262028a038c397072a099409b404186c60d841ad805300a2013c3288655036e272a00fc01f00e202fc02080d906ed01060388091003e033c09180f91396194402040f98cd2052a06cc3e3032a2c3a067ce4513850246038809115aa270a048c9b901221414329810d14963d12048c123138e007c03880bf01220364050817f1386066c0d28475032a0ddc61f80dd018a01e44d9861f0dda19542d089cb0d160b240514091803e01c405f836306c20d6c0298051009e03f44e180910c9e194432a89cb001e052c060c08d09ba0dda048c99900e2007c07e89c3024602fc1b1836106b6014c028804f0122003c05b8de1032a03041bb887b029604ca060c01f00e202fc09189c708ea06541bb814b1396028c5ad889f0362294c4b78c67050a051205fc17302e2066a048c071003e03f44e1807b8ce60e641cb8395012101c600f8123072e0e540ac819302ce05544e189b311b2266419a865500e226e403b8c3710f6221454b87eb01460d1c4e580270026246a03bc65507320e5c1ca811302321f9443d8857068e19e43f680be80e319541cb839500e2044c08b87e510f6246c1a381a90ada05f40108263038a08ec4b740718caa048c06780599396010665a80a2803f0e5c1ca8041136601dc0da89c30caa007c0b381550ce623644cc833510f6221408987eb068e009c07d891a803f26fc0208077036a270c4d9865507360e54038896f036219d444187ab0c1a0a2c2d082191272246c00f805880e3048c4df8041036a270c4d9865500e2272c03d830d014501c60208077036a270c4d9865507320e5c1ca807101f22664339809190f6221440887eb08220d0c1ea830f012101c60208077136601c4089886880e326fc1cd83950c1a0a2c2d0820f1272060c14d81df03ce030437682c702a601c40d24077937201dc083c1b5138501de09189c7137e16a402089b307360e54306886d150630da020c9bf06c60d841ad805300a2013c020896f00ee193c05b80eb020306bc6c54077937e070c0c983e106c60d841ad805300a2013c53a8077010a194c07581071b1503ae09189c707360e5c1ca812080ef26fc0e1819307c203244cc807b139601dc048830f029901de020896f0386064c03b88d904ca03ac48d407782a2025c0ce81a501c205c403b407b8246271c1b1836106b6014c028804f07320e6c1ca868b0ca22b342d085a91272362c04483248083048c4e381c307320e6c02089cb0d160404369805d91422a0c0d88b5a8083064c0e081c303620f84576866706c60d841ad805300a2013c0e480410dd61b9c092820d00ba01ec0b5848880f7067403d819a8083048c4e386a9008225520e4c66703260f8415586eb0d4a1a9c1bb8171161d070e56389c2838304ac0ce816b11f505361cb8395029a19ea0dec15b0d0506ee0b28ad4821f0f5c08741b990223d1200fc01f0227196c1cc8397022506de0ba800e82870e641cb83950285048e1b1804f00a601441ad836102462a320dac15915a906ce4b7800311b101fe03f8d8a82230e5c1ca83150686044433941b184c2098c48d8be311b10516161814502a608ac16082fc835f18ec49c41ab87320e5c0784123854a1222057c123015d06a632d86788173040405c41a789ae1c7a0d2c4ff0f3d068e27e879e833b13ec3cf419b89ee1e7a0ccc5010f3d054e0a9879e828b05143cf419789861e7a0cac48b0f3d05460a8879e832710bc3cf419188721e7a0c7c4350f3d0636227879e83170f2c3cf4189878e1e7a0bfc3c50f3d05ee264879e82f3132c3cf4177898a1e7a0bac4c70f3d05ce1e0879e82e312543cf416d8e021e7a0b5c4990f3d05260a4879e82d31c643cf4167888a1e7a0b2c4510f3d058e38b879e82bf1c143cf415b886e1e7a0acc4430f3d055e37e879e82ab11043cf414f800226ba02cc17900b105360888342828f11fc2434137804e0d1c0888678823f19c408f879f07320e6c3f287e9152e20d414f81370b1d050e1eb8e4282831abc0a08135135d050605780b507320e5c1d089b3027a105c04f80c304b504f6338811f0f3e204453c88311142163c0518137826e04e64e586ff12dd04d6338811f0f3e1abc001847f12de121c37f88310267272c54b80a282530e641cb8395087e1144094412f823626e2096c399072e0e54225843f08a226bc094c9b30f3e11fc1eb873882470e6c1cb83950aee15c44df89b9024316a4282884e823f270c37e8717023b272c032896e82370e6c1cb83950a0a0c546ed41198a0a043208bc399072e0e5401383470fca044e4088a4b082218e4086410f986e3154208410d872e0e6c29c410b8186300c16080ee81eb034c6a580f4821306141ff4107863e0242082c47f0ddd040e21f861d0d0501f62238406808711fc18a85a900fa18d431c80428203194403240c18a6a030207fcb3b131d016602c898e8027004c4c7401b8036263a07ec67f131d03ee299898e81f32d944c740f78a6a) (ReplayFast.packedGroup 6 0xbc4e58651012100be1b1804f00a601441ad83610026270c7b288d904ca00bc00780c9016e00244d7800312de029409189c707360e5407380cd137e19ec442888310721eac0a3860d031e05d42d0842317520f94072402f801226bc00981ab1385009e7b288d88037004c4e18123007e017400d815f00b1006e009803f00ba009c4df801b1332048c4b7871b001226bc00188d906c6013c029835b06c2014400989c30056362c1cc8397005e26cc03680f11022098443d891b1896030c56b402f8cd20d8c027805306b60d840288013138600ac6c5839b072e02b40178c4b10f627dc12d405d824600fc00989c300af00244d789c7014e051a01fc01b1332048c4e38009135e18ac31780630026270c3298363009e014c028835b06c2195400780c90ca2272c00489af031e01040af8c790365006e00989c3001226bc1b1836106b6014c028804f003600fc32886551396003c0af896f000623640c8896a807f006c00989c3001226bc1b1836106b6014c028804f0222362c01389bf003e060c49c40278026270c0918009135e05b40b489cb12de02e4048401f8026033c4e1401b8026270c09189c7001226bc0a38835150619cc00d891b0026270c00489af0246271c0a38833146e11fc1b1836106b6014c028804f07320e543158653084a37f46c585a1011205f4058852c8037004c4e18009135e048c4e38147106a2a0c1b1836106b6014c028804f1d3a30943398c3711b225bc328800f00ae272a009c009135e048c4e3839b0ce200fc4cc806100ce004c00f847f015e121c48d8831106e2a5c3d580a313961bfc37d896f09e226fa009c067007e266400489af0246271c1cb83950036246c009847f090e20c441a88110fd201ac1a38b93004e2362009c663007e2664033801b12360d8c1b0835b00a60144027805d00fe019c01f899906c60d841ad805300a2013c341801302b6003a02ec067007e266400489af06c60d841ad805300a2013c08d805d016a06f40074067807e2664338836306c20d6c0298051009e193c033801f0d06056c4d9865b00ba01fa033c62f0c56048c4e38009135e018e23f8487106628dc529806280c319c409189c7001226bc68a801f08fe121c4198a3714a60184315862f00c709b435b40619a2a00244d78123138e04d446c8663025a1a1201fc009135e048c4e3806100c6019c09a803f11b1019e0318061001226bc327862b173e1a1446c843b0006295409c4063801226bc09189c70ce2018400f847f0aea15bc05589bf137203ac2d4862b0a823682030c061136634542ba856f015626fc4dc865b01d5017609189c7001226bc1cb839502860c54316865b1a1603fc2d489be803700244d780d71c7604ba009c009135e048c4e3811711b204a4341400980ba270c3318399072e006c00980091332018c4d9805d1386048c03388d900ea1a0409e8417138e047c1ca8347004e02ec48d858f0282044c418407580ce2364004899900c626cc00d805d1386048c4e3839b072e0e54057891b004e045c1a38081017a1fa44df89b910da01d2033c0130012266403189b3003601744e18399072e0e54225809700ce0f5440a8ee70e71019e04b844b0501018e02e89c308620f84004899900260e5c1ca8063012e019c2038475061e35bc243406380ba270c218801b0246271c46c8063123602bc58f4063803600244cc80270012266402e89c30246271c1cb8395068e047c563401b85d6002402e89c306c60d841ad805300a2013c00d8d8b00c6022405e807b13660cd432c809513962c7c68a81090dba193203dc05d0742270a031c36306c20d6c0298051009e195c03d401b80ba270c1b1836106b6014c028804f00fa26fc00d865713961bec32d8ac7001d006e03e89bf00ba270c031801a80fb18ac09189c707360e5476d401b80ba270c1b1836106b6014c028804f00360e84007401b80ba270c32c801b1395018e3158123138e0e6c1ca80811db626fa004c05d1386111c1b1836106b6014c028804f00fa018c6c580d3010e0022031c05d1386111c05f806300ba270c331809c80fb018c02e89c30cc2026c03e89b9013b03ac5d389be80fb0f8402e89c3063e027403e409b80ba037c4e1406380ba270c223836306c20d6c0298051009e032c007806312de019404d89ca8197196c05fc0ab163d018e02e89c300c6272c32b80de80bb0d8c1b0835b00a60144027805d0ca201ea02ec397072a02fc4cc867300ba22141878bae817f0c8402e402b805601da04dc00511f501760098399072e0e54339887b110a204441c84df08ea23ec04d840907aa0f8420889b28027048c4e3836306c20d6c0298051009e0e641cd83950026007c02e815f02d2272c4df868b0ca22b342d4810080bb0d8c1b0835b00a60144027805d00f7272c002848880ef048c4e3839b072a01d202ec96f0246004c00f865100ba028a00fc9c302c6055c08e4013820e007c02080d9137e004c0ba89cb017e06c44b78145009b0a6c49c401381b226fc00f804101aa26e409189b300f6059c0aa804d11b2266403b8071123619cc43d8a970146004c4e5407b9366007c02080cb00f62662065c0d9137e007c02080d5137205fc06d896f036219d405f887b1396292c0bc81190196218449c40db803e010409180d513720e6c1cb80db0a0a14e442b88530fda))) (q (q (ReplayFast.packedGroup 6 0xebc21f8779095a31e2008c47f002215bc3ba8643127e14ac1eb82f9061e04fa01fc5dd0d161acc4468895152e1eac4b88b43127e1dd449b403d805e002c4a4803112661bfc4a6868b119e00b449e847f0056251c5d689110b52010c3598937111a224c44a84531496211c3d580bf0bba3ae475f819f0c1d00c646789490cc600bc00586af00560b5c0d38947175a2444016893d007a24dc0218030807b233c10c801108a6250c34280ab0a0a00f449f83d70b5211fc2c68df90d76022c146403d88a61a1405582d70206015407b89310b7e01a4037812b113228ec5938b8c805f233c01780359d3223c2017c8cf129206ec017803192863d94467402f9292233c018894b005a24f4021893708a600ba018c02d127a252c4678bad122225244a3802f02ca10fc229847f127e24dc1eb86631c6e250c45983f3100a202c525877d1a2a020419582331b5e0684548402f95aa2522016c8cf1292371446789490cc62abc467802d153a250a016c02f001600b40158947012e2b24128816f19de1a441d6402f9292002c017894d14a200b45d689110056251c0ee81570896034c0558943126e0ebc7058691075a2b22017c065126634f4564400b9292252c0058db4805700ac4a4402d850a2b22014c7150dfe04ec4a6402582ae058c014402184c209a404b8ac900b60944142893f0caa00944a682b10042291c095877e804b2b2416b8025000a1abc154402b8df61c54014c94d00ca24ca013c24f1a02252a012c005159234044864023832201ca007c0290e861d0400a800f0b0a314a010c1670ce61e8c676401f8656141418a887b10fa22144088a4b15ea1fac2e48c4d046614e45d28b4d068604540fc8b510c0a00b200ec08f0292038200dc18b011a189200cc5a90576224c359862b0c662112004c00900bd005e0048030802b002440c401380121d1a007c0090e89003646780031265002600989c3001a194c02b8013138600343298397073200244d7800f021e26ca007c013138600343298123001e05ec0ba89cb0146228c45087a9150600644b78015002d00660068363009e014c1ad836100a2004c4e186530232362c00c891b003a2be401a89988033003400989c30ca60e6c1cb8b630a7e09940c3859511b1003e00989c3001a194c0078999010a006c4b7801d123601c400c401d86c6013c029835b06c2014400489af0026270c00686530236362c1cd8397072a05f400f89bf1c7e08ec0c3803d0a7e00846b988568037003400489af001e0214001801991b2064463c4017801226bc00188d90246053c012801c801f063c00d8009135e19bc007891b12d62364001896f002e12441608c5c802f06240a981a4801f00244d7836306c20d6c0298051009e003c00b8d8b003225bc0018026803301341264017801a004c4e186530232292c43d8939002a2fbc4b740158026270c006865304c219d2007c1811271003600989c30246271c01789b9002e00344df80770b5221ac529802b14ee33a2006c02f1372004c4e18009135e048c1cb8395001e266418a83430fca2a5c00689cb0ca2028a006c395005e26e40078999001226bc18a839706861f944088019016e003400b803f02e6023400a40198026270c00489af073226cc32a806c802b006c0ba84dd0045003e0068017003600244d78123138e0e641cd83bd02fe051c01f8831061e204454b800f00d60a7c06e80c1139500360068019002a01644cc4015803200bc00a89b880330064006802f1372006c00989c3001226bc1cb83950c5a194400789cb1332023418a82e71a15006600b802f1372006c00989c3001226bc1cb83950142266418a8343007e1f9c51b80150c5a18bc32880411a160fcc4e585a108ea02340d18eff0c49005600989c3001204444d7400d802e00bc004836306c20d6c0298051009e0c3c01f800d01420c9c1c4838b002a24e400c8488807f048c4e38009135e11fc0a38833146e0e7c627400d861e00bc00d8009135e00fc193800d00ba011c3138061031a2364001896f046a24e2030c01b0026270c0918009135e0e641cb8357019226cc32a83d71bba204c53c8a3711420fcc05184751396066c0cc817700f203b41bb4047801226bc09189c7011a164c023405d803600244d78123138e187c07480c5008f272c1bb868b14aa065c1f280b70192063c211403f805e26e400d8013138600244d78123138e0e241c5861f0c52023406389cb0d16194452a81111332063c02e4017805e26e40b78047137e005c01f405d83320f440cd40478026270c09189c700ee16a4435886d15ea2a0c628403f805e26e40b7803f13320164007c0a10036004c4e1836306c20d6c0298051009e194432a89cb001e023406480dd09ba038c1bb8a35077a011c66b405980ae05fc02c40578026270c091805680b3028400989c3001226bc1cc8059037201b202cc0c9031e0d3a01fc013138600244d78397072a0c541a187e715ea14943168110805f02240178999007e01644df8083030a33dc29740598026270c1cb83950cf6221444187eb0f560d0c6d0830f127216840e3403f8026270c00489af007e25bc001826111b22eb448d403f8026270c01f891b04ca009a01fc0b1007d00be00489af014a3d9446c800312de00bc48d803f82fa2f1407780c305ee06fa017cf6511b2004c4e1812304ca) (ReplayFast.packedGroup 4 0x1a4401c818d087a11fc49f86550e6d002600b800d1a0200cc006893307d2005c1428001129a19a412c894b00360024068825108fe002c5c6893f0caa0fa4000894d0cd2096404f8257030e0cec0018935115e05bc1b48f65002209841be894310f6221c40381050152311400c8a4b0f2e0c5c28d84ad096a12bc3448947035a1bc4007808c8013252c00d847f1266002c0068b8d127e0f5c32a83e9002e0a14000894d0cd2096404f800910f621f4403881114a600ec1878765082a1adc024808b095a0ca4344829101c21bac27a8350803700340c6801d11e1005e73d800c80230da4612800a801330dc0054007801a39ec0058011122200344998285004a09240138c2510fa294c1d38931000e01bc011893e800f24cc0088911074e24c400580250492009c13086551e96002c32a8285126600340088911004a0fa4000894d0492009c49b8c2510fa294c003887b149605bc1308003126a22bc1d380091262083c0ee8691128e1ad42d0801b0656007c00b401b82da006c079402594de0032008cbad0019002e012800b016600440064025927a00444998065129a001447840119a9e23c2005c949005e0094017802b128e002c016893d119e252401889330dfe00f44a180f512661bfc4a6868b08fe195c2ee803f0b42004449b8029010a)) (q (ReplayFast.packedGroup 2 0x1c467800504ce002c4a58e9d10fa294c4438a3b10f62a5c4a6868b0ca224cc1318935115e24c402582b1006e36546cc89bb02ba319c36a86d7002611841c285e30029001e0058ac917c6244401083a7126100060068007006a003449983e9002e0a14000894d1cf200241688dbd059e24c4005894b0552) (q (ReplayFast.packedGroup 1 0xc00080931195000612881810001001641d8001800a00045454005849a000669e8001000a24f45ef88f0800b000449e8e0f11e224444998001127a) (ReplayFast.packedGroup 0 0x301008a000404c80051992)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1686676 : (runProg 6 (evenMask 217) (s1686676,get4 s1686676 0) p1686676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h22 h44 h52 h58 h64 h66 h90 h91 h92 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s1686676 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z1165 71),Z4157,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2156,Z2858⟩,⟨⟨(R u1 Z389 1),Z3861,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1498 u89 89),Z2343,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z702,(R Z3972 u14 14),Z702,Z702⟩,Z1656,Z2487,Z3298⟩,⟨⟨(R u90 (R u66 Z907 66) 90),Z4077,(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,(R u37 Z1910 37),Z2698,Z3489⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,(R Z1206 u22 22),Z2205,Z2907⟩,⟨⟨Z494,Z3883,Z494,Z494⟩,(R u90 Z1543 90),Z2373,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z742 71),Z3991,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u66 Z1753 66),(R (R Z2562 u52 52) u58 58),Z3315⟩,⟨⟨Z973,Z4107,Z973,Z973⟩,(R u101 (R u71 Z1999 71) 101),Z2753,Z3545⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3769,(R u66 Z286 66),(R u66 Z286 66)⟩,Z1233,Z2260,(R u121 Z2935 121)⟩,⟨⟨Z557,Z3929,Z557,Z557⟩,(R u91 Z1584 91),Z2408,(R Z3205 u122 122)⟩,⟨⟨Z788,(R Z4010 u22 22),Z788,Z788⟩,Z1831,Z2620,Z3351⟩,⟨⟨(R Z1020 u92 92),Z4125,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2051,Z2792,Z3610⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3820,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1412,(R u37 Z2278 37),(R u121 Z3028 121)⟩,⟨⟨(R Z598 u92 92),Z3953,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1612,(R (R Z2458 u44 44) u64 64),Z3247⟩,⟨⟨(R u1 Z817 1),Z4060,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1879 37),Z2680,Z3437⟩,⟨⟨Z1125,Z4141,Z1125,Z1125⟩,(R u121 Z2093 121),Z2815,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3710,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u71 Z1172 71),Z4161,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2168 u122 122),Z2869⟩,⟨⟨Z410,Z3866,Z410,Z410⟩,(R (R (R Z1525 u14 14) u22 22) u26 26),(R Z2354 u14 14),Z3105⟩,⟨⟨(R u7 Z710 7),(R Z3976 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3302⟩,⟨⟨Z918,Z4087,Z918,Z918⟩,(R u101 Z1936 101),(R u37 Z2710 37),Z3501⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3753,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1215,Z2220,Z2911⟩,⟨⟨(R Z519 u27 27),Z3895,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1550,Z2378,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z751 71),Z3995,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1765,(R (R Z2567 u52 52) u58 58),Z3319⟩,⟨⟨(R Z992 u52 52),Z4111,(R Z992 u52 52),(R Z992 u52 52)⟩,Z2023,Z2764,Z3555⟩⟩,⟨⟨⟨Z293,Z3780,Z293,Z293⟩,(R u90 Z1331 90),Z2264,(R u121 Z2940 121)⟩,⟨⟨(R Z569 u44 44),Z3937,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1589,Z2415,(R Z3210 u122 122)⟩,⟨⟨Z797,(R Z4014 u22 22),Z797,Z797⟩,(R (R Z1844 u44 44) u52 52),Z2641,Z3385⟩,⟨⟨Z1041,Z4129,Z1041,Z1041⟩,Z2056,Z2796,Z3615⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3826,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1447,Z2299,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z628,Z3957,Z628,Z628⟩,Z1623,Z2464,Z3259⟩,⟨⟨(R u1 Z825 1),Z4064,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 (R Z1888 u5 5) 37),Z2684,Z3445⟩,⟨⟨Z1129,Z4145,Z1129,Z1129⟩,Z2117,Z2829,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3716,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1187,Z4165,Z1187,Z1187⟩,(R Z2191 u44 44),(R Z2883 u64 64)⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,(R u90 Z1532 90),Z2361,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z719 7),(R Z3980 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1723,(R u121 Z2516 121),Z3306⟩,⟨⟨(R Z942 u27 27),Z4095,(R Z942 u27 27),(R Z942 u27 27)⟩,Z1957,Z2722,Z3509⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3758,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1221,Z2252,(R u57 Z2922 57)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z3907,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1557,Z2385,Z3178⟩,⟨⟨Z768,(R Z4001 u22 22),Z768,Z768⟩,Z1791,(R Z2592 u122 122),Z3325⟩,⟨⟨(R Z996 u52 52),Z4115,(R Z996 u52 52),(R Z996 u52 52)⟩,Z2029,(R Z2776 u22 22),Z3587⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3786,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2268,(R u57 Z3000 57)⟩,⟨⟨Z576,Z3944,Z576,Z576⟩,(R u91 Z1597 91),Z2430,Z3231⟩,⟨⟨Z803,Z4051,Z803,Z803⟩,Z1866,Z2645,Z3403⟩,⟨⟨Z1051,Z4133,Z1051,Z1051⟩,Z2060,Z2802,Z3619⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3830,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1470,(R u101 Z2320 101),Z3052⟩,⟨⟨Z679,(R (R Z3961 u14 14) u22 22),Z679,Z679⟩,(R Z1630 u64 64),Z2471,Z3263⟩,⟨⟨Z868,Z4069,Z868,Z868⟩,(R u101 Z1895 101),Z2688,Z3470⟩,⟨⟨(R u7 Z1139 7),Z4149,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2135,Z2834,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,Z2197,Z2887⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z3879,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,Z1536,Z2368,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z733 71),Z3987,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1735 u2 2),Z2541,Z3310⟩,⟨⟨(R u91 Z961 91),Z4103,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2738 101),Z3519⟩⟩,⟨⟨⟨Z185,Z3762,Z185,Z185⟩,Z1225,Z2256,(R u57 Z2926 57)⟩,⟨⟨Z549,Z3921,Z549,Z549⟩,Z1569,Z2394,(R Z3183 u58 58)⟩,⟨⟨Z778,(R Z4006 u22 22),Z778,Z778⟩,(R (R Z1817 u67 67) u97 97),(R Z2615 u52 52),Z3333⟩,⟨⟨Z1003,Z4120,Z1003,Z1003⟩,Z2034,Z2784,Z3601⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2272,(R u57 Z3011 57)⟩,⟨⟨Z594,Z3949,Z594,Z594⟩,Z1607,Z2437,(R Z3235 u64 64)⟩,⟨⟨Z808,Z4056,Z808,Z808⟩,Z1870,Z2676,Z3427⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z4137,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u57 Z2070 57),Z2808,Z3635⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3854,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1487,Z2332,(R (R (R Z3076 u44 44) u52 52) u58 58)⟩,⟨⟨Z694,(R Z3968 u14 14),Z694,Z694⟩,Z1636,Z2483,Z3294⟩,⟨⟨Z903,Z4073,Z903,Z903⟩,Z1905,Z2692,Z3479⟩,⟨⟨(R u7 Z1148 7),Z4153,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2142 u58 58),Z2843,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1167 71),Z4158,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2164 u122 122),Z2859⟩,⟨⟨(R u1 Z398 1),Z3862,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1499 u89 89),Z2346,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z703,(R Z3973 u14 14),Z703,Z703⟩,(R Z1657 u92 92),Z2488,Z3299⟩,⟨⟨(R u90 Z908 90),Z4078,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 Z1911 37),Z2700,Z3491⟩⟩,⟨⟨⟨Z158,Z3743,Z158,Z158⟩,Z1210,Z2217,Z2908⟩,⟨⟨Z497,Z3884,Z497,Z497⟩,(R u90 Z1544 90),Z2374,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z745 71),Z3992,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u66 Z1757 66),(R (R Z2563 u52 52) u58 58),Z3316⟩,⟨⟨Z976,Z4108,Z976,Z976⟩,(R u101 (R u71 Z2000 71) 101),Z2754,Z3548⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,(R u57 Z1253 57),Z2261,(R u121 Z2936 121)⟩,⟨⟨Z558,Z3931,Z558,Z558⟩,(R u91 Z1585 91),Z2409,(R Z3206 u122 122)⟩,⟨⟨Z791,(R Z4011 u22 22),Z791,Z791⟩,(R (R Z1839 u44 44) u52 52),Z2623,Z3352⟩,⟨⟨(R Z1021 u92 92),Z4126,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2053,Z2793,Z3611⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3823,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1413,(R u37 Z2281 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z599,Z3954,Z599,Z599⟩,Z1614,(R (R Z2460 u44 44) u64 64),Z3251⟩,⟨⟨(R u1 Z819 1),Z4061,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u37 Z1880 37),Z2681,Z3439⟩,⟨⟨Z1126,Z4142,Z1126,Z1126⟩,(R u121 Z2096 121),Z2817,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3712,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u71 Z1174 71),Z4162,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2169 u122 122),Z2875⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,(R (R (R Z1526 u14 14) u22 22) u26 26),Z2356,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z713 7),(R Z3977 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3303⟩,⟨⟨Z921,Z4089,Z921,Z921⟩,(R u101 Z1937 101),(R u37 Z2712 37),Z3503⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3754,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1217,Z2221,(R u57 Z2919 57)⟩,⟨⟨(R u91 Z525 91),(R Z3897 u14 14),(R u91 Z525 91),(R u91 Z525 91)⟩,Z1553,Z2381,(R u121 Z3149 121)⟩,⟨⟨Z758,Z3996,Z758,Z758⟩,Z1773,(R Z2588 u122 122),Z3321⟩,⟨⟨(R Z993 u52 52),Z4112,(R Z993 u52 52),(R Z993 u52 52)⟩,Z2025,Z2765,Z3557⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3782,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2265,(R u121 Z2942 121)⟩,⟨⟨(R Z570 u44 44),(R Z3939 u14 14),(R Z570 u44 44),(R Z570 u44 44)⟩,(R u91 Z1590 91),Z2418,Z3211⟩,⟨⟨Z798,(R Z4015 u22 22),Z798,Z798⟩,Z1848,Z2642,Z3386⟩,⟨⟨(R (R Z1044 u5 5) u22 22),Z4130,(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,Z2057,Z2797,Z3616⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3827,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1451,(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨⟨Z635,Z3958,Z635,Z635⟩,Z1627,Z2466,Z3260⟩,⟨⟨(R u1 Z830 1),Z4065,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u101 Z1889 101),Z2685,Z3446⟩,⟨⟨(R u7 Z1132 7),Z4146,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2122,Z2830,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3718,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1189,Z4166,Z1189,Z1189⟩,(R Z2193 u44 44),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z3876,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,(R u90 Z1533 90),Z2362,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z722 7),Z3983,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1724,(R u121 Z2519 121),Z3307⟩,⟨⟨(R Z943 u27 27),Z4097,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1958,(R u101 Z2729 101),Z3510⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3759,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1222,Z2253,(R u57 Z2923 57)⟩,⟨⟨Z546,Z3909,Z546,Z546⟩,Z1562,Z2388,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z775,(R Z4002 u22 22),Z775,Z775⟩,Z1799,(R Z2593 u122 122),Z3327⟩,⟨⟨Z997,Z4116,Z997,Z997⟩,Z2030,(R Z2778 u22 22),Z3589⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3787,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2269,(R u57 Z3001 57)⟩,⟨⟨Z579,Z3945,Z579,Z579⟩,(R u91 Z1598 91),Z2432,(R Z3232 u64 64)⟩,⟨⟨Z804,Z4053,Z804,Z804⟩,Z1867,Z2646,Z3408⟩,⟨⟨Z1058,Z4134,Z1058,Z1058⟩,Z2061,Z2805,Z3620⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3832,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1471,Z2325,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z685,(R Z3964 u14 14),Z685,Z685⟩,(R Z1631 u64 64),Z2478,Z3291⟩,⟨⟨(R (R (R Z889 u2 2) u22 22) u26 26),Z4070,(R (R (R Z889 u2 2) u22 22) u26 26),(R (R (R Z889 u2 2) u22 22) u26 26)⟩,(R u101 Z1896 101),Z2689,Z3472⟩,⟨⟨(R u7 Z1141 7),Z4150,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2138 u44 44) u58 58),Z2837,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1201,Z2200,Z2894⟩,⟨⟨(R u90 Z485 90),Z3880,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1537 90),Z2369,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z736 71),Z3988,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1750,Z2547,Z3312⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z4104,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2740 101),Z3521⟩⟩,⟨⟨⟨Z186,Z3763,Z186,Z186⟩,Z1226,Z2257,(R u57 Z2927 57)⟩,⟨⟨Z551,Z3923,Z551,Z551⟩,(R Z1574 u27 27),Z2401,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z779 u14 14),(R Z4007 u22 22),(R Z779 u14 14),(R Z779 u14 14)⟩,Z1818,(R Z2616 u52 52),Z3335⟩,⟨⟨Z1006,Z4121,Z1006,Z1006⟩,Z2035,Z2788,Z3602⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3810,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2273,(R u57 Z3013 57)⟩,⟨⟨(R Z595 u92 92),Z3950,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1608,Z2439,(R Z3236 u64 64)⟩,⟨⟨Z809,Z4057,Z809,Z809⟩,(R u37 Z1873 37),Z2677,Z3433⟩,⟨⟨Z1114,Z4138,Z1114,Z1114⟩,(R u57 Z2074 57),Z2810,Z3641⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3858,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1489,Z2335,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z699,(R Z3969 u14 14),Z699,Z699⟩,(R Z1653 u92 92),Z2484,Z3295⟩,⟨⟨(R u90 (R u66 Z904 66) 90),Z4074,(R u90 (R u66 Z904 66) 90),(R u90 (R u66 Z904 66) 90)⟩,(R u37 Z1906 37),Z2693,Z3483⟩,⟨⟨(R u7 Z1149 7),Z4154,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2143 u44 44) u58 58),Z2850,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1169 71),Z4159,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2166 u122 122),Z2862⟩,⟨⟨(R u1 Z401 1),Z3863,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1500,(R Z2351 u14 14),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z704,(R Z3974 u14 14),Z704,Z704⟩,(R Z1658 u92 92),(R u57 Z2490 57),Z3300⟩,⟨⟨(R u90 (R u66 Z910 66) 90),Z4079,(R u90 (R u66 Z910 66) 90),(R u90 (R u66 Z910 66) 90)⟩,(R u37 Z1913 37),(R u37 Z2703 37),Z3496⟩⟩,⟨⟨⟨Z160,Z3746,Z160,Z160⟩,Z1212,Z2218,Z2909⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,(R u90 Z1545 90),Z2375,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z748 71),Z3993,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u66 Z1758 66),(R (R Z2565 u52 52) u58 58),Z3317⟩,⟨⟨Z982,Z4109,Z982,Z982⟩,Z2011,Z2755,Z3550⟩⟩,⟨⟨⟨Z288,Z3776,Z288,Z288⟩,(R u57 Z1254 57),Z2262,(R u121 Z2937 121)⟩,⟨⟨Z560,Z3933,Z560,Z560⟩,(R u91 Z1586 91),Z2411,(R Z3207 u122 122)⟩,⟨⟨Z794,(R Z4012 u22 22),Z794,Z794⟩,(R (R Z1842 u44 44) u52 52),Z2627,Z3382⟩,⟨⟨(R Z1022 u92 92),Z4127,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2054,Z2794,Z3613⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3824,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1414,(R u37 Z2285 37),(R u121 Z3036 121)⟩,⟨⟨Z618,Z3955,Z618,Z618⟩,Z1617,(R (R Z2461 u44 44) u64 64),Z3257⟩,⟨⟨(R u1 Z821 1),Z4062,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 Z1883 37),Z2682,Z3441⟩,⟨⟨Z1127,Z4143,Z1127,Z1127⟩,(R u121 Z2102 121),Z2821,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3713,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u71 Z1175 71),Z4163,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2170,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z444,Z3873,Z444,Z444⟩,(R u90 Z1527 90),Z2358,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z714 7),(R Z3978 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3304⟩,⟨⟨Z924,Z4091,Z924,Z924⟩,(R u101 Z1939 101),(R u37 Z2716 37),Z3506⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3756,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1219,Z2222,(R u57 Z2920 57)⟩,⟨⟨(R u91 Z529 91),Z3899,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1555,Z2382,(R u121 Z3150 121)⟩,⟨⟨Z764,Z3997,Z764,Z764⟩,Z1787,(R Z2589 u122 122),Z3322⟩,⟨⟨(R Z994 u52 52),Z4113,(R Z994 u52 52),(R Z994 u52 52)⟩,Z2026,Z2767,Z3582⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3783,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2266,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R Z571 u44 44),Z3940,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u91 Z1591 91),Z2420,Z3225⟩,⟨⟨Z799,(R Z4016 u22 22),Z799,Z799⟩,Z1854,Z2643,Z3388⟩,⟨⟨(R (R Z1046 u5 5) u22 22),Z4131,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z2058,Z2799,Z3617⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3828,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1468,(R u101 Z2310 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3959,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1628 u64 64),Z2468,Z3261⟩,⟨⟨Z833,Z4067,Z833,Z833⟩,(R u101 Z1891 101),Z2686,Z3449⟩,⟨⟨(R u7 Z1135 7),Z4147,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2124,Z2832,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3719,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1191,Z4167,Z1191,Z1191⟩,(R Z2194 u44 44),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u66 Z481 66),Z3877,(R u66 Z481 66),(R u66 Z481 66)⟩,Z1534,Z2366,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z723 7),Z3984,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1726,(R u121 Z2525 121),Z3308⟩,⟨⟨(R u91 Z948 91),Z4099,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2732 101),Z3512⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3760,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1223,Z2254,(R u57 Z2924 57)⟩,⟨⟨Z547,Z3911,Z547,Z547⟩,Z1563,Z2389,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z776,(R Z4003 u22 22),Z776,Z776⟩,(R (R Z1813 u67 67) u97 97),Z2594,Z3328⟩,⟨⟨Z999,Z4118,Z999,Z999⟩,Z2031,Z2781,Z3598⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3789,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2270,(R u57 Z3002 57)⟩,⟨⟨Z581,Z3946,Z581,Z581⟩,Z1603,Z2434,(R Z3233 u64 64)⟩,⟨⟨Z805,Z4054,Z805,Z805⟩,Z1868,Z2674,Z3424⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z4135,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2064,Z2806,Z3632⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3833,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1472,Z2329,(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨Z689,(R Z3965 u14 14),Z689,Z689⟩,(R Z1632 u64 64),Z2481,Z3292⟩,⟨⟨(R u90 Z901 90),Z4071,(R u90 Z901 90),(R u90 Z901 90)⟩,(R u101 Z1901 101),Z2690,Z3475⟩,⟨⟨(R u7 Z1145 7),Z4151,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2140 u44 44) u58 58),Z2839,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,Z2201,Z2900⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z3881,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R u90 Z1538 90),Z2370,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z739 71),Z3989,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u66 Z1751 66),Z2551,Z3313⟩,⟨⟨Z970,Z4105,Z970,Z970⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2742 101),Z3524⟩⟩,⟨⟨⟨Z187,Z3764,Z187,Z187⟩,Z1227,Z2258,(R u57 Z2928 57)⟩,⟨⟨Z552,Z3925,Z552,Z552⟩,(R Z1578 u27 27),Z2404,Z3187⟩,⟨⟨(R Z780 u14 14),(R Z4008 u22 22),(R Z780 u14 14),(R Z780 u14 14)⟩,Z1819,(R Z2618 u52 52),Z3337⟩,⟨⟨(R Z1017 u92 92),Z4122,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2049,Z2790,Z3603⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3811,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 (R Z1393 u89 89) 91),Z2274,(R u121 Z3026 121)⟩,⟨⟨(R Z596 u92 92),Z3951,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1609,Z2450,Z3239⟩,⟨⟨Z810,Z4058,Z810,Z810⟩,(R u37 Z1875 37),Z2678,Z3434⟩,⟨⟨Z1121,Z4139,Z1121,Z1121⟩,(R u57 Z2076 57),Z2811,Z3644⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3859,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1495 u89 89),Z2340,Z3084⟩,⟨⟨Z700,(R Z3970 u14 14),Z700,Z700⟩,(R Z1654 u92 92),Z2485,Z3296⟩,⟨⟨(R u90 Z905 90),Z4075,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u37 Z1907 37),Z2695,Z3486⟩,⟨⟨(R u71 Z1161 71),Z4155,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2144,Z2855,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3708,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u71 Z1171 71),Z4160,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2167 u122 122),Z2863⟩,⟨⟨(R u1 Z405 1),Z3864,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1504,(R Z2353 u14 14),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u7 Z707 7),(R Z3975 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3301⟩,⟨⟨Z917,Z4085,Z917,Z917⟩,(R u101 Z1934 101),(R u37 Z2706 37),Z3500⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,Z1213,Z2219,Z2910⟩,⟨⟨(R Z514 u27 27),Z3886,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1546,Z2377,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z749 71),Z3994,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1759 u97 97),(R Z2566 u58 58),Z3318⟩,⟨⟨Z991,Z4110,Z991,Z991⟩,Z2022,Z2758,Z3551⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3778,(R u66 Z290 66),(R u66 Z290 66)⟩,(R (R Z1256 u26 26) u27 27),Z2263,(R u121 Z2939 121)⟩,⟨⟨(R Z568 u44 44),Z3935,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1588,Z2414,(R Z3209 u122 122)⟩,⟨⟨Z795,(R Z4013 u22 22),Z795,Z795⟩,(R (R Z1843 u44 44) u52 52),Z2632,Z3384⟩,⟨⟨Z1034,Z4128,Z1034,Z1034⟩,Z2055,Z2795,Z3614⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3825,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1418 u26 26) u27 27),(R u37 Z2291 37),(R u121 Z3037 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z3956,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1618,Z2462,Z3258⟩,⟨⟨(R u1 Z823 1),Z4063,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1885 37),Z2683,Z3443⟩,⟨⟨Z1128,Z4144,Z1128,Z1128⟩,(R (R Z2112 u73 73) u97 97),Z2824,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3715,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1182,Z4164,Z1182,Z1182⟩,Z2188,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u90 Z478 90),Z3874,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1531 90),Z2359,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z716 7),(R Z3979 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1712,Z2511,Z3305⟩,⟨⟨(R Z938 u27 27),Z4093,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u101 Z1941 101),(R u37 Z2719 37),Z3508⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3757,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1220,Z2250,(R u57 Z2921 57)⟩,⟨⟨(R u91 Z538 91),(R Z3901 u22 22),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1556,Z2383,Z3158⟩,⟨⟨Z765,Z3998,Z765,Z765⟩,Z1788,(R Z2591 u122 122),Z3324⟩,⟨⟨(R Z995 u52 52),Z4114,(R Z995 u52 52),(R Z995 u52 52)⟩,Z2028,Z2770,Z3583⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2267,Z2999⟩,⟨⟨(R Z572 u44 44),(R Z3941 u22 22),(R Z572 u44 44),(R Z572 u44 44)⟩,(R u91 Z1592 91),Z2427,Z3230⟩,⟨⟨Z802,Z4050,Z802,Z802⟩,Z1865,Z2644,Z3390⟩,⟨⟨(R (R Z1047 u5 5) u22 22),Z4132,(R (R Z1047 u5 5) u22 22),(R (R Z1047 u5 5) u22 22)⟩,Z2059,Z2801,Z3618⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3829,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1469,(R u101 Z2311 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z3960 u14 14),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R Z1629 u64 64),Z2469,Z3262⟩,⟨⟨Z864,Z4068,Z864,Z864⟩,(R u101 Z1892 101),Z2687,Z3469⟩,⟨⟨(R u7 Z1137 7),Z4148,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2126,Z2833,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3721,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1199,(R Z2195 u44 44),Z2886⟩,⟨⟨(R u90 Z482 90),Z3878,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1535,Z2367,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z725 7),Z3985,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1729,(R (R Z2537 u81 81) u97 97),Z3309⟩,⟨⟨(R u91 Z952 91),Z4101,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2736 101),Z3515⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,Z1224,Z2255,(R u57 Z2925 57)⟩,⟨⟨Z548,Z3915,Z548,Z548⟩,Z1568,Z2392,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z777,(R Z4005 u22 22),Z777,Z777⟩,(R (R Z1814 u67 67) u97 97),Z2606,Z3331⟩,⟨⟨Z1000,Z4119,Z1000,Z1000⟩,Z2033,Z2783,Z3599⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3791,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2271,(R u57 Z3010 57)⟩,⟨⟨(R Z593 u92 92),Z3948,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1606,Z2435,(R Z3234 u64 64)⟩,⟨⟨Z807,Z4055,Z807,Z807⟩,Z1869,Z2675,Z3425⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4136,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u57 Z2067 57),Z2807,Z3633⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3835,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1473,Z2330,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z692,(R Z3966 u14 14),Z692,Z692⟩,Z1634,Z2482,Z3293⟩,⟨⟨(R u66 Z902 66),Z4072,(R u66 Z902 66),(R u66 Z902 66)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2691,Z3477⟩,⟨⟨(R u7 Z1146 7),Z4152,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2141 u44 44) u58 58),Z2841,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1205 u22 22),Z2203,Z2906⟩,⟨⟨Z493,Z3882,Z493,Z493⟩,(R u90 Z1539 90),Z2371,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z740 71),Z3990,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1752,Z2560,Z3314⟩,⟨⟨Z971,Z4106,Z971,Z971⟩,(R u101 (R u71 Z1997 71) 101),Z2748,Z3525⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3767,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1228,Z2259,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z554,Z3927,Z554,Z554⟩,(R Z1579 u27 27),Z2406,Z3200⟩,⟨⟨(R Z782 u14 14),(R Z4009 u22 22),(R Z782 u14 14),(R Z782 u14 14)⟩,Z1825,(R Z2619 u52 52),Z3339⟩,⟨⟨(R Z1018 u92 92),Z4124,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2050,Z2791,Z3604⟩⟩,⟨⟨⟨Z334,Z3816,Z334,Z334⟩,Z1411,Z2276,(R u121 Z3027 121)⟩,⟨⟨(R Z597 u92 92),Z3952,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1611,(R (R Z2456 u44 44) u64 64),Z3246⟩,⟨⟨(R u1 Z814 1),Z4059,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 Z1876 37),Z2679,Z3436⟩,⟨⟨Z1124,Z4140,Z1124,Z1124⟩,(R u57 Z2080 57),Z2813,Z3645⟩⟩,⟨⟨⟨Z386,Z3860,Z386,Z386⟩,(R Z1496 u89 89),Z2341,(R Z3099 u122 122)⟩,⟨⟨Z701,(R Z3971 u14 14),Z701,Z701⟩,(R Z1655 u92 92),Z2486,Z3297⟩,⟨⟨(R u66 Z906 66),Z4076,(R u66 Z906 66),(R u66 Z906 66)⟩,(R u37 Z1908 37),Z2696,Z3488⟩,⟨⟨(R u71 Z1163 71),Z4156,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2145,Z2856,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1686676 ok1686676)
