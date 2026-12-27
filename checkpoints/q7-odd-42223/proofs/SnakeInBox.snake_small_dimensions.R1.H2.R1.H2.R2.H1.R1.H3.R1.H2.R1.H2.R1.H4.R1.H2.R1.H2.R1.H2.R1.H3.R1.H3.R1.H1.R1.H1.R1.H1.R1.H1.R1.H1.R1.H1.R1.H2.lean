import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2467905 : Store4 := (node (node (node (node (node (lf 155653) (lf 58827831877675) (lf 68725987057693) (lf 3244363)) (node (lf 9731940489) (lf 864788446912512144) (lf 57731139051561) (lf 1277980)) (node (lf 10478164982626875817996) (lf 139100905971869) (lf 17181909224) (lf 139653278580836)) (node (lf 55528894275619) (lf 1026932878649892996) (lf 3326221) (lf 55528894275619))) (node (node (lf 13221568645) (lf 130304007577771) (lf 17047478430) (lf 3539303)) (node (lf 10182728842672787832836) (lf 103366241058964) (lf 7449976939) (lf 109962706092076)) (node (lf 6375596055) (lf 69823216705591) (lf 208915598884956) (lf 6375596055)) (node (lf 95119098552453) (lf 876635) (lf 3440925) (lf 95119098552453))) (node (node (lf 92919001325701) (lf 4228243499) (lf 59930430971941) (lf 3449251)) (node (lf 10256632915856673923090) (lf 12282282134) (lf 13429788191944845590604) (lf 102266795671606)) (node (lf 53330676293657) (lf 140200551833775) (lf 1153061708313116862) (lf 53330676293657)) (node (lf 10847144907794660253730) (lf 1513262256791060552) (lf 3309867) (lf 10847144907794660253730))) (node (node (lf 95118293049477) (lf 35737416622121) (lf 13208364209916567371814) (lf 85772107743256)) (node (lf 87971199090824) (lf 106115557187741) (lf 69826438291503) (lf 125357211287616)) (node (lf 123708011454617) (lf 1153027620231151792) (lf 3195139) (lf 123708011454617)) (node (lf 57727649128487) (lf 794649) (lf 3424567) (lf 57727649128487)))) (node (node (node (lf 1327236) (lf 102816082665643) (lf 15101305037) (lf 3211601)) (node (lf 14027202705) (lf 3557187603) (lf 128108608659625) (lf 100066832859176)) (node (lf 121506572230805) (lf 9298023808193998979228) (lf 17181909224) (lf 139653412798566)) (node (lf 55528894308389) (lf 1884359) (lf 3293455) (lf 55528894308389))) (node (node (lf 13221798021) (lf 130304007577765) (lf 141302345474257) (lf 3285391)) (node (lf 99516071190661) (lf 103366241058964) (lf 7449960491) (lf 136350985551916)) (node (lf 10671579287) (lf 106115691405471) (lf 140754468831452) (lf 10671579287)) (node (lf 125905424130181) (lf 6241755205) (lf 3178789) (lf 125905424130181))) (node (node (lf 110511187435657) (lf 11879702695) (lf 13134568224772871192612) (lf 3219847)) (node (lf 1253401) (lf 11585104751532957909034) (lf 139104127639725) (lf 125356540198966)) (node (lf 123705863954589) (lf 1441187619047604256) (lf 141304359002305) (lf 123705863954589)) (node (lf 100617059377319) (lf 123159329734856) (lf 3457325) (lf 100617059377319))) (node (node (lf 385041) (lf 35737416572945) (lf 130857454854342) (lf 105563317338136)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 140203773452463) (lf 138551351017536)) (node (lf 2617548835) (lf 1153027620096835744) (lf 3285391) (lf 2617548835)) (node (lf 10920940892388331913224) (lf 8120967241) (lf 3522875) (lf 10920940892388331913224)))) (node (node (node (lf 2483101701) (lf 129204361715875) (lf 16980353229) (lf 3490145)) (node (lf 1812127763) (lf 1482805) (lf 136904835899593) (lf 1376296)) (node (lf 2214846491) (lf 35738356244511) (lf 8389615675) (lf 138555109113976)) (node (lf 88255274378863047984037892) (lf 114912455598217) (lf 3211543) (lf 88255274378863047984037892))) (node (node (lf 22541129293829) (lf 8707709976289488486564) (lf 1153045214564843680) (lf 3359091)) (node (lf 10537312389) (lf 1396149973036711974) (lf 130857723322538) (lf 109963242962996)) (node (lf 1318945) (lf 140200686117047) (lf 139104060407996) (lf 1318945)) (node (lf 125906229436549) (lf 14832771277) (lf 3309863) (lf 125906229436549))) (node (node (lf 900812294115631236) (lf 12819226795) (lf 129757943210148) (lf 3441021)) (node (lf 2214797321) (lf 105015911211163) (lf 139104127393965) (lf 138550679928886)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 141304224751841) (lf 88521223381137)) (node (lf 127005875298467) (lf 1810581) (lf 3375413) (lf 127005875298467))) (node (node (lf 1433759) (lf 106114751783085) (lf 1908841) (lf 136349643374616)) (node (lf 12483543195) (lf 106115557138605) (lf 139654017630382) (lf 136352864600136)) (node (lf 11476967587) (lf 55530505150469) (lf 3350935) (lf 11476967587)) (node (lf 1044931881915957412) (lf 6376104027) (lf 3440961) (lf 1044931881915957412)))) (node (node (node (lf 4630683653) (lf 11068532859376786292772) (lf 8523604059) (lf 3424613)) (node (lf 15944596496389) (lf 1387137825643986964) (lf 1117020816129425608) (lf 98967589650476)) (node (lf 2080595991) (lf 69823350956087) (lf 8255135803) (lf 2080595991)) (node (lf 99517413499043) (lf 936859236700815496) (lf 3244315) (lf 99517413499043))) (node (node (lf 40134926082057) (lf 3288719399) (lf 7181492323) (lf 3252619)) (node (lf 1237015) (lf 105015642742935) (lf 68726792478765) (lf 1474612)) (node (lf 35736342732825) (lf 105015911309471) (lf 1720444884026638398) (lf 35736342732825)) (node (lf 30239321546787) (lf 13758931085) (lf 3424553) (lf 30239321546787))) (node (node (lf 9887797121270329483268) (lf 16040583343) (lf 1892455) (lf 3383707)) (node (lf 720660063086346376) (lf 103366643761306) (lf 1135037413930401964) (lf 1523770)) (node (lf 123705863938193) (lf 141300197744817) (lf 1157564759124213952) (lf 123705863938193)) (node (lf 1035927981531652258) (lf 778263) (lf 3506485) (lf 1035927981531652258))) (node (node (lf 2214731785) (lf 106114751766673) (lf 66527500755017) (lf 98966515908636)) (node (lf 51129237069837) (lf 139101174472877) (lf 203417839222834) (lf 126459138850916)) (node (lf 24741763391523) (lf 13490495621) (lf 3514795) (lf 24741763391523)) (node (lf 1044931881915941000) (lf 68725987057755) (lf 3178821) (lf 1044931881915941000))))) (node (node (node (node (lf 286725) (lf 10994736874783114616866) (lf 68725718491165) (lf 3260747)) (node (lf 11879456905) (lf 3691421747) (lf 66527500509225) (lf 136349911810076)) (node (lf 10478164982626875768844) (lf 139100905906333) (lf 2097401) (lf 1884262)) (node (lf 29140078370853) (lf 6912811079) (lf 3162383) (lf 29140078370853))) (node (node (lf 11074117765) (lf 103915460059301) (lf 1843297) (lf 3178861)) (node (lf 86321931657349) (lf 12617949348) (lf 7315742763) (lf 125355869110316)) (node (lf 10805829787) (lf 69823216705583) (lf 1711436586065690716) (lf 10805829787)) (node (lf 125905692598437) (lf 181426532859980) (lf 3473693) (lf 125905692598437))) (node (node (lf 110511187370117) (lf 7449468971) (lf 13134568226422340206660) (lf 3473785)) (node (lf 100615985504407) (lf 104465886920854) (lf 13429720636300764741676) (lf 105565330604086)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 140203706269886) (lf 53330676293649)) (node (lf 96218610196643) (lf 123709085556937) (lf 3326251) (lf 96218610196643))) (node (node (lf 112711552966797) (lf 35737416605737) (lf 13208337187768711561254) (lf 92369177608216)) (node (lf 32437673631771) (lf 139101174472891) (lf 1648378493627318318) (lf 126456722931776)) (node (lf 123708011454609) (lf 1153027620231151776) (lf 3219847) (lf 123708011454609)) (node (lf 10920940892388331929636) (lf 991305) (lf 3522871) (lf 10920940892388331929636)))) (node (node (node (lf 1089541) (lf 102815948431523) (lf 16980386013) (lf 3178845)) (node (lf 7674638256168252833928) (lf 3959873587) (lf 136904835915977) (lf 105564391079976)) (node (lf 8117288054694580748428) (lf 1564735) (lf 8523849851) (lf 2031736)) (node (lf 29140078338053) (lf 1646665) (lf 3326223) (lf 29140078338053))) (node (node (lf 7231862348606289805445) (lf 130304812916909) (lf 123709890896033) (lf 3309935)) (node (lf 10268876933) (lf 1499191) (lf 16040960235) (lf 100067638165556)) (node (lf 12819095707) (lf 140200686117051) (lf 140754468831420) (lf 12819095707)) (node (lf 99517413499013) (lf 7315497029) (lf 3211559) (lf 99517413499013))) (node (node (lf 110512261243017) (lf 12819243183) (lf 13134568226422339960868) (lf 3375485)) (node (lf 1677910037) (lf 11585104751532957909018) (lf 139104127590605) (lf 126456051843126)) (node (lf 106113677910169) (lf 175926223028272) (lf 141304358969569) (lf 106113677910169)) (node (lf 127005338443943) (lf 114912656949392) (lf 3522861) (lf 127005338443943))) (node (node (lf 148437157003280) (lf 11215841098488869093392) (lf 130857454854310) (lf 109961363914776)) (node (lf 10404369013426501148690) (lf 103916399599773) (lf 139654017663206) (lf 125357748158536)) (node (lf 2885984291) (lf 1613893) (lf 3293443) (lf 2885984291)) (node (lf 92919941079177) (lf 6510157849) (lf 3350935) (lf 92919941079177)))) (node (node (node (lf 4630585349) (lf 1053937981860438178) (lf 14832738461) (lf 3514795)) (node (lf 1220629) (lf 1387137825643986964) (lf 136904835899561) (lf 136350717116456)) (node (lf 2214846487) (lf 69823350956091) (lf 8523833451) (lf 2214846487)) (node (lf 95119098552483) (lf 128106595131529) (lf 3277079) (lf 95119098552483))) (node (node (lf 40133315338245) (lf 8707709976289488486540) (lf 1153045214430625952) (lf 3391859)) (node (lf 12147990677) (lf 1396149973036711958) (lf 1941613) (lf 123157382692916)) (node (lf 35736342749213) (lf 140200686117039) (lf 2089087) (lf 35736342749213)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 3326247) (lf 8412490009117514285188))) (node (node (lf 900812294652502148) (lf 16040452267) (lf 127558718357668) (lf 3473789)) (node (lf 10330320810210796666888) (lf 104466222637226) (lf 1135037413930598604) (lf 139650191573046)) (node (lf 106113677893785) (lf 175926222913568) (lf 141304224751809) (lf 106113677893785)) (node (lf 127005875364007) (lf 1613973) (lf 3391797) (lf 127005875364007))) (node (node (lf 11678236816) (lf 106114751783081) (lf 66527500755045) (lf 139648178307096)) (node (lf 1286173) (lf 106115557138589) (lf 1007715) (lf 139651399532616)) (node (lf 11476983971) (lf 1459208065542299652) (lf 3416479) (lf 11476983971)) (node (lf 8560081976655523119240) (lf 6241869851) (lf 3506497) (lf 8560081976655523119240)))) (node (node (node (lf 4630814725) (lf 11068532857727317475340) (lf 8523603999) (lf 3457381)) (node (lf 29139004497941) (lf 1387137825643986964) (lf 1049465172316979368) (lf 100067101294636)) (node (lf 4228112411) (lf 69823350956079) (lf 2072701) (lf 4228112411)) (node (lf 125905692565667) (lf 1044945627757707400) (lf 3277083) (lf 125905692565667))) (node (node (lf 9740205143287027277828) (lf 4228259887) (lf 6913024035) (lf 3375481)) (node (lf 3691192343) (lf 104465886920854) (lf 68726792429645) (lf 136351522422836)) (node (lf 35736342732817) (lf 140200551866551) (lf 141304358887615) (lf 35736342732817)) (node (lf 30239724216359) (lf 15906611405) (lf 3457321) (lf 30239724216359))) (node (node (lf 86321394720901) (lf 8781505959783715651750) (lf 61029942616103) (lf 3408255)) (node (lf 87971199107220) (lf 104466155389082) (lf 1135037413527748780) (lf 136351925076026)) (node (lf 123708011454621) (lf 141300197744801) (lf 1157564758855778496) (lf 123708011454621)) (node (lf 1384489) (lf 581655) (lf 3522869) (lf 1384489))) (node (node (lf 3288473609) (lf 106114751733905) (lf 66527500754985) (lf 100066027552796)) (node (lf 18143888187405) (lf 139101174472861) (lf 2039929) (lf 1867876)) (node (lf 29139809902627) (lf 15369609413) (lf 3547567) (lf 29139809902627)) (node (lf 1400875) (lf 68725718605853) (lf 3227973) (lf 1400875))))) (node (node (node (node (lf 141839281831940) (lf 10994736881380318601250) (lf 12839492374438441861196) (lf 3293515)) (node (lf 14026940553) (lf 3959857203) (lf 136904835916005) (lf 94569274638376)) (node (lf 88521223397525) (lf 9298023808194401632412) (lf 2040040) (lf 136354877866086)) (node (lf 55528357437477) (lf 1638599) (lf 3211535) (lf 55528357437477))) (node (node (lf 13221601413) (lf 130303739125925) (lf 6510321697) (lf 3309933)) (node (lf 99516339658901) (lf 12617949332) (lf 7449960547) (lf 126455380754476)) (node (lf 10805829783) (lf 106115691405495) (lf 208915598770268) (lf 10805829783)) (node (lf 99517145063557) (lf 1925325) (lf 3490077) (lf 99517145063557))) (node (node (lf 110512261111941) (lf 4228243495) (lf 13134568226422340206628) (lf 3539321)) (node (lf 10604445847) (lf 34638576050203) (lf 139104127639781) (lf 109963377180726)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 141304359002361) (lf 87046200935750735069642768)) (node (lf 100616656707747) (lf 123709085556881) (lf 3391789) (lf 100616656707747))) (node (node (lf 774704907479523460) (lf 26941055115281) (lf 13208364209916567142438) (lf 94568200896536)) (node (lf 32437539397651) (lf 103916399665325) (lf 1648386740300103726) (lf 1572928)) (node (lf 8265006124671624773776) (lf 9445602264933595480224) (lf 3227907) (lf 8265006124671624773776)) (node (lf 10920940888539839889416) (lf 598041) (lf 3359035) (lf 10920940888539839889416)))) (node (node (node (lf 872488965) (lf 129204227498147) (lf 15101304989) (lf 3277149)) (node (lf 1543675923) (lf 3959840803) (lf 136904835915945) (lf 123156577386536)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 8389615723) (lf 2064508)) (node (lf 55528894341157) (lf 128107132035271) (lf 3490065) (lf 55528894341157))) (node (node (lf 1122313) (lf 130303739076749) (lf 1013431976714698912) (lf 3342703)) (node (lf 12147957909) (lf 30239992635415) (lf 15906726059) (lf 102266661453876)) (node (lf 14966579355) (lf 106115691372719) (lf 140754468700348) (lf 14966579355)) (node (lf 125906229502117) (lf 7315628109) (lf 3227943) (lf 125906229502117))) (node (node (lf 756688309946753156) (lf 16040468655) (lf 130307766132901) (lf 3391869)) (node (lf 2214797335) (lf 11585104749883086422042) (lf 139104127590573) (lf 1490998)) (node (lf 123705863954585) (lf 175926223028256) (lf 141304358969537) (lf 123705863954585)) (node (lf 127005875314855) (lf 123159329734800) (lf 3178801) (lf 127005875314855))) (node (node (lf 1302673) (lf 11215908654132681342992) (lf 127558852591782) (lf 125354526933016)) (node (lf 102815008792731) (lf 139100906021037) (lf 131407344877742) (lf 126457259802696)) (node (lf 2886000675) (lf 55530505183301) (lf 3318163) (lf 2886000675)) (node (lf 128104447402149) (lf 8120967193) (lf 3375425) (lf 128104447402149)))) (node (node (node (lf 4630618117) (lf 1417261) (lf 16980353181) (lf 3375461)) (node (lf 29138736029715) (lf 169328347856932) (lf 128108474212521) (lf 138549740404776)) (node (lf 4228128799) (lf 35738356211759) (lf 8523833435) (lf 4228128799)) (node (lf 99517145063587) (lf 128107132035209) (lf 3424537) (lf 99517145063587))) (node (node (lf 22541666164741) (lf 8707709974640019669132) (lf 6913040483) (lf 3424627)) (node (lf 12147925125) (lf 1396146124410372118) (lf 68726792478821) (lf 125356405981236)) (node (lf 35736342749209) (lf 140200686117023) (lf 1720444884832075838) (lf 35736342749209)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 3375401) (lf 8412526037914533249156))) (node (node (lf 24740957921293) (lf 12819226791) (lf 129757741613220) (lf 3539325)) (node (lf 88520954929289) (lf 104466222637210) (lf 1135037413930598572) (lf 105565599039546)) (node (lf 123705863938201) (lf 106115691421873) (lf 141304224555201) (lf 123705863938201)) (node (lf 819750800968704162) (lf 14832672917) (lf 3424565) (lf 819750800968704162))) (node (node (lf 1187857) (lf 106114751766697) (lf 57731273498697) (lf 92369446043676)) (node (lf 51129505521691) (lf 139101174472885) (lf 1007667) (lf 125359358771296)) (node (lf 93469629776035) (lf 13758963909) (lf 3449251) (lf 93469629776035)) (node (lf 1044928033423917192) (lf 6376087579) (lf 3522881) (lf 1044928033423917192)))) (node (node (node (lf 10000343173) (lf 11068532859376786243596) (lf 140202833862815) (lf 3539301)) (node (lf 29138736029701) (lf 169328347742228) (lf 1117020816129196200) (lf 102266124582956)) (node (lf 6375596059) (lf 69823350956063) (lf 1711436586065690716) (lf 6375596059)) (node (lf 125906229436579) (lf 1044949476249747592) (lf 3326235) (lf 125906229436579))) (node (node (lf 84122371432581) (lf 7449485359) (lf 1876069) (lf 3408249)) (node (lf 3691175955) (lf 12752183462) (lf 68726792429613) (lf 138550545711156)) (node (lf 53330676293661) (lf 140200551866543) (lf 140754603065534) (lf 53330676293661)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 3522857) (lf 56628540153895))) (node (node (lf 95117487743109) (lf 1450033) (lf 61029808365607) (lf 3441023)) (node (lf 84122707067016) (lf 106115557187765) (lf 1957999) (lf 109964048269376)) (node (lf 106113677861009) (lf 141300197728417) (lf 3162371) (lf 106113677861009)) (node (lf 26940786663461) (lf 794697) (lf 3359031) (lf 26940786663461))) (node (node (lf 3288604689) (lf 797232803100295312) (lf 66527500738633) (lf 105563585773596)) (node (lf 51129505521685) (lf 103915996946589) (lf 25233924200) (lf 136354743648356)) (node (lf 55528088969251) (lf 13758931077) (lf 3383707) (lf 55528088969251)) (node (lf 32438747504683) (lf 68725987057741) (lf 3162443) (lf 32438747504683))))) (node (node (node (node (lf 1335429) (lf 96218878664867) (lf 12839366271999406604316) (lf 3342667)) (node (lf 11879587985) (lf 3557187619) (lf 128108608659657) (lf 98967321215016)) (node (lf 121506840682651) (lf 9298010295745849426076) (lf 17181909224) (lf 138553901154406)) (node (lf 29139809902597) (lf 15436677319) (lf 3244303) (lf 29139809902597))) (node (node (lf 11074183301) (lf 130303739125901) (lf 12986944728738600452128) (lf 3211631)) (node (lf 10537345173) (lf 12148048020) (lf 8255299691) (lf 1409068)) (node (lf 12819112095) (lf 106115691405487) (lf 141304224522429) (lf 12819112095)) (node (lf 125906229469349) (lf 1917132) (lf 3178785) (lf 125906229469349))) (node (node (lf 92919001391241) (lf 7449468967) (lf 13134550210374361710628) (lf 3187075)) (node (lf 12215107735) (lf 67623924883483) (lf 130307900350637) (lf 123157516910646)) (node (lf 88521357631641) (lf 1581121) (lf 141304359002337) (lf 88521357631641)) (node (lf 127004935774371) (lf 123709085524113) (lf 3440941) (lf 127004935774371))) (node (node (lf 253969) (lf 35737416605713) (lf 128108608413863) (lf 98966247473176)) (node (lf 50031738724379) (lf 103916399665309) (lf 140203773485287) (lf 136352327729216)) (node (lf 1335331) (lf 1153027620231053472) (lf 3252619) (lf 1335331)) (node (lf 10920940892388331929608) (lf 991257) (lf 3391803) (lf 10920940892388331929608)))) (node (node (node (lf 1409359877) (lf 129205167038635) (lf 139103322218653) (lf 3318163)) (node (lf 1812111379) (lf 3959840787) (lf 128108608430249) (lf 125355600674856)) (node (lf 8117414157133615890572) (lf 35738356244527) (lf 8389615707) (lf 2080894)) (node (lf 55528894275589) (lf 128107132035269) (lf 3178773) (lf 55528894275589))) (node (node (lf 13745036271621) (lf 6936768500368374268044) (lf 1153045214564941984) (lf 3482023)) (node (lf 99516339626117) (lf 34638307581975) (lf 16040943787) (lf 105565196386356)) (node (lf 12819095703) (lf 106115691372703) (lf 1153060608667254972) (lf 12819095703)) (node (lf 125905692565637) (lf 14027432133) (lf 3260711) (lf 125905692565637))) (node (node (lf 900803498022609028) (lf 11745452199) (lf 129757943210180) (lf 3416479)) (node (lf 2214797333) (lf 105016045559979) (lf 130307497500845) (lf 136351656640566)) (node (lf 123708011454623) (lf 1441187619047604256) (lf 141304358772929) (lf 123708011454623)) (node (lf 100617059360931) (lf 1810629) (lf 3309873) (lf 100617059360931))) (node (node (lf 1433745) (lf 97318524526761) (lf 130857387475110) (lf 1245208)) (node (lf 10604478619) (lf 139100906021021) (lf 139654017663150) (lf 1638472)) (node (lf 11208532131) (lf 55530236715013) (lf 3326211) (lf 11208532131)) (node (lf 792726454291169416) (lf 8120770585) (lf 3408193) (lf 792726454291169416)))) (node (node (node (lf 2483200005) (lf 11068262641749675245580) (lf 8523620447) (lf 3391845)) (node (lf 29139004465171) (lf 169328347856916) (lf 136904835670185) (lf 139649252048936)) (node (lf 6375612447) (lf 35738356211743) (lf 8523833403) (lf 6375612447)) (node (lf 125905424130211) (lf 1044949476249747652) (lf 3195163) (lf 125905424130211))) (node (node (lf 40134926016521) (lf 8707709976289488437388) (lf 7181475939) (lf 3539315)) (node (lf 810733705035423876) (lf 1396149973036613654) (lf 59930565189677) (lf 126455917625396)) (node (lf 53330676293663) (lf 105015911309487) (lf 1720444884831944766) (lf 53330676293663)) (node (lf 1368103) (lf 15906480325) (lf 3408169) (lf 1368103))) (node (node (lf 42334217805837) (lf 16040452263) (lf 1062977070777794724) (lf 3359103)) (node (lf 720660063086346376) (lf 855787295844155546) (lf 1067481769849749676) (lf 109963645616186)) (node (lf 106113677893777) (lf 106115691421857) (lf 141303956119745) (lf 106113677893777)) (node (lf 1035923583082487970) (lf 14765555860) (lf 3473717) (lf 1035923583082487970))) (node (node (lf 2214731789) (lf 97318390276241) (lf 57731273498665) (lf 94568469331996)) (node (lf 51129237069845) (lf 106115557073053) (lf 811059) (lf 1835104)) (node (lf 1351717) (lf 15369576645) (lf 3482023) (lf 1351717)) (node (lf 1044931881915957384) (lf 1810525) (lf 3547567) (lf 1044931881915957384)))) (node (node (node (lf 11074084997) (lf 103915728511147) (lf 15034212510) (lf 3359079)) (node (lf 29139004465157) (lf 103915996881045) (lf 1925227) (lf 105564659515436)) (node (lf 4228112407) (lf 34638576148527) (lf 208915598884972) (lf 4228112407)) (node (lf 99517413531813) (lf 1044949476249731208) (lf 3391773) (lf 99517413531813))) (node (node (lf 92918464454789) (lf 3154468903) (lf 59930162520101) (lf 3424633)) (node (lf 3691241495) (lf 12752183446) (lf 68726792233005) (lf 139650057355316)) (node (lf 35736342700049) (lf 140200551866527) (lf 140754602934462) (lf 35736342700049)) (node (lf 10846928735012546469922) (lf 53331750395921) (lf 3195179) (lf 10846928735012546469922))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 13208364209916567371846) (lf 3539327)) (node (lf 87971199107208) (lf 106115557187757) (lf 69826438324327) (lf 123158187999296)) (node (lf 123705863905425) (lf 869299194305052832) (lf 3187075) (lf 123705863905425)) (node (lf 57727112241189) (lf 991329) (lf 3408183) (lf 57727112241189))) (node (node (lf 82209907429036952849055752) (lf 864788446912544912) (lf 66527500738601) (lf 109961632350236)) (node (lf 10477894764999764770828) (lf 139100905971885) (lf 17181909224) (lf 138553766936676)) (node (lf 29140078338083) (lf 15369543813) (lf 3227913) (lf 29140078338083)) (node (lf 32438613270563) (lf 53332555702301) (lf 3195211) (lf 32438613270563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4e37d84730e05 0x2238ac3df0d8d 0x5c40044717834a 0x1c5e0ca87168e33) (w 0x5260ac814900e5 0x56617582d10465 0x9ac2c186470b99 0x193c2e9426b80d6)) (q (w 0x18f22e6c63d05a3 0x1c76326871b8c9e 0x1c8628f871f89fa 0x15be00285710add) (w 0x1752391c5110a3d 0x102c29447258aea 0x159431c86008e4f 0xe9a394c0050746))) (q (q (w 0x15ec2fa472b8822 0x1cbe14182968e5b 0x186a398c2850529 0x1cd62eb87338c5e) (w 0x142b2c5670ac9 0x158432485848acf 0x17c239bc00500d6 0x1cee31f87398c82)) (q (w 0x19642ee473d869a 0x187a3a0c5ed0e7f 0x1cfc31d461f8cb2 0x1d160cc80088e87) (w 0x193c32647478356 0x14843a4c5ef0c9b 0x1d3632785ee8e97 0xa5a3a7c7490699)))) (q (q (q (w 0x1c943284751850a 0x1d560c482948ea7 0x18ce2b9863309f1 0x13f23abc57b0c89) (w 0x63414a47598c76 0x1d760c182948eb7 0x15cc3afc63d09f9 0x15c42c547618ba6)) (q (w 0xfdc292457180d6 0x1d8e0ba80088b17 0x1d9623084f70569 0x11423b3c0b30551) (w 0x18c427c476982ee 0x57c039476b8afa 0x1dbe05682a68edb 0x65c0044771834e))) (q (q (w 0x1dd632c864a8ee7 0x222edc57b0bb5 0x17b20d8c19d0362 0x132c1d347778cb2) (w 0x178632085e08ef3 0x1de23bdc4150a61 0x190431f4779898a 0x1dfe38b82a28efb)) (q (w 0xa9a3c0c6590cad 0x15ec2f147838362 0x2b417a82a48af7 0x1dde3bb86568bc7) (w 0x17bc1a947858a6a 0x184630986108f0f 0x14b23c4c74906a5 0x17b41a5478b882a))))) (q (q (q (q (w 0x3123c6c5dd0afa 0x1e3e15e82c1025e 0xe8c2c286490bfd 0xc8429b479180d6) (w 0x1e5609680ee8f27 0xd3a3cbc1b10551 0x1e141a547998eee 0x164c31485ae8f0b)) (q (w 0xc00080c1037e 0xfcc25183a28b27 0x171c081821d075a 0xa4c2ea85750b42) (w 0x3ac10083a28b5f 0x17fc2cb80670002 0xe8407382048b2f 0x117622e85348743))) (q (q (w 0x18a624a81a703e9 0x19bc3cdc0ad01b9 0x2b41eb479d8d72 0x40c1d6821c8f3f) (w 0x17542ba85a10b8e 0x34016879d0526 0x1e40178011001e 0x58437a47a180f6)) (q (w 0xbd43bf47a38dc2 0x1e8e3d180de8f4b 0x1ae23d3c6410c31 0xb43ce47a98f36) (w 0x1bda3d5c0b9005e 0x1dcc0fa47ad82c2 0x13f437e47a38f46 0x1e8c2388495092e)))) (q (q (q (w 0x130420086910dde 0x1e8e1bb844e8983 0xe6a284c5530a11 0x198c1bb84950712) (w 0x2e4260866b0cda 0x13e2260c459036e 0x3ac16384c1086a 0x8740e083a10946)) (q (w 0x16ac2cd85c10206 0x18f42d085c70c46 0x158c2b4856d0c62 0x15f42b985750abe) (w 0x17f42ff86030c0a 0x16bc2e885d30baa 0x2c00187ab0526 0x44007800d005a))) (q (q (w 0x1e8403d80790066 0xc42c982ad0002 0x2e40338069005e 0x13063cd86b0858f) (w 0x115a2b6c79b0d0d 0x199c1bb8495034e 0x1ea4335866d0cc6 0x11cc27e44578966)) (q (w 0x1c413f81f68b5f 0x1c2a13fc0df02ca 0x13042b6827f092e 0x101421185af0cde) (w 0x7043058457097a 0x158c2fe85ab0abe 0xfcc25185970746 0x18fc081821d0526)))))) (q (q (q (q (q (w 0x15d42cf85c50ba6 0xd242f785f10ae6 0xb400182c7068e 0x1d4008800f001a) (w 0x3cc03d80790066 0xabc15687a1042a 0x1a401780310b26 0x9fe05c81b700ce)) (q (w 0xc2df83a10b2d 0x67c35142c780d2 0x68c34c43a18c52 0x167a1d0c3a10d6a) (w 0xbc415144058e9a 0x165e13a81ee88af 0x12542cfc37708a5 0xe843cd86b50c17))) (q (q (w 0x68c22946238982 0x19b4314c377092a 0x188e311866b0cca 0x1a3c34381ad0ec5) (w 0xb400586230d0a 0xc40db80b90066 0x6b613f81fb005e 0x165e37085970d45)) (q (w 0x7ba311c6490b7d 0x1bac35082750346 0x182c2cb46318dba 0x18fe0c980088b2f) (w 0x18c42cb87730d46 0x18c616885ee8b2f 0x165a1a4c3490526 0x6dc019802d0016)))) (q (q (q (w 0xab40d6834904fe 0xbc0188593055e 0x1e403d806700d2 0x14120d6c00f0022) (w 0x66c0ba466d8922 0x6b4342868f0012 0x7ec01881b70016 0x188c2d541ad84fe)) (q (w 0x10d421b81c10406 0x67c0f746238006 0x1e6c34c474d84ea 0x1e863cd86ae8ec7) (w 0x1eae13a863f03dd 0x1b923d7c7630f42 0x7dc3d8c6a704ea 0x15dc30d844708e2))) (q (q (w 0x2c3d782990bae 0x440078013005a 0x1a40188623036e 0x15cc2f783508f67) (w 0x11c43dac4470c2e 0x1edc31f81f48f6f 0x2c3d983490ec6 0x440078013005a)) (q (w 0x6dc05c807b00f2 0xbc2c982ad055e 0x9fc0d6862300ce 0xbc33780690062) (w 0x9fe0188690835b 0x52c06f41ad835a 0x1d8e139862380e6 0x85c2ea86410b8d))))) (q (q (q (q (w 0x193c2e247b38526 0x1e763d9879c8b8b 0x1994334874d0ccd 0x1e742cb46658f5e) (w 0x2c03d82ad035a 0x6dc03380690b26 0xbc01980310172 0xb4006800f0022)) (q (w 0x1d8c31f869e8b2f 0x1c12334c1f503ee 0x125c223843509fa 0x19a63348471091e) (w 0x1bb424684fd0de1 0x7dc2388447086a 0x19a436e86a104ea 0x15cc2bb863d0c36))) (q (q (w 0x165c14c85d30bae 0xab40d6879d0cca 0x1a42c9800b00f6 0xc405c81b700ce) (w 0x4403a802f0066 0xb40068013001e 0x7d22cbc02f0cde 0xabc15683490742)) (q (w 0x1a401780310b26 0x4403c807b00ce 0xe8601681b7001e 0x17d62fa875709f9) (w 0xe8424a879b0d69 0xab41a480b9005a 0xbc0188593055e 0x1e403d806700d2)))) (q (q (q (w 0xb4260800f0022 0xab41a480b90066 0xbc0188593055e 0x1e403d806700d2) (w 0x1a621d0c00f0022 0x13060fa863f0e2e 0x199638284350f69 0x185c2b9863d0b5d)) (q (w 0x1c0c21a84470b5f 0x11c424784970cca 0x2c1d086ef0982 0x6dc0198013005a) (w 0x164c15782ad0692 0x19c034802f0062 0x3c008807900f6 0xb43ce85970cde))) (q (q (w 0x1ec008800f001a 0xc42c982ad0172 0x6b40338069005e 0x114c0cd8008835b) (w 0x6b413f42ad86ee 0x9fe24b8504835b 0xabe14582c50561 0x3aa162c32b05a9)) (q (w 0x16442cd80c1055e 0xb1c30185630ad2 0xfcc1d684a30746 0x171c081821d042e) (w 0x15f42ba85dd0b42 0x414e85d10baa 0x19c008800f001a 0x6b403d8079005e))))))) (q (q (q (q (q (q (w 0x40e327861681d7 0xb43cd80eb0d71 0x9cc03940eb8172 0xabe38d8616835b) (w 0x1722075c0eb0d4d 0xd2632982c78c5e 0x7da1d0c5770bad 0xaea260c2730392)) (q (w 0x714160457d865a 0x1ca2cbc0090b27 0x171e125859b824e 0x177600481c50575) (w 0x1cc2bec1c90af9 0x1ca30bc0df0296 0x70c00446658652 0x52c03946698f56))) (q (q (w 0x2c33486228e37 0x3ac05c8075005a 0x10d423984468c47 0x1d3614182988cd3) (w 0x1d5e14187610531 0x7ba3b1c27f0dcd 0x1ec40fc479d8386 0x85400481930f57)) (q (w 0x1d342cb86c28f5f 0x19a430d85770bae 0x123c24a86e30dc2 0x165e3b187a10f5e) (w 0x2c07586230dba 0x440078013005a 0x194a075c0b90066 0xd2428f46238c5e)))) (q (q (q (w 0x3ac3374349843a 0x144429040eb805e 0x1b8e2fa83528c5f 0x1ea22d7c5af0cd1) (w 0x147a334c02d0172 0x1e1a3b1c50b097a 0x88c16a45738ae6 0x1c5c153422385b6)) (q (w 0x190a3c3c0ad0e2f 0x190e30d84fd0aee 0x174a202c40506a5 0x1ec2b9c29d0ae6) (w 0x4403c866901d6 0x133429440eb801e 0x3c2b945d38e1a 0x19a603d80790022))) (q (q (w 0x14a20fac1cd03e9 0x19ba3d0c3b7076a 0xaa2075c02f01d6 0x1ece17f87af8332) (w 0x3ae01880eb0d21 0x1a0a3dac25100e5 0x1ede06e80a70a0a 0x1ee607580b9005a)) (q (w 0xa723ddc20b0461 0x3723dec011001e 0x175c3de40dd814e 0x10d4223861b0aee) (w 0x125c38286fd0d76 0x1ee4238848f092a 0x199a3dcc0110026 0x199e01787b90cd2))))) (q (q (q (q (w 0x1ee605c802d01b9 0xcc33580eb0cfe 0x1ca333c667005e 0x125c3db47bd8392) (w 0x1efe0a980de8f6f 0x1edc3e0c6dd0cfe 0x1a0c3df86e68f6f 0xc9415f47b78f6e)) (q (w 0x19ac13f86708f87 0x5bc0fc46718f6e 0xcd403947b783ee 0x1e0432547c58666) (w 0xb433386708f8f 0x3ac05c8033005e 0x5541ef86b28ccf 0x2e401680a701b2))) (q (q (w 0x199c33480eb0cf2 0x11c413987b68ce3 0x240a5875700e6 0x19f430b80df0cf6) (w 0x29c06b40dd81ba 0xb400580dc8cf7 0x2e403a8011001e 0x19e233ec0eb01bb)) (q (w 0x19c433e86af0f7e 0x199c07580b9005a 0x199c017866e8ccf 0x1c5a338c7870ccf) (w 0x199c07586610166 0xf5a330c02f0ce2 0x128c102466786ee 0x19ea338c217043a)))) (q (q (q (w 0x1a2c0a980b9005a 0x198c07586750cd2 0x3ae018802f0cc2 0x1492334c7bf0d15) (w 0x3ac2b6467d897a 0x2e4330802f0cc6 0x3fa075c02d0062 0x1c942d04405880a)) (q (w 0xa4e07f82930adb 0x111a330c27f0e15 0x1bb42ba84350c32 0x124c24685a10dd6) (w 0x1bc428280ff08e2 0xcdc15d46198cfe 0x1a2e039867f8392 0x4c00686610c31))) (q (q (w 0x1e40198011001e 0x14b230cc7b901d6 0xa72330c41505de 0x1ed22b6c0ff0ada) (w 0x1bb616a82d9024e 0x2413781930f39 0x37c376812300e6 0x10142b986788f3b)) (q (w 0x1ed609186ec880b 0x185e36086170da9 0x165e3ce82df0b2d 0x1b5610b81fb05b5) (w 0x1b0e361869b06ae 0x52c19c86d50d3d 0x1bb4361867f00e6 0x1a6c091868a8cff)))))) (q (q (q (q (q (w 0x14da091c5970cfe 0x48c06f4597882e 0x158c2df86170ce2 0xa6c06082850b22) (w 0x15dc2ea85c90e9a 0x3fc2d085a30aea 0x1a403380030002 0x2e40758405005e)) (q (w 0x4403a807900f6 0xb40068013001e 0xc9c33240018016 0x1a6142829280cf) (w 0xb405c80010f51 0x19e406e86188003 0x3c00684050002 0x3ac03d80790022))) (q (q (w 0xcf419f80728003 0x63dc80008183 0x17543a685dd0d89 0x19c07f85a10aea) (w 0x1f0436e80690dae 0x2c00086b10ae6 0x44007800d005a 0x1ec03c803300ea)) (q (w 0xa9a000c0eb0172 0x1e1c000400b834e 0xce26883a68003 0x37629880698992) (w 0x15e42d240ff882a 0xa4e19b82d28247 0x19ba193c5ff0745 0x113a000c02f0002)))) (q (q (q (w 0xa4a202c3770966 0x15cc33442938412 0xb522b1c56d0cea 0x1cc2b6c0ed0672) (w 0xb42b145758526 0x1e4008800f001a 0x198c07580b900f6 0x40188687005e)) (q (w 0x3ae27a8520801b 0x4331879b0019 0xc4017802d0172 0x3619082b28003) (w 0xb635d81890df9 0x111c017c7350529 0x14da018c4f309ea 0x145c164456389ea))) (q (q (w 0x96412982d28af3 0x1942129c4ab09de 0x142c28f45918c82 0xe2424783848b43) (w 0x169621a84448b47 0x157e2af85fd0745 0xe6a2dfc3330a79 0x17422e4c04306f2)) (q (w 0x16822eec6570cb2 0x1dd42f245fd8ea6 0x186606180728c2f 0x195e0d4837f08a5) (w 0x163a332c4870b3d 0x14050855d0c8e 0x163e38e851e8143 0x19a60ae827b06cd))))) (q (q (q (q (w 0x147a338c5cd0529 0x3ba33ac1410f12 0x1e1233fc2db0252 0x6f40f1468789ea) (w 0x13cc28f468b88ee 0xd2a361c4450d37 0x1444186851f0e92 0x1b560de82b08d8b)) (q (w 0x1d7236bc14d0ed9 0x4a407846dd850a 0x1cd603182368ddb 0x18341d185690c05) (w 0x180e1bd84548ad3 0x7ba306c1c50579 0x122422840d581aa 0xbe42a9852e8edb))) (q (q (w 0x1dd624884fe8a5f 0xe8a3c2c1390699 0x1ce42dc46018c02 0x16e632085b88e73) (w 0x16ea3cdc1cd0579 0x18c11a45778aee 0x1ea624584fe8f3b 0xa92078c12d01e1)) (q (w 0x2b415247b98166 0x16162c2806a8f7f 0x186a2cac6410b29 0x188e28e861b8c46) (w 0x1f0613c827100e5 0xaca3e4c38308c5 0xe842dd47cb8176 0x16ee17e82a28743)))) (q (q (q (w 0xa523a6c1890e99 0x10ec39447cd8506 0x12c1cd44398872 0x186c222443b892e) (w 0x13d427b85230c37 0x841c9804e8a47 0xafc12a859a809f 0xa0c15a459b8582)) (q (w 0x1f462ac85028f9f 0xd323e9c2e50551 0x181c1d147d58e82 0x1f5e20085208c0f) (w 0x1cb41a647d98a22 0x15fe31c857e8fb7 0x1f760e6804b03ed 0x122fdc6390bf5))) (q (q (w 0x43a3efc6470aba 0x14da3f0c05f02a2 0xa1414d47e38a16 0x1f9610581748537) (w 0x1f9e0c9820b045d 0x16462ea85910a41 0x6b22eac4bd0df5 0xa0c3ae41ad84f6)) (q (w 0x6340c1868e8fd3 0xcbc19680728d1f 0x1fb609780728fd7 0x1fbe18584dd0a69) (w 0x1ef22c8c50b0b21 0x1ef615f82bd0186 0xa643f8c3a103c5 0x1fd614186d48fe7)))))))) (q (q (q (q (q (q (q (w 0x1482351c1890d45 0x191c2d347f78a16 0x1e422c1c06b0b06 0xb522d3c41b0832) (w 0x12ac29e47f981de 0x1ff60c486fa8ff7 0x1ffe175820f05a5 0xa72400c04b01c1)) (q (w 0x192431348038ea6 0x17fe1d184e30bfe 0x3a400285650b31 0x166610681748acb) (w 0x16a2313c20b05a5 0x140c8855d0c8e 0x191e27b84448abb 0x1792043c0870b8d))) (q (q (w 0x17dc2f445c78cb2 0x1bea2f4c2cb0bcb 0x1584002465988fe 0x72e0e5825a8ac3) (w 0xa2414381870acd 0x118621a846084b7 0x32084c10901dd 0x11cc2d2400d8516)) (q (w 0x14ec25584ee8b4b 0x162b580048a77 0x1aa2b5c58700d5 0x163403f406b8b12) (w 0xe8e30283a280ff 0x13e22c3c63509f1 0x184c03f44f98c6e 0x162632785e680ff)))) (q (q (q (w 0x172a2c3c6410b0d 0x17dc2de458d8bee 0x158632485608b7b 0x16b2193c649064d) (w 0x183c00245ad8c72 0x1ae307806a800b 0x16021d1c60f0745 0x17ac2ce45818bd6)) (q (w 0x16ce2f585b28b3b 0x14ea2e1c5eb0b85 0xbac2ba453b84b2 0x180425d81908aeb) (w 0x6463ef85670b52 0xaca2d4c2830561 0x31c06b45cb8506 0x100c28686008bcf))) (q (q (w 0x17ae292851f07f6 0x19c03980ed05ad 0x9c616f827104f2 0xb4a2fbc03f0115) (w 0xce416b46058676 0xa242b3433981da 0xf9c335460f850e 0xb442ef461387c6)) (q (w 0x18d614185cb052e 0x8da31bc3c70115 0x8de1bf802909a6 0xd7c3e080c3057d) (w 0x5d231cc32505be 0x19061058193038a 0x192613b826f00e5 0x36a327c4e70961))))) (q (q (q (q (w 0x19ae0db82b50172 0x2016175805f045d 0xac2094c129018d 0x9f2403c28b0376) (w 0x7f439b427d80da 0xc7e18f88069013 0x80a403c2630695 0x12a4002c0050b82)) (q (w 0x1ac31584e29017 0x17bc168875c901b 0x2be0578008901f 0x15613280550439) (w 0x13ba408c48b0a09 0x204e234846d04ae 0x165a40ac48508a1 0x5bc0eb48178a2e))) (q (q (w 0x206e39c81e29033 0x165a40ec1850889 0xe9a40fc5170626 0x11dc2224821898a) (w 0xc742b54823886a 0x60c2b948258636 0x20a6318834c904f 0x1a8a1d0c3a103d1)) (q (w 0xc4c41446a38306 0xc4c3c248298ea2 0x20b626685309057 0xd2a2a4c5490e1d) (w 0xd32187c261061e 0x1bda417c1350622 0x133437d45558aaa 0x151e2a386f6899b)))) (q (q (q (w 0xc4c40348318e1e 0x78c00881e69067 0x20d609e834c8023 0x15aa147c28f0acd) (w 0x6e40f14837827e 0x1cec1a5417982f2 0x101e2b484068e77 0x15a634082fd0d4d)) (q (w 0x4fe134813f06a5 0xe8e26183a30c49 0xb22136c5cf04d9 0x744235428f851e) (w 0x98418d834a8987 0x189621b84428b9f 0x78a088c1110595 0xd3241cc247047a))) (q (q (w 0x2072088c3110222 0x98c33a483b886e 0x1296252876a8ceb 0x128c074859d0c0d) (w 0x752074c2c90596 0x12f440e459d84ae 0x20f63a9862e903b 0x194e39986530a3d)) (q (w 0x149241fc81d097a 0x2b43e947898f12 0x12de25b883a9083 0xaf415f81d30c31) (w 0x13d429a483b8fd6 0x21163b082969087 0x211e14183190565 0x212612781730425)))))) (q (q (q (q (q (w 0xc5c09bc1370699 0x161e2c386509097 0x22426c40b0a59 0x140a427c19b035e) (w 0x149c28145458a8a 0x15442964527854a 0x2ac00448518816 0x21563b585d090a7)) (q (w 0xd4a42bc5510a05 0xa0c3aa48598282 0x1d063a085ca8eab 0xa92411c1891045) (w 0x50c1a9485b814a 0x217e181853090bb 0x140a430c5f10695 0xc643a748638a9a))) (q (q (w 0x213c34e48658b42 0xa7412d82968d3b 0xc6c18e879084b7 0x112c018865290cf) (w 0x12d430046538312 0x21ae21a883e90d3 0x183a323c6470529 0x21b614e8295013a)) (q (w 0x141242ec26910b9 0x50c3c8486f890a 0xd2c1a9884b062a 0xac40ee82948287) (w 0x21c6287852083bb 0xfdc1eb487387f2 0x54c05380da90eb 0x124e249850490ef)))) (q (q (q (w 0xa5243cc0a707ad 0x7741a547698ed2 0xa0c39685db0af6 0x137c1f883a283bb) (w 0x1f8c3aa875d075a 0xb4428f85210a6a 0x7742ef86550cbe 0xc6428582830b52)) (q (w 0x6e439b487b837a 0x106c3f141b98376 0xeb4250840690fb 0x14843f1853507e2) (w 0x26c326865d0b42 0x1f2c31a85df0bc2 0x21fe141850b0176 0x12e628684b90a3d))) (q (q (w 0x13f23e3c7c70a69 0x624225488188f6 0x22160c085669107 0x221e14a84f7088d) (w 0x13f2444c097052d 0x13dc23f81890ce2 0x22362d6856a9117 0x16fa447c0c301bd)) (q (w 0xabc22245bf89d2 0x224e07582949123 0x225627e871d0b41 0x1f7e3ef85f906e5) (w 0x176c14e43ab8756 0xfec2018868912f 0xa1c07585670a3e 0xa5404b809f09ea))))) (q (q (q (q (w 0xfec4384869853a 0x226630d876290e3 0x1cc161c0c30585 0x226e13d82730fd6) (w 0x227628684b50a3d 0x62414480950531 0x94412a81748533 0x22862468504913f)) (q (w 0x1dca451c0290011 0x142c3eb47738352 0x119e23383868faf 0x229606d801d01bd) (w 0x1b9a453c05101bd 0xba417a86db0626 0x15362a6870e8db7 0x181a0ecc7b703b1))) (q (q (w 0x155c37248a98976 0x22b62a686e49157 0x22be37285530e19 0xf32458c2e70549) (w 0x138429a48b38766 0x5b40df48b58636 0x22de05a8008837f 0xb06160812f0579)) (q (w 0x22e61b6836f0e51 0x1f2217ec2fd0f71 0x11aa23ac475086a 0xcdc15e47c9838e) (w 0xc9415e48bb8392 0x734244846c917b 0xf2e1d783ca917f 0xdbe1b7818f088d)))) (q (q (q (w 0x1492460c0c701bd 0x12cc29248c38ea6 0x1f563ea85a8918b 0xeaa463c4c90a55) (w 0xa642238445013a 0x177c16881030e9a 0x6d41418167056a 0x1a5c38081770d7e)) (q (w 0x2a40d282a6813b 0x75e0b981d6836b 0x2214cc05f0c6d 0x1a9a31bc10f00c2) (w 0x22ac37b44cd899a 0x1ed603687b48d7f 0x8da464c0690d4d 0xe9426d4237804a))) (q (q (w 0xdf411b44d589aa 0x136e02380d6846f 0x1872465c4ad05b5 0x64c3f248cd8af6) (w 0x233e2b186d48fcb 0x159a0a2c5830289 0x22c20c3c18702f6 0x9441a14583814a)) (q (w 0x22c616082bd02ea 0x148425d83f90f21 0x2346285889d0b42 0x234e25d83fd0a49) (w 0x1fb246ac1ab0011 0xda41b1824b0106 0x55c02d810e8fdb 0x235e25682d280b7))))))) (q (q (q (q (q (q (w 0x18aa46cc209045d 0x674154462b80d6 0x237619582d291b7 0xa5a46fc09f0c1d) (w 0x3ae168864d01d6 0x1d52470c3210561 0x15ca471c34b0c62 0xa722b9c09b0272)) (q (w 0x1ae437780390742 0x120437740398cde 0x1a4401c83a18df6 0x239613883448073) (w 0x112c14188cd0da9 0x1af437f86d10e0e 0x1bec23b87028d7b 0x92c47246d18d22))) (q (q (w 0x1be443d86e08dab 0xe9a35ac6b50d92 0x6642dd46e1899e 0x5bc40280728b77) (w 0xbac19c878f066e 0xbac07f43398416 0x227c095807281ff 0xbac0c9880505b2)) (q (w 0x8b425846ff8416 0x15d41a2889f04b2 0x19c06082d90256 0xbac031805f074e) (w 0xe1423740638416 0x8b2383c4ab045b 0x2016060822d84a6 0x22c16c810507ad)))) (q (q (q (w 0x104c1db88050766 0x5bc24d8707074e 0x14c119822f089a 0x1c17585050dfe) (w 0x1f2a029c0630416 0x238c36f408b8506 0x1bd434686b30d8e 0x1a3626386e0889b)) (q (w 0x1ace10582eb05b1 0x1bba363c3e10cdd 0x16ec226866f07d6 0x82c138825d0616) (w 0x4ac125807304ee 0xfae34680530d66 0x8b2226c50b0b2d 0x126c28046df83a2))) (q (q (w 0xfac30285590dbe 0x9c407f82eb0d1a 0x92c03982770416 0xfae02986b30256) (w 0x1e04387844d0e19 0xc2c37b834b0bda 0x1b7e14186cc8a03 0x1ae42f782d1052a)) (q (w 0x16ec280833b0696 0x14c12e830b01fe 0x82c1f5823502ee 0x9c437282eb00c6) (w 0x180a029c20b00a6 0x189a1f5c19b099e 0x1b52029c2eb00a6 0x1f9c32082770182))))) (q (q (q (q (w 0x1406031820b05d6 0x92c039808301c1 0x1562301c12b010e 0x1b562818605064a) (w 0x8b424dc49b0a09 0xa0c29186c88deb 0x149432a85db052a 0x1c1c36886b90e1a)) (q (w 0x1f841fb8413074e 0x5bc36a86f50182 0x8bc259868d02ee 0x4ac28086030466) (w 0x29c16982d900c6 0x16ec10582eb00a6 0x5bc116405381fe 0x8b61058233045e))) (q (q (w 0x92c216808900e5 0x4ac210822d010e 0x8b610582d305b2 0x8d2280c54b0a05) (w 0x126a291c19b0d1a 0x148c2068501045a 0x82c02982d300c6 0x227c039405385d6)) (q (w 0x8b60c987e704ee 0xb64031812b00a6 0x14e10582eb05a6 0x9de1e983cf021d) (w 0x141424583890732 0xf3e03980830112 0x4ac117889f010e 0x82c169806305b2)))) (q (q (q (w 0xe2224dc2eb00a6 0x14061cf83990916 0xf3e043824b079d 0xe361c6846b0711) (w 0x1c0c364c87b0d99 0x1bfe387870d0deb 0x1a5c344887f0cc5 0x22ac35c86ff0d2a)) (q (w 0x108c206842f10f2 0x30445985750842 0x1d3436540c18616 0x1bea2bac6f90d6e) (w 0x24c2ba86b91046 0x193428e83f7021e 0x197c32d85db0206 0x15d637b850b0b2e))) (q (q (w 0x6f421a80bb0139 0x1b4c38086730e12 0x2742ba870c813b 0x77430e45758d22) (w 0x1b9437d86cd1046 0x198e34887030d72 0x4a433d85750656 0xa6436a830b0716)) (q (w 0xe6c23784710182 0xecc1d384ab071a 0x148c2dd80ff0a02 0x126c0b7827f000e) (w 0x4ac1e782330966 0xb4c031827705b2 0xa6617580530416 0x1c3c35c86f50dc9)))))) (q (q (q (q (q (w 0x3021c6c6d50e1a 0x103421640c1810a 0x19c02485748a03 0xc2c1c5838d064a) (w 0x108428086d10966 0x8cc13b82990182 0x148c13f849b079e 0xb4c16c812b00c6)) (q (w 0x16ec07f820b05d6 0x9fc3488053000e 0xcec33140c180a6 0xc2c2dd80c10656) (w 0x8cc259827f0a46 0x18c16c812b079e 0x82c175805305a6 0x1ea429d846a8183))) (q (q (w 0x194c35c42778916 0x1a4435e809d0d6a 0xe2c2ac81550672 0x1b4425981770616) (w 0xf5c1b580070a46 0x3041ad8107020a 0x4ac1e7823304ee 0x9fc24d816f05b2)) (q (w 0x82c17582d300c6 0x27602985bb01fe 0x1af435c86530df5 0x3fc04e833b0d22) (w 0x1b4425981770616 0xdac2dd827f0a46 0x304083810507ae 0x4ac1e7823304ee)))) (q (q (q (w 0xb4c24d816f00c6 0xbac105805305b2 0x111438040538a06 0x193428e84f30a16) (w 0x27627e863d0206 0x30627e82af0b49 0x1b4438586fb0e06 0x9de20983bc820f)) (q (w 0x1b94381873b1101 0x974138870b0d22 0x14c08384b30466 0xbac10585230616) (w 0x1ff435c410780c6 0x148c08382998d22 0x16ec03182eb0416 0xbac359812b045a))) (q (q (w 0x5dc222410780c6 0x8b6119822f0966 0x41e17581070c4d 0xabe27e82830ce1) (w 0x189a19cc1c70fc9 0x189a031c2eb00c6 0xac4366438d85d6 0x1cfc081844509ee)) (q (w 0x6240f185b50b6e 0x77432243cf88fe 0xf3c37d449b89fa 0x1b3c47186e6879f) (w 0x12cc35c83cf0dfa 0x8bc11a825d04e2 0x148c0db816f03a2 0x14c2dd82eb0416))))) (q (q (q (q (w 0x41c19c80630d22 0x1c321e7c38d0616 0x1e3c1a2450181fe 0xef41ba8038868b) (w 0x4241a2864f074e 0x5d40bb8093014e 0x1d2c1a540398256 0x426372870f0a16)) (q (w 0x104c084864f074d 0xc2c01c810f07ee 0x4ac03980890a02 0x8a4043824b0d66) (w 0xbac291825d04e2 0xe3419c80630b76 0x82c08383cf02ea 0x24c1fb810e8073))) (q (q (w 0x1b4c0ab809d0eae 0x42646e832500ce 0x1814372849b0d99 0x1964185870f0212) (w 0xea42ff41098d72 0x8b444183f1086e 0x40c3f185351072 0x191431e87810b7a)) (q (w 0x142c27e809d0c76 0x1ae437d81090a66 0x1c2c32c830b08b2 0x5d40bb82330966) (w 0xe4029838d079e 0x41c19c86910b76 0xbac10580630a46 0xaf201cc0ff0e1a)))) (q (q (q (w 0x1944361405383a2 0x18e2eb87250e66 0x27634886590e15 0x3fe1a587490ec5) (w 0x41e16088bb00e5 0x1cba084c25909e1 0x163c44041578126 0x4f420087888453)) (q (w 0x30623980c0845b 0x1132119c02f0889 0xc64158424b8616 0x99c3c842598506) (w 0xe362388720868b 0x1daa1e7c18903c9 0x22521f8c517050a 0xa2c47044378966))) (q (q (w 0x126e1318858888b 0x1ca2280c4bd0e41 0x15fc2b545238302 0xba4152403b8076) (w 0x15d60c1829c8a77 0x15fe343880f0695 0x216a0eac17303a9 0x2b43c1458f8602)) (q (w 0x193e1fb87f68c0b 0x3ba329c8df0539 0x54c1af466381e6 0x158605e85608ce3) (w 0x197a339c1690e6d 0xc341a5467b8fb6 0x1a2617685308d0f 0x1a0234ac3130699))))))))) (q (q (q (q (q (q (q (q (w 0x10543884697882a 0x133438646b38d06 0x1ad624586ee899b 0x7da2c8c5910529) (w 0xe0235bc0850112 0x741eb46bd8042 0x1b2e25d8406803b 0x1124369c36b07ad)) (q (w 0x1bd61be83d68dab 0xdec1d346f98162 0x1bfe346845086f7 0x1a1634786a30d09) (w 0x1e8a2a5c54b0ded 0x1bba347c4870ef2 0xc0c41646a38906 0x1c1e1bc83d68e03))) (q (q (w 0x1be2031c0630529 0xe9c00486f98826 0x14a2384c0390ffe 0x1cc239dc4110996) (w 0x11f4377474b82ee 0x168c235447d8df6 0x125c1c345a388de 0x5440704387891a)) (q (w 0x1f6e02480728eaf 0x3823abc0490ead 0x1bc0b247e1807a 0x1f96346845482cb) (w 0x14aa3f3c41510f1 0x57438d47fd85da 0xdfc0d784548e37 0x186e30d851e835f)))) (q (q (q (w 0x1ffe0e6889b03ed 0x217a402c0ab01c1 0x98c4134859882a 0x1e2e2ad878a904f) (w 0x1dde41a8777103d 0x1ce441c485b8626 0x14239cc5ff0b9e 0xa9c1a1801f00da)) (q (w 0x207a052c0a50b06 0x1aa436c82630f32 0x160e36d82ff05d2 0xa5236dc55b0a59) (w 0xc7409b46538ca6 0x1e66176882c826f 0x15aa329c1870ca5 0x2092416c1330276))) (q (q (w 0x4f433b483984d2 0x217e1a5834d04c6 0x1b6a43fc26306a5 0xd2a44fc4150606) (w 0x4440a2831300fa 0x145c1428695061e 0x22ae03c81448d2b 0xd2c1a682690289)) (q (w 0x233610784b09167 0xaf40ebc24f03ad 0x158c3ae48dd85a6 0x17b42f7878105a2) (w 0x1cc246fc2630696 0x54406b485590aa 0x5c05048e1808e 0x49c0b283428143))))) (q (q (q (q (w 0x2396134856a82cb 0x1c2a473c64d0fad 0x11dc40e48e987be 0x20e41a948eb886a) (w 0x20e62e7882d069a 0x194e32982891111 0x20e62ed872d1072 0x1ab2444c2ed01b9)) (q (w 0x18c414e46ad903e 0x1a3c1ee86f08c63 0x1aec2b18295005a 0x20e432a402d882e) (w 0x23be47486f691db 0x1ca478c3dd0ddd 0x15b43ab88dd066e 0xa522b6c0a705de))) (q (q (w 0x17bc3c082d10ac6 0x21fa3abc34d0bda 0xbb435382631036 0xc2c15e88dd036e) (w 0xa64340813d0eae 0x1244238856d082e 0x1cc22b6c50511e2 0x205c32f85db0532)) (q (w 0x12442b686d90626 0x15b635c850511e2 0x14142b683dd0d69 0x1a442c456d91de) (w 0x15642b686908d6b 0x140a2b6c8ef0a06 0x23bc28d8817915e 0x15b647787d10ada)))) (q (q (q (w 0x1bc070839300a1 0xb0415e834302ca 0xf5c014800902de 0x2b4293853b054e) (w 0x15b40b2c58f0a0a 0x23bc281855911de 0x13d427982328687 0xd0e1a186f68467)) (q (w 0x512293c28510a9 0xc6c396835300ee 0xd2407f8655063a 0x142c1318763097a) (w 0x171c2f8869480ef 0xd2639885d10e4a 0x15b61bb84950735 0x1dcc0fa481b8096))) (q (q (w 0x23842cd48558912 0x214a2cdc0a701b6 0x9fc47845938b26 0x1bdc1a188ef11c3) (w 0x22c416781748687 0xa72167c1c50c1a 0x144429348f3831a 0xd0e1a1870e91eb)) (q (w 0x1b0247bc18d110d 0x233a47cc3190626 0x17b4467c73f0f02 0x23f60dd85fe91f7) (w 0x11b4234816f0b39 0x11b6407880688d3 0x1e2a012c0250701 0x13cc448459d8602)))))) (q (q (q (q (q (w 0x1ee618087b88f17 0xd423a7c74f0fed 0x23521a8c2690276 0x6643dd480f8f66) (w 0x11860de84608f77 0xc640ee865f0fc5 0x4ae09580ee9123 0x11a440984c51029)) (q (w 0x11fc27e4469890a 0x20561ef86ce9027 0xf7c341889f0d51 0x2054141831908da) (w 0xb438248ff8686 0xb443e681df09fa 0x191432f85ef037a 0x4f40ee834d0faa))) (q (q (w 0x205418c829111fe 0xf7c349402d8686 0x1b3a016c02d03bf 0x105c44847058e2a) (w 0x77c38283df0e22 0x2102016c343005a 0x1d3a38ac0ad101e 0x1c123a7c13d0802)) (q (w 0x1c54354480f8686 0xefc2b84715900e 0x6ec27185ff0c5a 0x145415982b1017e) (w 0x14e42b18427093e 0x1e041fb872b0b2e 0x17cc39f86110db6 0x105c18c87150bda)))) (q (q (q (w 0x1674341813d0b06 0x1ddc36c871511f6 0x1aec20b859d0d06 0x203c18c802d07be) (w 0xbf4354456383be 0x1a0a17ec319100e 0x197c39682fd106a 0x1c4435d8319089a)) (q (w 0x158c0ef83df0d9e 0x1e8a016c343005a 0xd0c36641df8922 0x1ad423686a685fb) (w 0x11a22b1c2830632 0x5dc3428665070a 0x105c46787570d4a 0x19dc42f813d0bda))) (q (q (w 0x11a6141831908da 0x4ae169812b05b1 0xce39580330a61 0x11a4176812b041e) (w 0x197c40f44698ac6 0x11a436c831903ba 0x11a6016834305fa 0x14ee35c80ad0a75)) (q (w 0x1cb441986b50d31 0x1b642c786ad0cbe 0x19dc39688328ac7 0x160e40f87770cbe) (w 0xbfc3d988d50541 0x160c3bb8679015a 0x14ec36c88f90ac6 0x109a234c34308d2))))) (q (q (q (q (w 0x1cdc30083ff077e 0x1cbc0b480170ace 0x144c28a82470f9a 0x165c29c80bd017e) (w 0x1e041688611108e 0x17b42f785f30e7e 0xefe09e88350faa 0x1b321ffc4690d21)) (q (w 0x21d428e44278632 0x56411784b30052 0xe9c10782d90c06 0x1c2400486f900c2) (w 0x56601c82eb014e 0xb601683ff0fa1 0x1cbc0b480bd0141 0xa0c14a884704b2))) (q (q (w 0xb601686e48143 0x2f644087430fe9 0x201a016c02d0ded 0xb6627e86450e5a) (w 0x5fe307817f0529 0x23621ffc2e90efd 0x177440f426f84de 0x76435b44698e62)) (q (w 0x7661e6806f0112 0x11a21c3c3870a09 0xbbc37e86d9031a 0x227c36d83770d52) (w 0x146c34186b30fce 0x105c1ee86f1077e 0xbf617e831907be 0x10ec1ce837503b1)))) (q (q (q (w 0xe1c478804b092e 0xb41a182fd1142 0xbf63c386b883b3 0x1aea0ecc02d03b2) (w 0x15ec050438787be 0x1d3c226865f0bb6 0x1c1418c83df0e22 0x7641a183870192)) (q (w 0x140c0ec85588143 0x1b9401687870142 0x11641c440a18dee 0x64c0e381f283b3) (w 0x1dac22e82588327 0xa0c18c873f0f02 0x194c47243438a16 0xe1e39685db06a6))) (q (q (w 0x16a403e82390ce5 0x1c3a1cec34b069a 0x6c433240a18142 0x10ee1308790877f) (w 0x5c2e5808d0739 0x1d6c25e88c2873b 0xa8c054874488bb 0x83c11840a9854a)) (q (w 0x60c1d144698992 0x12e41a244c98312 0x11c0af80e0868b 0x99c1a745158f7a) (w 0x29415e434f8276 0x144004806f03a2 0x1dbc0aa80e1003e 0x14ee02380e0814b))))))) (q (q (q (q (q (q (w 0x1b5c0d9801f01c1 0x1a9a2b1c1d303a2 0x1a5436c45838e8e 0x1c9401c85c70be2) (w 0x28c14e80090ba2 0x163e340866f0126 0x165e368886b0df5 0x173c1a681171165)) (q (w 0x16761048280822f 0x2be05788d50fa5 0xb242eec16d0381 0x1cb408b87e28bff) (w 0x45e32586550f02 0x1b6417580390c6d 0x1dc353858f0692 0x1ae434886fb0532))) (q (q (w 0xe405740778d02 0x4d609a8836815f 0x1f4a1a4c06d018d 0x106c2b5458f8356) (w 0x1cb43f1813f0b9e 0x180e32586550f02 0x14d413481211019 0x6ec18c88e30a6e)) (q (w 0x1d542e8873f04b2 0x6ee25683a68243 0x11f209dc13b06a5 0x96623887130fba) (w 0x920eac24f03a9 0x10f426640258772 0xee60ae84da849f 0x11a2266c2e50f75)))) (q (q (q (w 0x11dc230446985da 0x136e131857e88c3 0xd12167c197059d 0x17fc222434584be) (w 0x43a2bfc28b0a2e 0x210c3e541498292 0x110a2ffc73f0f02 0x16cc316460f8976)) (q (w 0x91c254857f09c6 0x1e0422285790a6a 0x138e145873f0b8e 0x116428581db0b2d) (w 0x1a9c3a382a68aff 0x19bc056857f0b67 0x15fe33780ad0f06 0x3a2308c47710d5))) (q (q (w 0x1f1c290462d875a 0x384042842d07ee 0x1cc21084dd0dae 0xb04237830b066e) (w 0xe142b18305057a 0x1c0c40880a50e8e 0x146c0ed8533068e 0x2b415382a50a16)) (q (w 0x1814337857f0e16 0x14cc1a3802d0cde 0x1c32052c66f03b6 0x29438642c190ae) (w 0x29442b8164814b 0x19bc0ed8533068e 0x1e1c34840a58e16 0x29633780a502cb))))) (q (q (q (q (w 0x16cc19bc26301fd 0x1e0c05684270df6 0x29633780ad014a 0x76c05282c10059) (w 0x5943378533068e 0x312016c70b0cde 0x12cc0ef40a5824a 0x77e32b800882cb)) (q (w 0x1cfc44e81210b95 0x7742e886550cbe 0x48628583190eaa 0x75c0eec7090cfd) (w 0xc4c36c82bf057a 0xd42213c4590616 0x12ec39285a70be2 0x227443487e3116a))) (q (q (w 0x187432a865f1046 0x5621a8c50b1072 0x1b641a88681022e 0xd1c050842311ea) (w 0x184435384350a66 0x23b434041178a16 0x5661fb840d0a42 0x1b343538427022d)) (q (w 0x1a4414c887b0c22 0xb433786b90a16 0xd4605587e0822f 0x74c00486d700e6) (w 0xafc15e80c303a2 0x55403b44278616 0x1ce203bc4230d02 0x21c429a84bb113a)))) (q (q (q (w 0x20e432a865f0b42 0x1da2b1c1890a16 0x109c2b18681081a 0x48436688110742) (w 0x14cc1a380a10e06 0x19bc08b86910d72 0x145203bc6fb005a 0x45e185860d10a6)) (q (w 0x1d43c8836d0c1d 0x137c20d8419020e 0x117c45a87e3036e 0x187c3c087a708ea) (w 0x10d4285864b0ca2 0x10440241078706 0x1d8c35386410012 0x45c45d86d7020e))) (q (q (w 0x41e29983470142 0xdb614284350b0d 0xb2423a88b5037d 0x6fe2e3861f0f02) (w 0xa6c22380930da5 0x13e214dc6150ba2 0x6040c880e50bd2 0x6fc30a836f0536)) (q (w 0x10d443886010b5a 0x12ec44e8763050a 0xdb43fb83f70b42 0x9408541bf8a16) (w 0x29c2cd83d70dda 0xfdc0df868102aa 0x41c36c836d0fee 0x14143778471022e)))))) (q (q (q (q (q (w 0x76c28582ab04fe 0x41e29983470142 0x1a0401281290215 0xfdc1eb827f01b6) (w 0x1fdc049813101fa 0x17b4325872f069a 0x1b3418c83430ba2 0x1dc4508703020e)) (q (w 0x1bec016866f0d72 0xd1c16080a0804b 0x145c29340778a66 0x9403b866e81fb) (w 0x118c27b8294804b 0x16d42db861f05a2 0x1de131818303c6 0x75c03b81dd0d4d))) (q (q (w 0x1b6415f82bd036e 0x11c422c830b0626 0x12fc01b879080ef 0x19342dc85a103d2) (w 0x106420d84df09c2 0x237c26d85ef0be2 0xde13188070306 0x2ac00483eb074d)) (q (w 0x2332083c37b07ae 0x56208bc107098e 0x77415f41598a16 0x45c2758109095e) (w 0x83427884b08213 0xdfc00488b1039e 0x41c42784c708aa 0xdc35381590212)))) (q (q (q (w 0x11c4377838300ee 0xd1c050866d0a0a 0x1b2435c84590a66 0xb433780250d72) (w 0x1dd2016c70d0d22 0x215c01640378aa2 0x19bc29983470142 0x1de4378702805b)) (q (w 0x1da050c1650b41 0x942498025005a 0xb605583d6804b 0xb203bc2690275) (w 0x2ac383402d86fe 0x426012870a820f 0x19d208bc4bd1131 0x21ec090413b897a))) (q (q (w 0x56625d88668243 0x6fe2dd88d50ecd 0x77637783e50211 0xd32106c3e50ddd) (w 0xa6e09c809b0c62 0x2405880610291 0x52617580390526 0x9a432a887110cd)) (q (w 0x522149c5731072 0x5263538681081a 0x21b2160c5270db1 0x99c32a856b0bb6) (w 0x25412d42678ec6 0x20940c3c86d030e 0x96e39685db027e 0x4741fa80950c59))))) (q (q (q (q (w 0x1f8c3a885a10c5e 0x1e04168864d0596 0x142c2f685ef0b8e 0x20a204ac2850626) (w 0x25408ec1390136 0xd4c4368134812b 0x1954133872d0bb6 0xc6c18e8763031a)) (q (w 0x45e0c68116826b 0x97c133878110f9 0x1d8c0c680ff0c96 0x1f8c1fa86ca81ff) (w 0x22742d087f71056 0x19342f6865d0596 0x177c39f85e10b12 0xa2c3e583130a16))) (q (q (w 0xc6e17686a684cf 0x1a9a18ec09b104d 0x216c34040dd81ba 0x207a1a1c7b90dee) (w 0x1cc21b6c1410cf6 0xd0c36c436f8312 0x17b43c286808687 0xc4c1b643838e7e)) (q (w 0x1a442cb870286db 0x1c34285827f1022 0xf9617286a703ba 0x1c3437d83370d21) (w 0x1b6418981dd04fe 0x80c14743f587ca 0x5f61b9844702fa 0xd404c83d901a5)))) (q (q (q (w 0x22d421a853702fa 0x7741c587030da2 0x4e437d85170626 0x40c2f687810b8e) (w 0x20ac2f885950bde 0x204413f86910212 0x157c30085c30bf2 0x147c43884bb0c0e)) (q (w 0x20ac2f7864d113a 0xfd438685690df6 0x7741f286d90a2e 0x1ae40ee866d0212) (w 0x12ec149403590ae 0x19540a485a1113a 0x484366825b026a 0xa6c07f81488133))) (q (q (w 0x26609086cd0132 0x168444e83f31151 0x15c42e386510596 0x173c41785d10e4a) (w 0x2541b78591027e 0x26436c8313050a 0x1a4437d82990a16 0x42401a82910e1a)) (q (w 0x96c0c38602812b 0x1a4405086550bb6 0xd40ee80950e1a 0x2560ee827f0212) (w 0x225a050c49709fd 0x208c340861d0136 0x1c9c36c84b305de 0x1bec381843501fa)))))))) (q (q (q (q (q (q (q (w 0x42414882990d22 0x2542a887a9006a 0x2542a880a103ba 0x77404a803703ba) (w 0xde1b686d8806b 0x14cc01a83470ab1 0x26c40140958a06 0xd437b40a18fae)) (q (w 0xd4174834281a7 0x1a0201ac6b9012a 0xbb417786a7063a 0x1a440848141006e) (w 0x9fc01a80d3012a 0x31415f403583ba 0x20643c7807104aa 0xde15188110f1e))) (q (q (w 0x1a9c15b80af0705 0x18440de83190176 0x142c38186cd0df6 0x1b3413386fa812b) (w 0x42404a86d911f2 0x25638686910846 0x2143cb80b50099 0x12441bb839b072e)) (q (w 0xd401b8389012a 0x25608480c903ba 0x193415b887111f9 0x12ec25a873f0bfe) (w 0xd3443285ed0bde 0x2be18c80bb0272 0x1a9c05781bf0d01 0x1b3437d8319066e)))) (q (q (q (w 0x1c3422c8109006a 0x77401a80370d22 0xefc04a81090192 0x14cc3e881dd012a) (w 0x2641604037868e 0x1c0c37d8299086a 0x42401b86b90d22 0x10a400e40378a16)) (q (w 0xe6c1cb8085009a 0x7624883770eea 0xda04ac84f0d4d 0x20441c4870d003a) (w 0x7608481dd0192 0x7429983470fa1 0x13400f859e803b 0xddc1cd8397010a))) (q (q (w 0xde0cc86a6803f 0xd4428404d8012 0xf8437b401d803a 0x7e248801e806b) (w 0x76084801d0069 0x1c2c00e827f03b9 0xd625083a2803b 0x2660c4888b088d)) (q (w 0x1682057c1ab0099 0x5fc2b340c58882 0xa340ff857881a7 0x3fe257884881fb) (w 0x1bea084c33b0579 0xa1436041218ef2 0x68401541358506 0x63c442403f807e))))) (q (q (q (q (w 0x5f63a0834c8293 0x5f20bfc54b0a05 0x5fc38540bb8176 0x61e0c687cc82fb) (w 0x13620bec3e102f9 0x1d4c3a841998776 0x1d2441a41bf8c5e 0x1ca0eec30d0fb2)) (q (w 0x104c01f810f0f6a 0x684030826f06fa 0x1a43fe41ff85d6 0xc5412f834a84ab) (w 0x334067863484b7 0x18ac27240bb8176 0x97e0c481e8819f 0x1a42133c16f0579))) (q (q (w 0x1e2c390426f84c6 0x17bc0818448851b 0x12f409d849b09e6 0x12f4361428f830a) (w 0x21c40ac87208527 0x1914396850b00ee 0x11fc27e863d0c9a 0xa6e240881c82b3)) (q (w 0x14d215bc7610539 0x90e19182c90486 0x235a160c13d06a5 0xa143ad431d80ce) (w 0x6f43f882948647 0x22aa19bc1830506 0x31414a4343822a 0x1b52062c5d10c96)))) (q (q (q (w 0xa7414a809309ee 0x143425a851c86db 0xb5410f82da8707 0x5dc0c687aa843f) (w 0x8cc27b861a8713 0x1a434f406380c6 0x11c40bb82b680d3 0xade1bb87a308aa)) (q (w 0x11ac00481c70139 0x71e27d84710e26 0x1c0a1cbc1350529 0x202a1cdc447086a) (w 0x15e429a808d02d2 0x5c190800d088a 0x23c002408d8486 0xb2c29a84a902d6))) (q (q (w 0x1612180170af2 0xd1c28188e10d7d 0xd1c47886be82d3 0x1afc281416b8a06) (w 0xa821f2c3470487 0x2be35382f1015e 0x23ac29281650df5 0x100432d81030c9a)) (q (w 0xbcc3868681089a 0x1c0c431870f05ea 0x1efc05680af07ca 0x205a057c16b0d22) (w 0xd1c2f0865d089a 0x5961f288630e1e 0x18e4192835d11b9 0xf5c1fb862f0db2)))))) (q (q (q (q (q (w 0x20741cd86a706d6 0x196c21a81030c9a 0x12443f186fb0532 0x140c28288af08e2) (w 0xd1c0b287f50d9a 0x5ac1f284170e06 0x1ae4431870f0d22 0x239c32d40af815e)) (q (w 0x29c3408817089a 0x218c3878347015e 0x2be0b5881107ca 0x229a0b2c4bd0c45) (w 0x5a4057416b914a 0x38c0728808815f 0xa8628b82cb0af2 0xda41b0815d00cd))) (q (q (w 0x5960b288ea85e7 0x14921aec4050b41 0x46c080439b8e3a 0x40c0c282928203) (w 0x91445543f58c9a 0xd2c0f181e9022a 0x147a08ac5bd0e5a 0x1772122c2cb0c2e)) (q (w 0x8e403e81e1111a 0xd3415882c90222 0x1cb42bd85e50d0e 0xd12202c30d0516) (w 0x1094135814510e2 0x78403e80cd0226 0xeb4343834d0472 0xacc288851f0a42)))) (q (q (q (w 0x336186828b0562 0x120c0f083c100fd 0x16ac30480010382 0x1e440ee80f501f2) (w 0x128c0748729064e 0x2441f9823f02da 0x171c16582c90232 0xac406685ed0be6)) (q (w 0xeb4186828b0566 0x101432a851f0a42 0x101a000c51109fa 0xfcc251842501ea) (w 0x17b416582c9069a 0x42ef873f0b12 0x1954290851f075a 0xc3414584fd080a))) (q (q (w 0x3d431640018a22 0x1c84290809107e6 0xacc1658111069a 0x171c39684050c9a) (w 0x18ec322863d0e7e 0x4288830d0516 0x1fe41085288003 0xda41b1832f0359)) (q (w 0x1b404188c08123 0x138c325876281d3 0x1444190850108fe 0x3e628b879281eb) (w 0x1c9422786511189 0xb320a2c093053a 0xc9433841dd850a 0x31427e41e185c2))))) (q (q (q (q (w 0xc8427140c58c76 0xb3619282d2847f 0xb8617185530a59 0xda41b1827900cd) (w 0x5260a48600864f 0xb4a0fcc04b03f1 0x22f419282df03ae 0xd1617c88c683af)) (q (w 0x121e0c3d501c1 0x145c04640058a2e 0xfce189800487ab 0x1bd2202c02d0011) (w 0x10fc31944078156 0xd8c13d8066882f 0x19ba13dc2e305e6 0xa0c422420d841a))) (q (q (w 0x44e089834c8833 0x126220dc4590939 0x1164389442588b2 0x10a62358702884f) (w 0x13b221fc46f0e05 0x121c381444588b2 0x117e2458702888f 0x1c0a231c48f0e05)) (q (w 0x1224381446b891a 0x11d6242870288df 0x1c0a0e6c1cd0e05 0x13a4381448189ce) (w 0x7460e887028907 0x1c0a0e9c1d30e05 0x72c38144858cca 0x121e26187028397)))) (q (q (q (w 0x1c0a244c83b0e05 0x1ea438141f583ea 0x12362df87028917 0x1b4219cc3390e05) (w 0x14c381448f88b2 0x124e347870280a7 0x1c0a24bc5a30e05 0x1e6c38144998ffe)) (q (w 0x128642a8702893b 0x1c0a0c9c1930e05 0x22fc38143bf877e 0x12fe3e487028953) (w 0x75a261c76d0e05 0xdf413b41d788b2 0xdf61f6866e84ef 0x11662a783df0ded))) (q (q (w 0x17ac0c5809701a5 0x176c32687cd0e5e 0x10ca069c6450c7a 0x5840cc84d90766) (w 0x19bc29e86f70956 0xb7c1f3845907be 0x1b9436c832b05c6 0x584431870a82c3)) (q (w 0xeec1d341618dca 0x1e5408283628317 0xe9c1dd83b707ae 0x1b9419582c50ff6) (w 0x416372832b0a7e 0x23ba0ccc22106bd 0x584082854f115a 0x41637286d90a66))))))) (q (q (q (q (q (q (w 0x19bc1d383bb080d 0x19542ed82970136 0x1c3425982830b42 0x1cc3da835e82c3) (w 0x1a440ab803f00ce 0xa8c35c85fd0eaa 0x8941108227046e 0x12cc37d84d50412)) (q (w 0xfe38684ad0e1e 0x1fe20abc4ad0dc1 0x55c109807104a2 0x1c37286cd007e) (w 0x2940cc403f895a 0x12b445e87c31092 0x2961eb80ab064a 0x55e1bf83b709a5))) (q (q (w 0x12b40ab818b0149 0x12b40ab83d6814b 0x29401f818b0162 0x1fe201fc4ad0dca) (w 0x84c03882510df2 0x12b400381bb09a2 0x2ac1be403f807e 0xf42f340a58e16)) (q (w 0xd6c05283ed0cde 0xb3416980670652 0xb84296870b0aaa 0x584387403d8e56) (w 0x1c2c057866e814b 0x29605286cc8157 0xaa40d881ab09a9 0x16a003c007116e)))) (q (q (q (w 0x29434080b10316 0x1c35c8067064a 0xfc372803d05a6 0xf6058812a800f) (w 0x235a02dc05b0639 0x192c3c0870d0496 0xfdc20686f70a3a 0x1c3c285812b00b6)) (q (w 0xf6259870d007a 0x16e20a80b100b5 0x29637b85551099 0x1c01e805b0255) (w 0x1cba003c6e5007e 0x1cfc2ed85cb0196 0xf62d0864b0caa 0xf435c819d0ecd))) (q (q (w 0x24095803909aa 0xb34366870d0966 0xf646b830b095a 0x1d7405c83b90d21) (w 0x195439f85db0b96 0x29c35385a10c96 0xa0c004812b0072 0xb3436684b30d72)) (q (w 0x235c185831d095a 0x1c3c01e866f0f7e 0xf84052403d8e1a 0xfc1ef80aa807f) (w 0x235c185803d014a 0xa0c3ad88c8807b 0x1c2c1ef80a4807f 0x1c01e872b05c2))))) (q (q (q (q (w 0x16e08286d90dca 0x6c4026821509a9 0xe34229404d8546 0x12cc105817109aa) (w 0x5cc45e40b18e1a 0x1cbc18586cd05a6 0x19543c085db089a 0x140c35f85a10c96)) (q (w 0x22c33740cb8dca 0x29c18586cd0e7e 0x4ac16982cd0c96 0x32c38580b10b42) (w 0x142c25983d70126 0x1ae437280090e1e 0xeec3868007009a 0x1c01e83a7076e))) (q (q (w 0xe409540078dca 0x16c003403d8416 0x1f02003c1050db2 0x13619382f30296) (w 0xf3c11d807b0075 0xad43fa811f0d16 0x2201dc1bd0506 0x1fbc15e405b86a2)) (q (w 0xe7203dc1d1090e 0xb0c0d6408b8226 0x1fac1b340b186b2 0x41617182f28197) (w 0x1f1438d804701bd 0xc2c31a80b90666 0x47e12082168227 0x52e18881330699)))) (q (q (q (w 0x55e2ed810306d9 0x1c6c0ae832d0f79 0x11c3f587bc82c3 0x3f607e82a082e3) (w 0xb2a0b9c4470f45 0x5aa0ccc51901ce 0x5dc305416b8186 0x6ee0ec881a833b)) (q (w 0x84e1da83b1073d 0x18a10bc45f0a09 0x88625e818d08e6 0x20fa112c04b0931) (w 0x118c11242279116 0x11cc21a8116844b 0x8ee0ae8488846f 0xaf20aec15d0a75))) (q (q (w 0x11cc28042418fd6 0x131c11a424b8a16 0x22c1594235841e 0x18ec322873f0e5a) (w 0xa0c27e82af108a 0x67e0cf88408117 0x1cfc2e387810119 0x18bc0df85910c96)) (q (w 0x8fa046c2850a22 0x21c429141bf88e6 0x18f42ed864d0e62 0x12d404f80970c8a) (w 0x1c8442284fd0976 0x31211fc2850a22 0xa2c288823f037e 0x72406a857c818b)))))) (q (q (q (q (q (w 0x2d42c740d58e36 0x8fe0c48868837f 0x8fa026c2df0099 0x18f432686450bb6) (w 0x5260a483a2847f 0x946372801d0e1d 0x130a150c61f0eb1 0x8ac0c942a38346)) (q (w 0x8ae2a886f68327 0x1bda0adc15b0ded 0x155c37b42af8a9e 0xb1620586f6856b) (w 0x1bda166c40f0ded 0x103437b415582aa 0xbce1e186f685c3 0x1bda188c4090ded))) (q (q (w 0xf1c37b431d883a 0xc9e1e286f6864b 0x1bda194c42b0ded 0x53437b414f829e) (w 0x58e0b186f6829b 0x1bda0afc15f0ded 0x10bc37b432d8866 0xd6e21686f686b3)) (q (w 0x107a1b6c4310ded 0x108c1e4438d8846 0xe8e21183cc873b 0x15621d8c4230ab5) (w 0x142c28043b38846 0x9162888244876b 0x14b21dcc7ad0659 0x155417a83bb858a)))) (q (q (q (w 0xf163d680da8787 0x9f21e3c14f00e5 0xb1403f407180e2 0x2b406d407f8e76) (w 0x5ae036816a84fb 0x164201ac3ad0069 0x1a6c22443ad8802 0x175c39287330ca2)) (q (w 0x23c2b243c98f9a 0x128c0ee82c90236 0x23e00b817b0992 0x3d208dc71f0fb1) (w 0xa3427e40f58496 0x7762a383ba82f7 0x92e0a7816300e5 0xe32146c73d09f9))) (q (q (w 0x19c169412d825a 0x16142b0876480cf 0x12e418b8079019e 0x96c0f3801102f2) (w 0x1cb42de864d100e 0x191431e873f0c3e 0x6f444086e30c76 0x22a008c26308f6)) (q (w 0xc541a54079861a 0x212c42e856b04c2 0xd4c1a181e682f3 0x5e409f826900ee) (w 0xc5439685bd0ad6 0x220405e8645062e 0x14a205ec1bd08f6 0x6414e413f858a))))) (q (q (q (w 0x1dcc24240198036 0xa2404b88448037 0x18f432688710292 0x12ec25a844109fa) (w 0x176c32688688293 0x1f7a0bcc6450c7a 0x149404b83a91172 0x40c32688450886)) (q (w 0x13d4279850d0a1e 0x79e27e87210c7a 0x9a625e818d00c5 0x80610081fd0f21) (w 0x14c214ec46f0d21 0x9cc38d4007800e 0xb7616e87be8687 0x203201fc03f0241))) (q (w 0xd3c289845b048e 0x17c42d485370a72 0x1744392873f0f02 0x18d414b80bf07b2) (w 0x123c2830632 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4612231010061755310135),(2,7748657933325291755529971681239061),(3,1139531664620781626),(5,125906229469332),(6,1396185707433091094),(8,311998673296354758773438783529),(12,169329421623301),(13,125907571646566),(14,8523808833),(15,9187509983536232071320),(18,1121466134257213464),(22,125908846583941),(23,196266382737444),(24,4538367472023697268772),(25,139103925928109),(26,4095668131704727093292),(27,99516876611628),(28,102815948365981),(29,3457018417376734261557510067379293882989871108),(30,103366643785891),(31,1387247789356277813),(38,1153027620029702297),(39,1049447025274388617),(41,104465886896230),(42,90673421170501635002310673),(45,89071180521617),(49,4612172464368526991396),(51,869298094726267024),(52,1139541010738053164),(53,222654191878160),(56,97318323159199),(59,1441187617638162449),(60,4464580475937045798965),(61,115460975886695637946679398),(63,140754468773984),(67,12819243169),(69,4464580475937247125557),(70,38388006873146508687351852),(71,3501383072076922298809804897063937810307973141),(72,9445602263833748250784),(74,15369281580),(76,107598862526197725407911977),(78,136354744041577),(80,38388006895661207014055961),(82,139101174464608),(84,103366241132697),(85,106110925651992),(87,136902150922302),(88,77680605177708426292412569),(93,292768064330965017),(94,119688120717820625445888041),(96,544994935452770340),(98,2576175541247316040298065700388893),(101,9445602261084499345552),(102,940931155360002512639377236023),(103,4649079464410648657936),(105,113945870671116226986876957),(106,58337423097463289532391577),(110,139102986403884),(116,819752449699160209),(117,1878069770264682516),(120,14966800539),(122,38388007003773987893731373),(124,1720444882952609847),(126,6368991071057130144741433542836228),(127,131403183644839),(128,85837127677292604752633868),(129,3416421),(130,9445872482560438042777),(131,120959769190533),(132,140200283398310),(136,96725650673923516201844767),(137,631407757753757774666638204948),(138,71946574880161485753076496610791489560),(139,38388006927212796845662253),(141,4612231011163414421533),(142,4685765761137155219481),(143,90671760977049099163697164),(144,16980484196),(145,3514653),(148,12215083159),(149,103366643761308),(150,14966546529),(154,102266795630643),(155,1441221706257014815),(157,309521885785522502704942096409),(159,140754468831328),(161,792313665255936879660489957424),(162,574473396463384167037719191588),(164,309521583849233512028373819421),(165,1441187618846138397),(166,88521357598816),(167,106113677910112),(170,88521223381088),(171,130881605548692380355829796),(172,2576175541247500696895485374701597),(173,106113677893728),(174,869287647083921553),(175,88520954880096),(176,869295344739164313),(177,106113677795424),(178,37783433332437439970910249),(180,16711688361),(181,7379521880585344901273),(184,869295344739098761),(185,129757741654118),(188,13909408037059317497885),(189,4612231013362907783204),(190,17113743385),(191,17114800224),(195,1387164214258737197),(197,15906717917),(200,20771398479256599329133785817098108932),(201,586853703292456374311735853158),(204,11584965139944509423645),(206,125907571646501),(207,842272647731814553),(214,106114751733918),(215,129757741424773),(216,15369412773),(218,99517144965253),(220,16624242828372074685399044),(221,1031434826929086567),(223,102816485318789),(227,1071982064499105897),(229,71938096822548198619160678),(230,100616656707686),(232,100616522457190),(233,100617059360870),(234,100067035119783),(235,7121285486199130357863),(236,1630311),(238,140204712624224),(239,127558718136482),(240,7121285486199331594393),(243,2535600814590800372274953007112196),(250,8560113501852780265574),(252,8560194570494699405465),(255,61964348116748967380942981),(256,27203635112165480195145744),(262,1638552),(265,1044956623343788168),(267,16711753830),(271,855786745417277594),(272,4612231010613926993965),(273,855786745148776602),(274,7416460412975978848358),(275,309521886523423810642461958185),(276,4612235524109629186089),(277,141304224751712),(278,4612172460517820334109),(281,4538385488073688784932),(282,71032841357924768882655372),(283,38388007003775090223915053),(285,869295344202227814),(287,13909408037059317538845),(288,106115154362512),(289,16710893632),(290,4612172441275964211226),(291,314468506679575930542038949908),(293,106114550341728),(295,130307496837164),(296,17047224440),(297,1144045712897966267),(298,140754468429997),(300,68915524019091294072545385),(301,1441187618577834029),(303,89464348029142593159110664),(307,104465886912675),(308,563007134804385837),(309,1807988108998335512592),(310,14905257468874591666192),(311,92363339210797),(312,7121285482900595490973),(315,8707800064223880511621),(317,77380587377135107976724633),(318,99516540985494),(319,16711753897),(326,544992733879058464),(327,309515538777264968922904731673),(329,114861087508177387602157604),(332,125356406538277),(333,107599010086637867270250537),(334,128108473401384),(336,24093073512),(337,1062975417752035430),(342,1044961021121634436),(343,141304358510688),(346,141303955857504),(347,8707894637614615404564),(352,1441205211434975261),(353,855784545655709849),(354,16980353120),(355,3481901),(358,139103053258848),(359,76775239019109756154749091),(360,3416373),(364,4464580475937247043625),(366,106115422920857),(368,14832345184),(377,114912724066400),(382,11342651444),(391,1441187618846269481),(392,14832738400),(397,139100906020908),(398,140202699120736),(399,1396148323769245737),(401,1387164214527172653),(402,114912455172192),(403,114912723607648),(404,121510061940832),(406,1153042464845856864),(411,31435871586986662495100969),(412,842268249416818790),(417,869292046204280985),(418,1153060608599924909),(420,12215050385),(423,11806208975237772714001),(424,87971199066245),(428,1153043565162791008),(429,999920077515260000),(430,14020570457040380485757),(438,1153043564357484640),(439,1387164214527172649),(445,15705350341),(446,10201538657),(449,1711436585059000412),(451,1072075721021270115724938166301),(452,70123933149690484916396069),(454,14966571105),(459,1387210952025743396),(461,207266331328604),(462,114912656949345),(464,125357748199465),(465,114912656490593),(469,4021714505177285935108),(470,38388006895661207953637405),(472,1157564758855516257),(473,1157564759123951713),(474,4686036011203081052205),(476,9445723872019474489440),(477,140754468438112),(479,125907571744870),(480,995403830282887304),(481,139101174407264),(482,869278850789572704),(483,869290396399829088),(484,37782916814578032423903268),(485,114912388489360),(490,63477006242906489484341967647020458005),(498,16711688288),(501,125907840114851),(504,1860056471669530677),(505,7748657933325402435994413938548757),(506,15385147564608570368041),(511,139100771754153),(514,125908846657689),(523,15385134056558467366949),(524,544992733207896084),(525,1117020814115668071),(530,1117020815994978407),(531,125352446599271),(532,130857454321766),(539,1067422939064770664),(540,3800475185030400983044),(541,262470491963639807555462742032),(543,130855172620390),(546,131407344418919),(547,128108474212454),(555,106115020202148),(558,4612140932570844381229),(560,13208364209366676987945),(563,128106528039079),(564,9335110950025614958756),(565,136904835407974),(566,2398355981899552628777),(570,136904835899494),(574,125357748330601),(576,140203773485158),(577,140203772993638),(578,125907571605606),(580,869295343665283174),(581,140754200109158),(582,1153061705292832870),(583,125355600715879),(585,139103590490214),(587,130853226463334),(588,70124818805112594830000230),(589,11806353092075116109849),(590,104465886945382),(592,1031424931324297318),(594,1860053723763269682),(596,1031433178601300070),(603,13134563722822712401961),(604,208915598762029),(607,1071984266005733478),(608,8560158545546373832840),(614,8707705475438841536675),(618,138554371768492),(644,139104932921537),(663,9335174027361385980077),(674,17114833145),(675,141304359002208),(676,141304224292990),(677,141304358969440),(678,141303955857534),(682,141304224292960),(686,30224768984008544149979140),(691,218255339962372),(692,103915995889692),(694,1031434828875374728),(695,224852409729028),(698,1387137825308483604),(699,3481897),(701,3547447),(702,869295345141883030),(704,3350797),(705,12148056108),(708,3416379),(709,208922041360492),(710,3547437),(713,824251650810232981),(716,1058441031329284259),(718,58035339221018021035573392),(719,127558718398628),(720,208915733127276),(722,13134626775416653520932),(724,1396149973036736550),(727,544992186539212836),(733,99517413482653),(734,3547433),(737,3350827),(738,3416365),(739,3383611),(740,1044945627757355141),(741,1396149973036736534),(742,3088693),(743,1441221704109383721),(745,1153047413453594748),(746,125352715067437),(749,3547445),(752,3449143),(753,139101174407321),(757,1783634368037486621),(762,21542936680),(763,62870636635070970534658181),(765,3252549),(766,169883070341228),(768,217710416576588),(770,15369412761),(771,224307486343244),(773,125907571646628),(774,104465886945443),(776,4612235514213554298921),(777,13423018105),(780,824254399589310608),(783,3383655),(786,13134568228071808999492),(787,855787295844180131),(788,125907571679401),(791,208915598639163),(796,7121285486199130292377),(799,95119098552452),(801,23958855784),(803,107605761626497342771732516),(804,97318390276254),(806,3416445),(807,208922041376893),(809,1788098380413870109),(812,125352446599209),(816,140754468429981),(817,10604470301),(819,125908846977172),(820,9445602264932320223377),(821,93697912953314442981335090),(822,16711983305),(830,1711436584656273453),(836,1139540462862295213),(838,15906676909),(843,16980353052),(846,1031426580322664492),(849,109959283810345),(862,1026932878649893001),(866,4612172442925231693872),(867,1245281),(878,1387141124380270633),(879,12214247475),(881,544992733878943776),(886,12483518615),(895,127558718169252),(896,1139536614571483293),(907,12148088980),(908,11476967556),(909,106114550341785),(911,25569468520),(912,563017031751663720),(913,208915598770235),(914,3449141),(918,3547457),(919,169328482099220),(920,169328750534692),(921,3481957),(922,71334187369106840803901597),(927,3383607),(931,12148121765),(933,169335864123445),(934,11363649243207575085076),(936,169328750534676),(937,3121461),(938,1387164214258737193),(941,1387164214124494893),(942,1387137825644060713),(943,27918278760),(945,1711437685778587693),(948,11364257326475860418610),(949,227057339220018),(951,12148048025),(952,125906229469337),(956,16980484325),(957,139104060145821),(958,3449209),(959,12617949353),(960,3383679),(963,12148088985),(964,4612172457769041264672),(966,170978420703280),(968,3911115109377417396240),(972,1139536614571597997),(974,71334187369105191335133341),(975,120959433875609),(976,140754468577477),(977,129757943210185),(978,139101174407337),(979,3449189),(982,106113677860960),(983,846776247359135892),(984,97318120980524),(985,1139510223138218132),(987,1044931881915932808),(991,12617949337),(992,106114751766686),(994,140200686117008),(998,169328482099236),(999,1396146124611698710),(1005,905319193217540233),(1009,1720444885033271358),(1010,125907236135076),(1012,1387138925357015081),(1013,106115691372688),(1014,9445602263832204599433),(1017,257507548283359593711190442004),(1019,208915733127260),(1024,905316444572688532),(1027,1441187619047579689),(1033,206716307021865),(1035,16711123008),(1037,1031434828875374745),(1041,13134568225872584024105),(1046,1783461189653897245),(1048,141304223744096),(1049,11806488200064876781609),(1050,1441205211435089949),(1052,15975452360722832760861),(1054,169882935853115),(1058,544992733073653780),(1059,11437553318590417379350),(1061,1441205211435032607),(1063,15369347237),(1065,10872889493),(1068,139104060022941),(1070,1441205211434917905),(1072,230901804417072),(1073,17114800321),(1076,114859316620744658996461597),(1080,208915598630941),(1081,208915598680155),(1082,13154549853),(1083,106113409425558),(1084,120959433679001),(1087,1441187617906696224),(1088,206716307038249),(1089,107598382910851808959569961),(1091,107605761608481292780216356),(1092,139102986395821),(1095,824246703410585736),(1097,14020912673430140526628),(1098,572025880273846376),(1101,7121267468501817540761),(1102,208915598762085),(1105,13221798050),(1111,141303955292224),(1115,12148031637),(1118,106115422937254),(1124,16980484140),(1125,1067482317055287450),(1128,940872817863802708718784856080),(1129,1711436584656314445),(1133,1031427680908894356),(1140,2031713),(1144,1638497),(1145,1387164214124453908),(1147,107605761608481292780216365),(1148,837769594772398143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467905,get4 s2467905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8c06c804b0ddd 0x172c1a680b90262 0x1744392873f0be2 0x11b434883e70cde) (w 0xf8c37743a98506 0xf3e0bb860b079b 0xea40c382950df6 0x1a4404582470126)) (q (w 0x91e18c828308da 0x61c14a819d0df5 0x29c1d4419d8506 0x1a041f186ef033a) (w 0xa0c2368691048e 0x91e18c83e70cde 0x1b6416288c90d11 0xf643f180f90e1a))) (q (q (w 0x1cfc3538319108e 0x3e61ef85d10f02 0x41c00484270325 0xb142e9852d0a52) (w 0x11c4025851b1062 0x8e403e826a8327 0x16a405f834b069a 0x17c42e8873f0b96)) (q (w 0x6ec213407d8e4a 0x120c10481ca84d7 0x57c0a680730c92 0x93423d84288397) (w 0x12c14086910492 0x87c09480df0092 0xd2c1a9830b0262 0x4c6238834704ba)))) (q (q (q (w 0x10c02582ad0139 0x3ba10fc47109f6 0x4a406f8155029a 0x19ac0f940ef843e) (w 0xc2c42982230396 0x76c135807d0672 0x4c410f84710506 0x1cfc06686d901de)) (q (w 0x1c9432885f10ba2 0xf8c37780f90e1e 0xf7c27e83e70cde 0xaac35382d10c7a) (w 0x274427859e80fb 0x1c32066c47109f6 0x3e4066819300fa 0xf9c1f1866f0dde))) (q (q (w 0x18f41ef86a709fa 0x2324294407d85a2 0x4bc16d40ef858a 0x37c1078129018e) (w 0x1741d18329074e 0xde4109802b073e 0x5dc0048471020e 0x12c39782950126)) (q (w 0xaac19c83e70cde 0x109c03e86a70506 0x17623e84fb013a 0x172a07cc3df0299) (w 0x3e406c80b90f1a 0x64a06cc25d0c92 0x19741ef86a7000a 0xac42ef85e10b12))))) (q (q (q (q (w 0x12c06c81f3036e 0xc3423886a70506 0x1d4404980010e1a 0x1603e873102ee) (w 0x1406cc3e70cdd 0x27423e805d0db2 0x14a2002c4fb084e 0x954353405d807e)) (q (w 0x974234803281f3 0x5dc18c88310582 0x1cb414182950116 0x1a9c17684fd0c8a) (w 0x1403c86d901f2 0xfc42c403380fa 0x1f435380330d02 0xb5c07686488067))) (q (q (w 0x7fc1d3820f045e 0xe4175800900c2 0x3e60a481e6807f 0xa64185803f0d02) (w 0x24c0bb8181031e 0x1c3439782950116 0x1403c86d90066 0x1a9c14182910df6)) (q (w 0x59c202400580fa 0x14942f583f70ace 0x4a61e780048067 0xc5418b882d070d) (w 0x1a8c27e808b0c8a 0x2f632980bd090a 0x1a0405e81290d21 0x2f60bb800500fa)))) (q (q (q (w 0xfa094c03903bd 0x4a4238808b0616 0x167201fc6a7000a 0x9dc3ce8735010a) (w 0xac11a83a7099e 0x24175837f00c2 0xd1c05e8039007e 0x5dc04980050d4e)) (q (w 0x1e423886fe8057 0x1a9c0bb802b0db2 0x1f43e64005800a 0xac00282968057) (w 0xcb2002c07d0506 0xc941b6402b864a 0xc6c36c403f82be 0x71a03ec75111e6))) (q (q (w 0xe9c23e848106f2 0xdac3d0844b0b4a 0x1bec09f83d70966 0x2f619280728117) (w 0x76437d881b0d21 0x1412382210022 0xfdc08387188023 0x1e8c25985250256)) (q (w 0x86a094c447090a 0x96c0018015040a 0xb1c2f883730b86 0x1c941e485fb0c0e) (w 0x6342f584030bae 0x1bec2ea845d0eb6 0x4400086d90252 0x85418482830716)))))) (q (q (q (q (q (w 0x21c41a3851b0522 0x600284b90d02 0x176c0ce87e90d21 0x600280010caa) (w 0x194c07d811f1059 0x201c43f81830aea 0x176c396869104de 0x3ec1a940038b1a)) (q (w 0x5dc12e88f3043a 0x7d40fb86fb0baa 0x9ac02581cd0942 0x16342ed872d0006) (w 0x1df427e84710caa 0x68431f40118ca2 0x11c4135804b03ea 0x4435380cd01f7))) (q (q (w 0x1a04328877d09fa 0x13f2008c0010d9a 0x13ec37d809d047e 0x213c24240cd8d22) (w 0x224c4298874823f 0x12cc22a81770336 0x19142ed86530bd6 0x3341bb811f1102)) (q (w 0x47e00886810d22 0x21a40c7818101f1 0x3e627e86450bb6 0x3ec07c86290df5) (w 0x1b3434086a7023e 0x128207cc0110002 0x47e025881b03b2 0x1c3c0e681090db1)))) (q (q (q (w 0x17543b182210e46 0x22084c11f0df6 0xfdc19d810700a6 0x168429286d90e1e) (w 0x11c422784b30e46 0x19141bb84fd1102 0x4243488003019a 0x4366801101f2)) (q (w 0x190c04c40018d02 0x1bec27d8691013a 0x21e4333836b1002 0x41708155014e) (w 0xfbc3774001879a 0x600080d88023 0x42029c1970c15 0x1f9435340998c16))) (q (q (w 0x61ef8000819b 0x1bba07cc84f08a9 0x1574398410987d2 0x27c04b85db1072) (w 0x11c427e88450c8a 0x240b3819b08a2 0xa1408e866f005a 0x4fc34086d91062)) (q (w 0x10f412787010f32 0x438683df058a 0xfcc418411d8d4e 0x1cc43a888c9027e) (w 0x438683df050a 0x176c31d87810b8e 0x222436c41298c8a 0x1c3416284fd0252))))) (q (q (q (q (w 0x4a61ef86a70002 0x4a404e80fb08f9 0x1436686a709f6 0x18f2002c0d9023a) (w 0x10a207dc64502ae 0x13f4238809d039a 0xf7c16284fb01f6 0x63406080010e1a)) (q (w 0x1de40ee8253000a 0xbbc3bd84b30242 0x4761ef80010e1a 0x20c408e82470d99) (w 0x1c3400283df0cc2 0xbcc26b411d8002 0x12fc1e984ab073e 0x41c025808b0012))) (q (q (w 0x91c337870f1062 0x61c2eb873307ce 0x27423880c1042a 0x3ec27e847d09f6) (w 0xb1400284b3031a 0x10f4000870d07be 0x4a625584968117 0xe7c022804b016d)) (q (w 0x135c179837507ae 0x22c36681cd0252 0x13f4238809d08fa 0x10f40c680c101f6) (w 0xf7c162829109f6 0x43868005042a 0x1c3409084b3023a 0x47c37d408b8002)))) (q (q (q (w 0x1f62ed800300fa 0x1c9412e830b10c1 0x109c4798259093a 0x1427d86fb013a) (w 0x13f423887a3016f 0x1bbc337807d0c8a 0x1a0400283e307ce 0xb140458531023a)) (q (w 0x1b34000870d07be 0x21c070407d8db2 0x21e0258259093a 0x1bbc333809d084e) (w 0xb1427d84fd07c6 0x306000870d07be 0x23dc2d7808708f9 0x21e00286fb031a))) (q (q (w 0x21c01682cf0011 0x18f42ed80030206 0x19bc1b580c10c8a 0x1f4049809b07ae) (w 0x4743408005068e 0x4fc2a382c50a62 0x438683df0116 0x20c412386d90d9a)) (q (w 0xf7c36c808b027e 0xe00280010e1a 0x7c40e08197084d 0x8e4035825d0b62) (w 0x52c1a5834f036e 0x1c9439f85f10562 0x1d4434081670ba2 0x11c404980a710a6))))))) (q (q (q (q (q (q (w 0xc34236869100f2 0x1e60018285000a 0x91c1d4883100b9 0x1c341ef82c500f2) (w 0xc18680050002 0x17405d866e80bb 0xada02ec003061a 0x10f433381210126)) (q (w 0x24c05b4079858a 0xb4431e84fd0182 0x1403c86fb0646 0x19bc02e86cd0006) (w 0x438683df07ce 0xb8c0524001879a 0xf2c04280e08007 0x11c065400587ae))) (q (q (w 0x1c2a02ec1ef01aa 0x894377807987c6 0x122203ec49908d6 0x155203ec07d008e) (w 0x22e386808787be 0x296058817103dd 0x1c6c0ae861901b5 0x2c40e288528163)) (q (w 0x352052c0a50392 0x19a403940b18686 0x10406b80c30572 0x7240e288530012) (w 0xb0a020c0a50162 0x24402e81ad06aa 0x10602080a50162 0xaea02ec04b01bd)))) (q (q (q (w 0x1040f580470fd6 0x11c2c980d6808f 0x1092023c57d0e36 0x2ba048c009032e) (w 0x9c004860d0616 0x1eda052c0e10082 0x1f405280090122 0x11c06181ad0716)) (q (w 0x58402080e1004e 0x1c6c06b404782e2 0x9fc37740918afa 0x1092023c0470e16) (w 0x29603e804709f6 0x292057c041032e 0x10405780090352 0x2be3d680e0814b))) (q (q (w 0xcb41ad82af0841 0x2c63d6888f0782 0x2c405bc3df008d 0xc9412040b1871e) (w 0x2dc03e81d90732 0x1040f680a50162 0x240d687b6814b 0x130438d85c9111e)) (q (w 0x1eda058c07d03b2 0x2de020816f1136 0x1bac37982370115 0x22e1f186b10d42) (w 0xe941c684450a85 0xae4334808b073a 0x6b403981f70bee 0x68404880af0186))))) (q (q (q (q (w 0x6940d480270046 0x10403e80b10012 0x2dc260871b008e 0x1bba011c171014a) (w 0x38c3c8402788f2 0x49c06d404181ce 0x11e06180ad057e 0xd9a03ec385087d)) (q (w 0xd9a045c1630aaa 0x22e2aa808b078e 0x246157824b06cd 0x14aa052c28b01f9) (w 0xf4406e40b19192 0xa2400c83aa816f 0xa544438647050e 0x18f42ed81030033))) (q (q (w 0x49403940bb8c8a 0x1fac210803e8183 0x1eb41b18331065e 0x3c00b81e4807f) (w 0x14342878600801f 0x32e04b8190802f 0x13f206ac0050659 0x12bc21f40d78176)) (q (w 0x37618b82b281b7 0xa52071c4a70949 0x191431e85db082e 0x39e28584fd112a) (w 0x5dc25985fd0529 0x3ba07dc4850f46 0xc7405e40ef8aaa 0x2f61258359065a)))) (q (q (q (w 0x5d207ec34304f5 0xe1420d81d101b6 0xdec1bb837f0012 0x36e0d8845108aa) (w 0x6b208ec2e90775 0x47e1b18369066a 0x15ba090c2f90d4d 0xd82092c60702ce)) (q (w 0x47c38d833304e6 0x49e18e81ac823f 0x1e42094c2df0d4d 0xabc1b3412b913a) (w 0x49c29f412f8f5a 0xa9a048c2af0122 0x49e353874707a2 0x199a098c83d0e61))) (q (q (w 0x66c35341498316 0x53614183ac8297 0x162432d80350a69 0x142c14182cb048a) (w 0x68c0fc40358642 0x6c1c24157892a 0xff4047401b8952 0x586193832c811f)) (q (w 0xf520b1c2ff0d4d 0x59e39f85c70f02 0x5be23d82a108c1 0xea0b8c06b04d9) (w 0x15ec2de874d001e 0x11840c486210bb6 0x1a3407c400f837a 0x1f3c1ed84648077)))))) (q (q (q (q (q (w 0x1d742e8873f0c3e 0xa0c1bb803b0d4e 0xf8c00786fb0dde 0x11ec06c80c9037a) (w 0x3e60b786fa801f 0x3e406c86050d71 0xbc4054400f801e 0x11cc0bc84fc8153)) (q (w 0x6040c780ca81f3 0xe0c075852510e2 0x1934110840101f2 0x32e23984fd0c7a) (w 0x1a9a075c0fd0209 0x8440ba40f98412 0xf742a540fd8386 0x94413f86ef0a06))) (q (q (w 0x23a4082c16909f6 0x54c400810882d3 0x41438580010dca 0x5be38b86b88213) (w 0x20041e641098212 0x414385810902aa 0x1bbc08280788213 0x426053810880f3)) (q (w 0x1ae40aac0010dc9 0x1c2c08480d882f3 0xf9c3854109820a 0x417e4181820a) (w 0x61e082870b0dca 0x61c0c5c1810cdd 0xc741628358830f 0x1eb413a81ad060e)))) (q (q (q (w 0x4ba08fc2af023e 0x44e148811f0226 0x3405c805d0799 0x19bc3d681130e1e) (w 0xa5c2e8873f0302 0x1b64084828b030e 0x35202ec1050e16 0x3563d682c50aaa)) (q (w 0x2341fd80f70069 0xd9c3e2870f018a 0x1fb4183821504ea 0x1c2c14886d903b6) (w 0x1c341e2815d020a 0x1eb440080af01aa 0x424340809b0cde 0xd60c3805d0126))) (q (q (w 0x193416580f70fed 0xc8400685df0b12 0x144401a82af0e1e 0x200405c80d50e1a) (w 0x26c33787ad078a 0x424340805d0126 0x3636c828b030e 0x3d437d81a70131)) (q (w 0xabc38787870cde 0x1e9438681050e16 0x1dfc17886a70db2 0xd60c3800d0d72) (w 0x1c2c056860b0c25 0x3435c81a7020a 0x2e00686b90016 0xe9a02ec00d02dd))))) (q (q (q (q (w 0x7c41ca804f077a 0x70c07e806503de 0x42405e806f04e6 0x3d4387807907a2) (w 0x2d445b80ad053e 0x2c37d84d500ba 0x1c3417886a7006a 0x3435c87a50efe)) (q (w 0x61c36c81050e16 0x1b34011818a8017 0x1c2c1ef81870016 0x9ac013400b820a) (w 0x1ae2006c1050e16 0x1334353402787fe 0x174439f87ce806b 0x100c21c876a809f))) (q (q (w 0x27c32688710fee 0x106431d863d012e 0x424340850b09fa 0x1b9401186cd0506) (w 0x19bc082870b0002 0x206c377405d8302 0x19bc37d81d907c6 0x196082870b0302)) (q (w 0x12f406587b1025d 0x174387832b00ca 0x2c084868103b6 0x41438580010dca) (w 0x19bc00681810cde 0x67c00540658302 0x1a9c3b885d480df 0x19bc03286b900de)))) (q (q (q (w 0xe6c27e40658302 0x604056866e80df 0x19ba03cc195054e 0x22046c181036a) (w 0x1c3a03cc08d00f2 0x32c02e808d855e 0x1a040ed86fb084e 0x1ae400086e50212)) (q (w 0x176082870b00f2 0x27c31e864d0065 0x11e420c84fd012e 0x13402e81570dde) (w 0x19400586a70f62 0x8c36681090d02 0x1e435c80010dca 0x60433781050e16))) (q (q (w 0xcc06984fc8067 0x1b3403281090d02 0x1ae400086e50046 0x19bc082870b00f2) (w 0x604337800d0302 0x1c2c04380ea801b 0x4372800b020a 0x19bc019c1050e16)) (q (w 0x9c006870d0302 0x36005800d0e1a 0x1bec2ed829d0ed1 0x1c8407386450966) (w 0x1c2c00681db09fa 0x2ba013c50b020a 0x12c1d6833910a6 0x175423e84410d4e)))))))) (q (q (q (q (q (q (q (w 0x2c08486810df6 0x8c3668283001a 0x41438580010dca 0x17607d83cc809b) (w 0x9c238800d009a 0x1b9401186cd0506 0x136082870b0002 0x414385800d00b9)) (q (w 0xe2202ec02708e2 0x437d847d0096 0x17423881050e16 0x168432a85db052a) (w 0x1b341418027009a 0x1c2c00086e50046 0x242011c70f020a 0xcac0b482af091a))) (q (q (w 0x1b94019870d0046 0x2c082870b0002 0x62c005c2fd001a 0x8e17886a6801b) (w 0x1a9a013c2eb0d4d 0x9e4353403385ee 0x1360d586a68097 0xc1a02ec2e50d4d)) (q (w 0x8541824065842a 0x21e11886a680f3 0x6ca048c4d10d4d 0xc0c3534099842a) (w 0x2f610586a68173 0x1a9a030c0610d4d 0x81c35340c5841e 0x17e02f86a68197)))) (q (q (q (w 0x1a9a069c7b30d4d 0x18e435340d58a5e 0x3ae13886a681cf 0x1a9a07ac7c10d4d) (w 0xfac35340f788ae 0x3f631386a681f7 0x1a9a082c5bb0d4d 0xe435341098d1a)) (q (w 0x44e34486a68073 0x1a9a07fc21501fd 0x1664353411f8f5e 0x55e0eb86a6825f) (w 0x1a9a0aec3450d4d 0xf435341698546 0x5be0df86a6807b 0x1a9a038c21500e1))) (q (q (w 0xec3534181835e 0x2a605486a68077 0x94201bc0371145 0x220c3c4fb056a) (w 0x140a0b7c16f007a 0x220c3c17f030e 0x47e08f82a9009a 0xaa20b7c05d02dd)) (q (w 0x2445b804d0ad2 0x1a02082c681020a 0x1b1c0c3418b8802 0x1dbc01b83d6830f) (w 0xde0938187015a 0x13605a804d0551 0x58c02680d30011 0x2d60b180b7009b))))) (q (q (q (q (w 0x37205bc00d0d21 0x13c14a40d3817e 0x18bc0478730809f 0x23e14287230a22) (w 0x12f423f818502f5 0x3360a580cc81bb 0x47a093c23b01cd 0xd445b405d80ba)) (q (w 0x19c0258086806b 0x1b62025c129017a 0x2b4026406786de 0x21e0ad8680809b) (w 0x5d2059c0b30d01 0x1a0205ec1cf0196 0x152405840cb85c2 0x198434040b18242))) (q (q (w 0xe601c868082b7 0x1a02019c0330d01 0x10041eb8163814e 0x784376417587ee) (w 0x20c04080c70216 0x14141c9805100da 0x54c43b80e10042 0x5d40c58021814e)) (q (w 0x841eb405187ee 0x19b44784021814e 0x3aa040c6fb00db 0x104c1af83a7018a) (w 0x4a434081530042 0x624141845d029a 0x1ae2010c0b700a2 0x1c3c005802105ba)))) (q (q (q (w 0x840ab86cc8043 0x1c3c16e86b9022e 0x10d405b84770016 0xfc435c4021842e) (w 0x5943fb80370c96 0x85c21a80210db2 0x2dc055830b11e2 0x32400580510102)) (q (w 0xecc387850b09f6 0x90a005c5030a36 0x1c3c00584fb003a 0x13ec00e88168017) (w 0x1b92005c00b0e1e 0x8ac2454021803a 0x20600e86e680a3 0xb2416581fd0081))) (q (q (w 0x29e13388a28083 0xaf415f81d30181 0x3061a884888157 0x80203dc07b0011) (w 0x15e10e821900ae 0x1212062c1d50961 0x15402b40eb812a 0x42e21d814280af)) (q (w 0x126024815f01c1 0x2a087c10f0d01 0xd1c0bc411790c6 0x53617386808287) (w 0x1b8a013c0270d01 0x42a0a9c47b04c6 0x1c3a085c8d310e6 0x19bc0abc01d02fa)))))) (q (q (q (q (q (w 0xf9c00e415f81b2 0x5ee0bf870e82cb 0x42a000c00102ad 0x1c2a085c89d1096) (w 0xb841eb415782f6 0x4337417d8d02 0x13ec012817a830f 0x1c2a012c06d0002)) (q (w 0x3414c4037806e 0x276006809c80db 0x2a0bdc5450015 0x52c05e400b82fe) (w 0x5fe23f80b6817b 0x72025c14b0095 0xcec387415982b2 0x63e198870e8317))) (q (q (w 0x1c3a0c8c32b0e1d 0xd0438741938906 0x65e199870e832b 0x1c3a0cdc3350e1d) (w 0xcf4387419d867e 0x686240870e833f 0x1c3a0d1c31d0e1d 0x14f438741a58a82)) (q (w 0x6a629f870e834f 0x10820d5c5430e1d 0x14cc27741ad8a66 0x6ce29983b0835f) (w 0x1a02076c0ed0d01 0xc0434041b585f6 0x5460a88680837f 0x1a02051c0a30d01)))) (q (q (q (w 0x17c340406180c2 0x51e0a3868080bf 0x1a020e0c2cd0d01 0x43434040b98172) (w 0x1960798064821b 0x1f203cc0f300f1 0x28c070407d8342 0x1a5c29640438086)) (q (w 0x1a603481128147 0x5f2079c12d0355 0x62c0d3411382c6 0x5f633182da825b) (w 0xbe0c4802f1105 0x6a20d5c18f034d 0x65c03941c3831e 0xdc402041978336))) (q (q (w 0x272020c321014a 0x15a408f409d89f6 0x20cc2fa801c814b 0xba405b86590db2) (w 0x2b4152804d003a 0x1a5c0d9852c809b 0x1340b2866e823f 0x13600e81430e1a)) (q (w 0xd9a07cc0f905a5 0x204a0a1c18f011a 0x10fa0b2c0670b9a 0x1ca062c1a1018a) (w 0x3b416a405f80be 0x18400440ed804e 0x3e60cf80f880c3 0x99a076c19d01d9))))) (q (q (q (q (w 0x38404c87db032a 0x65405540438086 0xaf204cc15100e6 0x12403940ab81fe) (w 0xa9c053879e8093 0x7ec0be40a7815a 0x38632a858d0432 0x1cc07fc193034d)) (q (w 0x64e0d083a682fb 0x6a41b281a301e9 0x43c01e8060833b 0xd8c0cd80f4807b) (w 0x3e4039406186d2 0x1cc01380f8833f 0x31a0a3c151028e 0x153428141518346))) (q (q (w 0x1cb408a83528367 0x716005870a822b 0x3b407c805f021d 0x714082817880bf) (w 0x187432a829281f3 0x43e0c28263022a 0x1b9407c817f016e 0x32606486fb038a)) (q (w 0x70407cc1bf0a59 0x2c38881159062 0x144385400b8d72 0x14624783a10e1a) (w 0x12cc36c8285005d 0x1c34418813f02b6 0x1bec028811306d6 0x2e05b80c90016)))) (q (q (q (w 0x5e2064c0c90e19 0x32441881c101f2 0x61c35c400b8016 0x3e637281050193) (w 0x3e20adc1050d71 0x3440f4400b8016 0xfd42f785b710fe 0x98c23f8185021e)) (q (w 0x5e408a870c81a3 0x1bec005815701a2 0xb6a005c0b70dca 0x2ae096818b0156) (w 0x1260ca80490701 0x1cfc2c680d300ad 0xa2c13186150c3a 0x2ae33180aa80af))) (q (q (w 0x55a068c23f0d55 0x12ec03740d382f2 0xfd43af406f8806 0x34c05682a70b06) (w 0x34e37d815708fe 0x1c3207cc1790389 0x171c0cc410f81a6 0x614225861500ae)) (q (w 0x23241b5830d0516 0x4fc3cf86d90966 0x43c41882c5023a 0x1b940e280f908fe) (w 0x122005c6fb0016 0x11c15380a70052 0x4fc366879f076e 0x2c3868831058a))))))) (q (q (q (q (q (q (w 0x2e06980f9015a 0x2c014c0d902ad 0x1892005c00d016e 0x3b40cf4049896a) (w 0xdc35c4027804e 0xcc046806080af 0x140a053c00b010e 0x1af2069c00b011a)) (q (w 0xcb405783af0722 0x32c04381630226 0x34e069870a810f 0x3b63d6834904f9) (w 0xd8c03280710155 0x2343d6818f06ce 0x2ae19283b880cb 0x97c10180130091))) (q (q (w 0x1ac0dc81710b82 0xc7c072811902da 0xb2c16485a90b96 0x1cfc2e385770e66) (w 0x1b642e885d70a22 0x1d435c828300ce 0xd1c1858191032e 0x3c0c9404988fe)) (q (w 0x6941ac84dd0622 0xd94094816480d7 0x1d602486b9011a 0x34c03a87ad0cdd) (w 0x1d637d80a70016 0x3d40a781a300d5 0x23437d804900ea 0x2dc06980a70016)))) (q (q (q (w 0x2343d680608093 0x2c024866f0046 0x1260d081a68047 0x1ae2011c0230e19) (w 0x65c13482ab01da 0x1bec069847f0016 0x9a2030c0230cde 0x54413e407588fe)) (q (w 0xaac04686b900d6 0x1bec03a800b0f5a 0x8c030866f01a6 0x1b32011c70d016e) (w 0x3d41b34061831e 0x1ae3d6808d0346 0x23403581c30d99 0x8c337800b00c2))) (q (q (w 0x8c030800a80d7 0x2c046808680c3 0x20c05680ae80eb 0xafc12480c300e6) (w 0x1b340328367057a 0x8c046806100ea 0x19bc00587ad00d6 0x8e00680d307ce)) (q (w 0xeea015c02b0021 0x186011800b011a 0x37a035c2c50045 0xb1419680c7010a) (w 0x34c1f3866f011a 0x63c0cd819706ae 0x1d6011800b00c2 0x3a4039824d034d))))) (q (q (q (q (w 0x19bc3d6836700e2 0x8c03a80610242 0x34c1f3800b011a 0x224162832c80e3) (w 0x1eb40a1824d00e6 0x20e0e181a30356 0x1443f94085811a 0x22c12e85030d26)) (q (w 0x26c15e81b704ae 0x63414280850cde 0x1b64090851b0d72 0x18417182f5036a) (w 0x1c40d580750df6 0x146005808d0046 0x234011808300e1 0xac03940238016))) (q (q (w 0xaf412b806b0496 0x68c02880230cde 0x1d403881c30356 0x2e006800b011a) (w 0x1944011c85d0215 0x1b343aa87250be2 0x1d5435c402b8d72 0x51c02d802680a3)) (q (w 0x4043c840278072 0x20d4130801300b2 0x17c40f181e510ba 0xc42c081230aee) (w 0x181c2ec85d70e4a 0x9a443988690a42 0x62403184bb096a 0x62009c13d0802)))) (q (q (q (w 0x19442ed87a707ba 0x9a401380130caa 0x141415e8471036e 0x2c385818b0312) (w 0xc3c09540138df6 0x17c4328811110ba 0x1c941fe83f90b8e 0x14441b781310ba2)) (q (w 0x62400986d9050a 0xf7c00586fb0d72 0x1bec01580c90016 0x1efa009c6e50016) (w 0x98c25e822d029a 0x1b6436286cc8033 0xdc13184bd0032 0x191439680228033))) (q (q (w 0x18bc23f86c109fa 0x2b406e80a48047 0x1c7c01140278df6 0x3740b780270802) (w 0x2c37d801908fe 0x6633780130dca 0x53420080e10cf9 0x8e25e82630316)) (q (w 0x184404c804311e1 0x8c36c80790a22 0x11c00586fb006e 0xa9c0bb86e5054a) (w 0xf7c0098019015a 0x2dc386866f0016 0x66000815a8027 0xa6c2fd801506e5)))))) (q (q (q (q (q (w 0x17140818017043a 0x13cc3c485ef07fa 0x61425e849b051e 0x1bec00c813b04c6) (w 0x4c372800b0282 0x2c1f68056802b 0x12f411640018002 0x1b9400a800104c6)) (q (w 0x1c34009800b0df6 0x51c02f4001816e 0x40bd870a8027 0x1b94005815f07be) (w 0x4e0b180128003 0x1c2a000c00d0001 0x9a43864015822e 0x660d9870a802f))) (q (q (w 0x400c83df0015 0x1bec06e80b68003 0x662c180f68017 0x6d438588af0145) (w 0x400e86e50e1a 0x5c23885048047 0x8c38586fb0a36 0x205c38540178d72)) (q (w 0x1b92011c001003a 0x2841f24027822e 0x8c38580270cde 0x1b9435c818d002e) (w 0x5e00086fb003a 0x8e000804d0dc9 0x1c340da8697000d 0x19142ed86dd0046)))) (q (q (q (w 0x1bec000804d1026 0x89a003c017016e 0x8e28580b708fe 0x400b86fb000e) (w 0xfa406b40078d72 0x1bec0c68017013a 0x15402040278d72 0x12cc36c8233005e)) (q (w 0x634000813f0006 0x171c14180270aaa 0x1ccc25b82c70ba2 0x1c36687e90bae) (w 0x5c04e80b70df6 0x2ac41184888007 0x1ccc09f82c50966 0xfc17180670bae))) (q (q (w 0xd62003c555016e 0x1c162816b035a 0x3438685550006 0x13437287ad0df6) (w 0x401180270002 0x5a001c6fb002e 0xe35c800301b2 0x400e80150dc9)) (q (w 0x178c00140078d8e 0x402686e50e1a 0x1bea006c00706fa 0x2740068001076a) (w 0xf0c3864007800e 0x36000804d0dca 0x1c2a001c0070006 0x74372801787ca))))) (q (q (q (q (w 0xc00580070002 0xc077870c8007 0x184c1c580ba800f 0x1bec23f818909fa) (w 0xc082400b816e 0x2e00586b8803b 0x6200ec01d0d71 0x2e00b800b0006)) (q (w 0x191406885db00a1 0xc00580a909fa 0x1c05b86fb08fe 0x39c0b286b8800f) (w 0x2a43d680b70df6 0x1c2c00380030016 0x1cc2003c00b022e 0x176c00e86d900da))) (q (q (w 0x1bec23f84fd0c8a 0x58c01e80a9016e 0xcc00587ad0196 0x45c3858003000e) (w 0x1a40b240078016 0x3435786fb0006 0x402686e9058a 0xa32005c0b7000e)) (q (w 0x43c881590266 0x1dc43886fb08fe 0x12d4396864d0b9e 0x225403786450c7a) (w 0x1bec23f86e509fa 0x2c05b80070002 0x41400381788017 0x1c010800b0006)))) (q (q (q (w 0x5433740078002 0x361ef80068017 0xf84003400b8016 0x134374400b8016) (w 0x2c37240158002 0x7605c811e802f 0x173c42e813711a1 0x193400380010df6)) (q (w 0x13f4322863d0e5a 0x5437d80b708fe 0x13ec00e80170016 0x2c00380030002) (w 0x2e000800b0042 0x35200ac00d0e15 0x8400180910822 0x5741d38001001a))) (q (q (w 0x28438640178aa6 0x2dc0c4800b000e 0x401080190d72 0x19bc37d800d0006) (w 0x340108015022e 0x8400a80170002 0x600680030002 0x4240b4400381d6)) (q (w 0x6040258008800f 0x41df80108017 0x2006c70b0d72 0x141ad4007800e) (w 0x32c086803d01e2 0x163d681630066 0x2005c00b0001 0x119c03e4011812a))))))))) (q (q (q (q (q (q (w 0x1154228837b018a 0x181400040158002 0x1ae4006866f002f 0x661df8000801b) (w 0x422a80c506f5 0x4bc0d7843e803b 0x9e0b580f48047 0x2015c1b10001)) (q (w 0xddc000402f8922 0xce22a80008063 0x201bc37f0001 0x114c00040398996) (w 0xfe2628000807b 0x2020c7790001 0x3ec00040438d3a 0x12e2498000808f))) (q (q (w 0x2026c37b0001 0xb400040518ada 0x7e00f8000805b 0x202ac1450001) (w 0x334000405788ea 0x16e333800080b3 0x202fc4850001 0x6ec0004061888e)) (q (w 0x19e06d800080c7 0x2034c1730001 0xd74000405380a6 0x1b60a4800080d7) (w 0x2037c14b0001 0x424000403b8076 0x1d60c0800080e3 0x203bc0bd0001)))) (q (q (q (w 0x236c000401b8036 0x96012800080f3 0xe9a000c07f0001 0x15c282407d825e) (w 0x10da006c00d00af 0xce01e803308e2 0xf6385805f0c25 0x168425980690c25)) (q (w 0x1b7c14a87250ca2 0x3401e81770e16 0x1a8c05b403d8e1a 0x2424f812480ff) (w 0x1fdc438804d0806 0x18f404f80970c9a 0xdc03f84fd0832 0x1602f80050066))) (q (q (w 0x19142ed87e9016d 0x1403f803389fa 0x1ac03f400580be 0x1f3423887250ca2) (w 0x140bb80110066 0x1b3401e800d07be 0x82002c70d0e16 0x14148801182f2)) (q (w 0x5540064005801a 0x1b9401286b88067 0xde06c870a804b 0x8a01ec74b0085) (w 0x8e004807703a2 0x11c0e8806f00f9 0x11e03a80088087 0x106020801b00cd))))) (q (q (q (q (w 0x1c403a80430011 0x68407988ca8087 0x2dc3f486cc80cf 0xda037c5db00d7) (w 0xf4011407780ae 0x3427e86450bb6 0x1fc1c28075024e 0x8e002807700d2)) (q (w 0x225403f80310075 0x1b62011c0230966 0x2436e81d1117a 0x13f432285db016e) (w 0x1eb4060806900fe 0x1e0403d403d80ee 0x168444a864b08e2 0x1eb4060803d0966))) (q (q (w 0x8c285807707be 0x1c2c3868005001a 0x140198080800b 0xfdc2008012800b) (w 0x3f402384b30a4a 0x4e03b81910252 0x211436c811b011d 0x171c4398013026a)) (q (w 0x18f432686450bb6 0xc03f84fd0c76 0x4a40ce4013816e 0x52011c08d0322) (w 0x19142ed873102ee 0x1b64001807f09fa 0x4c3d6802300e2 0x140bc8077000e)))) (q (q (q (w 0x1c2c386800d0522 0x154033806c800f 0x18402f817502ee 0x4e03b803100d2) (w 0x1fc27e806f0c89 0x6440068013002b 0xe5a009c007000a 0x12cc0bb85250ea6)) (q (w 0xc4034805f02ea 0x4c006801500ee 0x1c2c019870d000e 0x1cc1888160800f) (w 0x6a407f81a3074e 0x2343d681910092 0x1c2c148817900ee 0x4e0068007000a))) (q (q (w 0xd640cb81a302f9 0x1dc3d6808d0156 0xe5c39286510b16 0x1a402f84b302ee) (w 0x34385870d079a 0x1e00280070026 0x1c009c1550e15 0xc0134007801a)) (q (w 0x192001c0770036 0x1340898003002e 0x2343d6804906ce 0x1403b818f11d2) (w 0x3400980070036 0x1605a86b88007 0x1b62003c8c90015 0xe5c42286cd02ce)))))) (q (q (q (q (q (w 0x13f431d86450bb6 0x1a403f8007026a 0x1c2c00280b11192 0x2d40bc40058006) (w 0x10c00180050e16 0x1e2aa8000800b 0x5e4005c00307be 0x2dc47c82d8801b)) (q (w 0x2403c86e505d2 0xb403f800d015a 0x1dc1ef82c50096 0x1600580050006) (w 0x72005c03f0189 0x2c1d3802b0072 0x641c280770f0e 0x160028003001a))) (q (q (w 0x5e2005c0410005 0x2c1ef80010aaa 0x15c3858003000a 0x32c059805a8003) (w 0x58c065805a8007 0x22002c8e9006e 0x7c0288053008a 0x4002800b83b2)) (q (w 0x4e15a8506801b 0x1600281170019 0x24049857500b1 0x26018810700b6) (w 0x45c474800b0001 0x193c004400b91d2 0x191431e85db0c9a 0x1ae405b847b09fa)))) (q (q (q (w 0x2601b870b0002 0x8f405f80e3019d 0x6f42e8804f04ca 0x1ac0078283066e) (w 0x11ec03281830d9a 0x435c80b70076 0x14005803100c6 0xdc004870b0002)) (q (w 0x163868037002e 0x2c002802f0025 0x1e4748007000b 0x1c002802f0a11) (w 0xf32003c20d000b 0x1a002c70b000a 0x82002c005022e 0x42003c0050c26))) (q (q (w 0x2e0828009800a 0x1a006c0050dc9 0x2dc0a981410006 0x19bc0058021001a) (w 0xe00280010012 0xc4c36c803500b9 0x8a4146825d0966 0x2dc285847b0dc6)) (q (w 0x1405a80210e1a 0x3409c80090002 0x2da003c0030cde 0x3409c800102a6) (w 0x843378003000e 0x140bc4001800a 0x1b1c00080288007 0xe001870a8003))))) (w 0x1400080170049 0x80170006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h64 h73 h92 h105 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u43 := (R (R (R Z4143 u56 56) u107 107) u120 120)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2467905 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1032,Z2345,Z3665⟩,⟨(R u71 Z361 71),(R Z1233 u120 120),Z2663,(R (R Z3976 u56 56) u120 120)⟩,⟨(R Z676 u30 30),Z1545,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4157⟩,⟨Z873,(R Z1761 u97 97),Z3380,Z873⟩⟩,⟨⟨(R u65 Z65 65),Z1106,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3792⟩,⟨(R Z462 u42 42),(R (R Z1335 u89 89) u92 92),(R u37 Z2703 37),Z4005⟩,⟨(R u7 Z723 7),Z1566,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u7 Z723 7)⟩,⟨Z902,(R u37 Z1885 37),Z3454,Z902⟩⟩,⟨⟨Z181,(R u7 Z1143 7),Z2554,Z3861⟩,⟨(R Z514 u3 3),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2774 u56 56),Z4034⟩,⟨Z777,Z1597,(R Z3262 u123 123),Z777⟩,⟨(R Z940 u3 3),(R (R Z2032 u39 39) u56 56),Z3524,(R Z940 u3 3)⟩⟩,⟨⟨Z290,Z1187,(R Z2616 u59 59),Z3939⟩,⟨(R (R Z598 u92 92) u108 108),Z1529,Z2824,Z4073⟩,⟨Z803,(R Z1654 u92 92),Z3319,Z803⟩,⟨Z977,(R u44 (R u43 Z2230 43) 44),Z3575,Z977⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1051,(R u106 Z2366 106),Z3690⟩,⟨(R u71 Z370 71),(R u57 Z1245 57),Z2677,Z3982⟩,⟨Z685,Z1552,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4161⟩,⟨Z879,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3388,Z879⟩⟩,⟨⟨(R u65 Z71 65),Z1115,Z2475,Z3823⟩,⟨Z480,(R (R Z1339 u89 89) u122 122),(R u37 Z2716 37),Z4014⟩,⟨(R u71 Z742 71),Z1582,(R (R Z3205 u122 122) u125 125),(R u71 Z742 71)⟩,⟨Z906,(R u37 Z1910 37),Z3488,Z906⟩⟩,⟨⟨Z185,(R u71 Z1161 71),(R Z2566 u58 58),Z3868⟩,⟨Z546,(R Z1469 u30 30),Z2788,Z4044⟩,⟨Z788,(R (R Z1627 u28 28) u30 30),Z3294,Z788⟩,⟨Z948,(R (R Z2058 u103 103) u120 120),Z3531,Z948⟩⟩,⟨⟨(R u7 Z305 7),Z1199,(R (R Z2641 u113 113) u123 123),Z3945⟩,⟨(R Z621 u5 5),Z1533,Z2850,Z4077⟩,⟨(R u1 Z814 1),(R Z1658 u92 92),Z3324,(R u1 Z814 1)⟩,⟨(R Z996 u28 28),(R u44 Z2240 44),Z3596,(R Z996 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1062,(R u106 Z2372 106),Z3762⟩,⟨(R u1 Z398 1),Z1288,Z2687,(R (R Z3995 u56 56) u120 120)⟩,⟨(R u7 Z707 7),Z1556,(R u57 Z3112 57),Z4165⟩,⟨Z887,Z1857,Z3424,Z887⟩⟩,⟨⟨Z153,Z1124,(R Z2486 u108 108),Z3833⟩,⟨(R u106 Z484 106),(R (R Z1363 u28 28) u59 59),(R (R Z2748 u113 113) u125 125),Z4022⟩,⟨Z758,Z1586,(R (R Z3209 u122 122) u125 125),Z758⟩,⟨Z910,(R u101 Z1933 101),Z3505,Z910⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1169 71),(R (R Z2589 u113 113) u122 122),Z3876⟩,⟨(R u44 Z564 44),Z1487,Z2799,Z4048⟩,⟨Z795,(R (R Z1631 u28 28) u64 64),Z3302,Z795⟩,⟨Z958,(R u106 (R u105 Z2150 105) 106),Z3563,Z958⟩⟩,⟨⟨(R u71 Z330 71),Z1210,Z2647,Z3957⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1537,(R (R Z2857 u103 103) u120 120),Z4111⟩,⟨(R u65 Z843 65),Z1731,Z3328,(R u65 Z843 65)⟩,⟨(R Z1018 u92 92),(R u37 Z2278 37),Z3616,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1098 u30 30),(R u43 Z2394 43),Z3778⟩,⟨Z451,(R (R Z1312 u28 28) u58 58),(R Z2694 u120 120),Z3999⟩,⟨(R u7 Z716 7),Z1560,(R u57 Z3124 57),(R u7 Z716 7)⟩,⟨Z895,(R Z1866 u108 108),Z3445,Z895⟩⟩,⟨⟨Z161,(R u7 Z1135 7),(R u57 Z2499 57),Z3854⟩,⟨Z493,Z1384,Z2762,(R (R Z4030 u56 56) u120 120)⟩,⟨Z770,Z1591,(R (R Z3236 u59 59) u64 64),Z770⟩,⟨Z919,(R u101 Z1938 101),Z3510,Z919⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1175 71),Z2594,Z3881⟩,⟨(R Z594 u108 108),(R (R Z1498 u89 89) u125 125),(R Z2803 u120 120),(R (R Z4061 u56 56) u120 120)⟩,⟨Z799,Z1641,(R Z3314 u120 120),Z799⟩,⟨(R Z969 u67 67),(R u44 (R u43 Z2177 43) 44),Z3569,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),Z1222,Z2655,Z3962⟩,⟨Z661,Z1541,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4153⟩,⟨Z865,(R u106 Z1753 106),Z3337,Z865⟩,⟨(R Z1022 u92 92),Z2332,Z3632,(R Z1022 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1046 u5 5),Z2349,Z3666⟩,⟨(R u71 Z366 71),(R u57 Z1239 57),Z2667,Z3977⟩,⟨(R Z678 u30 30),Z1546,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R (R Z4158 u56 56) u120 120)⟩,⟨Z875,(R u43 Z1773 43),Z3382,Z875⟩⟩,⟨⟨(R u65 Z67 65),Z1107,Z2435,Z3810⟩,⟨Z477,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u37 Z2710 37),Z4011⟩,⟨(R u71 Z733 71),Z1568,(R (R Z3183 u30 30) u58 58),(R u71 Z733 71)⟩,⟨Z903,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3455,Z903⟩⟩,⟨⟨Z182,(R u7 Z1145 7),(R Z2562 u58 58),Z3862⟩,⟨Z525,(R (R Z1392 u92 92) u123 123),(R Z2776 u56 56),Z4035⟩,⟨Z778,Z1603,(R (R Z3263 u123 123) u125 125),Z778⟩,⟨Z944,Z2048,Z3525,Z944⟩⟩,⟨⟨Z293,Z1193,(R Z2618 u59 59),Z3940⟩,⟨Z602,Z1530,(R (R Z2829 u39 39) u56 56),Z4074⟩,⟨Z804,(R Z1655 u92 92),Z3320,Z804⟩,⟨(R Z992 u28 28),(R u44 (R u43 Z2231 43) 44),Z3579,(R Z992 u28 28)⟩⟩⟩,⟨⟨⟨Z35,Z1054,(R u106 Z2367 106),Z3742⟩,⟨Z386,(R u57 Z1248 57),Z2681,Z3984⟩,⟨Z700,Z1553,(R u57 Z3106 57),(R (R Z4162 u56 56) u120 120)⟩,⟨Z881,Z1818,Z3390,Z881⟩⟩,⟨⟨Z87,Z1117,Z2476,Z3824⟩,⟨(R u106 Z481 106),Z1341,(R u101 Z2729 101),Z4017⟩,⟨(R u71 Z745 71),Z1583,(R (R Z3206 u122 122) u125 125),(R u71 Z745 71)⟩,⟨Z907,(R u37 Z1911 37),Z3500,Z907⟩⟩,⟨⟨Z187,(R u71 Z1163 71),(R Z2567 u58 58),Z3873⟩,⟨(R u44 Z550 44),(R Z1470 u30 30),Z2796,Z4045⟩,⟨Z790,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3296,Z790⟩,⟨Z950,(R (R Z2060 u103 103) u120 120),Z3534,Z950⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1205 u56 56),(R (R Z2642 u113 113) u123 123),Z3948⟩,⟨(R Z625 u5 5),Z1534,(R (R Z2853 u103 103) u120 120),Z4108⟩,⟨(R u1 Z817 1),Z1712,Z3325,(R u1 Z817 1)⟩,⟨Z999,(R u44 Z2241 44),Z3613,Z999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1072 u69 69),(R u106 Z2373 106),Z3763⟩,⟨Z440,(R (R Z1309 u28 28) u30 30),Z2688,Z3996⟩,⟨(R u7 Z710 7),Z1557,(R u57 Z3116 57),(R u7 Z710 7)⟩,⟨Z891,Z1860,Z3427,Z891⟩⟩,⟨⟨Z154,Z1126,(R Z2487 u108 108),Z3835⟩,⟨(R u106 Z485 106),(R (R Z1364 u28 28) u59 59),Z2753,Z4027⟩,⟨Z761,Z1588,Z3211,Z761⟩,⟨Z913,(R u101 Z1934 101),Z3506,Z913⟩⟩,⟨⟨(R Z191 u67 67),(R u71 Z1171 71),(R (R Z2591 u113 113) u122 122),Z3877⟩,⟨(R Z567 u28 28),(R (R Z1495 u89 89) u125 125),(R Z2800 u120 120),Z4049⟩,⟨Z796,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3303,Z796⟩,⟨Z961,(R u106 (R u105 Z2152 105) 106),Z3564,Z961⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1213,Z2649,Z3959⟩,⟨Z652,Z1538,(R u57 Z2923 57),Z4113⟩,⟨(R u65 Z849 65),(R (R Z1734 u33 33) u42 42),Z3331,(R u65 Z849 65)⟩,⟨Z1019,(R u37 Z2285 37),Z3618,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1101 u30 30),(R u43 Z2401 43),Z3780⟩,⟨Z452,(R (R Z1313 u30 30) u58 58),(R Z2696 u120 120),Z4000⟩,⟨(R u7 Z719 7),Z1562,Z3158,(R u7 Z719 7)⟩,⟨Z897,(R Z1868 u108 108),Z3446,Z897⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1137 7),(R u57 Z2503 57),Z3858⟩,⟨(R u43 Z503 43),(R (R Z1388 u89 89) u92 92),Z2770,Z4031⟩,⟨Z772,Z1592,Z3246,Z772⟩,⟨Z922,(R u101 Z1939 101),Z3512,Z922⟩⟩,⟨⟨Z284,Z1177,Z2601,Z3882⟩,⟨(R (R Z595 u92 92) u108 108),(R (R Z1499 u89 89) u125 125),(R Z2805 u120 120),Z4062⟩,⟨Z800,Z1642,(R Z3315 u120 120),Z800⟩,⟨Z970,(R u44 (R u43 Z2179 43) 44),Z3570,Z970⟩⟩,⟨⟨(R u7 Z340 7),Z1225,Z2656,Z3963⟩,⟨Z663,Z1542,Z3052,(R (R Z4154 u56 56) u120 120)⟩,⟨Z866,(R u106 Z1755 106),Z3339,Z866⟩,⟨Z1023,Z2339,Z3635,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1049 u5 5),(R Z2350 u42 42),Z3668⟩,⟨(R u71 Z367 71),(R u57 Z1242 57),Z2675,Z3980⟩,⟨Z679,Z1550,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4159⟩,⟨Z877,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3384,Z877⟩⟩,⟨⟨(R u65 Z68 65),Z1109,(R u44 Z2448 44),Z3816⟩,⟨Z478,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u37 Z2712 37),Z4012⟩,⟨(R u71 Z736 71),Z1580,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u71 Z736 71)⟩,⟨Z904,(R u101 Z1892 101),Z3456,Z904⟩⟩,⟨⟨Z183,(R u7 Z1146 7),(R Z2563 u58 58),Z3864⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z1461,Z2784,Z4038⟩,⟨Z780,Z1604,Z3291,Z780⟩,⟨Z945,Z2052,Z3528,Z945⟩⟩,⟨⟨(R Z294 u69 69),Z1194,(R Z2619 u59 59),Z3941⟩,⟨Z605,Z1531,(R (R Z2830 u39 39) u56 56),(R (R Z4075 u56 56) u120 120)⟩,⟨Z808,Z1656,Z3321,Z808⟩,⟨(R Z994 u28 28),(R u44 (R u43 Z2232 43) 44),Z3589,(R Z994 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1056,(R u106 Z2368 106),Z3746⟩,⟨(R u1 Z389 1),(R u57 Z1253 57),Z2682,Z3992⟩,⟨Z701,Z1554,(R u57 Z3110 57),(R (R Z4163 u56 56) u120 120)⟩,⟨Z882,Z1850,Z3397,Z882⟩⟩,⟨⟨Z141,Z1121,(R Z2483 u108 108),Z3825⟩,⟨(R u106 Z482 106),Z1355,(R u101 Z2736 101),Z4018⟩,⟨(R u71 Z746 71),Z1584,(R (R Z3207 u122 122) u125 125),(R u71 Z746 71)⟩,⟨Z908,(R u37 Z1913 37),Z3501,Z908⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1165 71),Z2580,Z3874⟩,⟨(R u44 Z553 44),(R Z1472 u30 30),Z2797,(R (R Z4046 u56 56) u120 120)⟩,⟨Z791,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3297,Z791⟩,⟨Z952,(R (R Z2061 u103 103) u120 120),Z3545,Z952⟩⟩,⟨⟨(R u71 Z320 71),(R Z1206 u56 56),(R (R Z2644 u113 113) u123 123),Z3954⟩,⟨Z628,Z1535,(R (R Z2855 u103 103) u120 120),Z4109⟩,⟨(R u1 Z823 1),Z1724,Z3326,(R u1 Z823 1)⟩,⟨Z1000,(R u44 Z2242 44),Z3614,Z1000⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1076,(R u106 Z2374 106),Z3775⟩,⟨Z443,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2689,Z3997⟩,⟨(R u7 Z713 7),Z1558,(R u57 Z3117 57),(R u7 Z713 7)⟩,⟨Z892,Z1863,Z3434,Z892⟩⟩,⟨⟨Z155,Z1127,(R u57 Z2490 57),Z3837⟩,⟨(R u106 Z486 106),(R (R Z1365 u28 28) u59 59),Z2758,Z4028⟩,⟨Z764,Z1589,(R (R Z3233 u59 59) u64 64),Z764⟩,⟨Z914,(R u101 Z1936 101),Z3508,Z914⟩⟩,⟨⟨Z261,(R u71 Z1172 71),(R (R Z2592 u113 113) u122 122),Z3879⟩,⟨Z577,(R (R Z1496 u89 89) u125 125),(R Z2801 u120 120),Z4050⟩,⟨Z797,Z1634,Z3306,Z797⟩,⟨(R Z964 u67 67),(R u106 Z2161 106),Z3566,(R Z964 u67 67)⟩⟩,⟨⟨Z334,Z1219,Z2650,Z3960⟩,⟨Z656,Z1539,(R u57 Z2925 57),Z4147⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 Z1749 106),Z3333,(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1020 u92 92),(R u37 Z2291 37),Z3619,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1102 u30 30),Z2418,Z3783⟩,⟨Z454,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2698 u120 120),Z4001⟩,⟨(R u7 Z720 7),Z1563,(R (R Z3179 u58 58) u64 64),(R u7 Z720 7)⟩,⟨Z899,(R Z1869 u108 108),Z3449,Z899⟩⟩,⟨⟨Z178,(R u7 Z1139 7),Z2541,Z3859⟩,⟨(R u43 Z509 43),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2771,Z4032⟩,⟨Z774,Z1594,(R (R Z3259 u123 123) u125 125),Z774⟩,⟨Z926,Z1957,Z3515,Z926⟩⟩,⟨⟨Z285,Z1182,Z2607,Z3883⟩,⟨(R (R Z596 u92 92) u108 108),Z1527,Z2806,Z4067⟩,⟨Z801,Z1648,Z3317,Z801⟩,⟨Z971,(R u44 (R u43 Z2228 43) 44),Z3572,Z971⟩⟩,⟨⟨(R u7 Z342 7),(R Z1231 u120 120),Z2661,Z3965⟩,⟨Z665,Z1543,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4155⟩,⟨Z868,(R u106 Z1756 106),Z3341,Z868⟩,⟨Z1025,Z2343,Z3661,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1050,(R Z2351 u42 42),Z3670⟩,⟨(R u71 Z368 71),(R u57 Z1244 57),Z2676,Z3981⟩,⟨Z682,Z1551,(R (R (R Z3103 u92 92) u108 108) u123 123),Z4160⟩,⟨Z878,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3385,Z878⟩⟩,⟨⟨(R u65 Z69 65),Z1112,(R Z2459 u64 64),Z3820⟩,⟨(R u106 Z479 106),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u37 Z2714 37),(R (R Z4013 u56 56) u120 120)⟩,⟨(R u71 Z739 71),Z1581,Z3200,(R u71 Z739 71)⟩,⟨Z905,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3469,Z905⟩⟩,⟨⟨Z184,(R u7 Z1148 7),(R Z2565 u58 58),Z3866⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1467,Z2786,Z4043⟩,⟨Z785,Z1606,Z3293,Z785⟩,⟨Z947,Z2055,Z3530,Z947⟩⟩,⟨⟨(R u7 Z304 7),Z1196,Z2630,Z3942⟩,⟨Z609,Z1532,Z2843,Z4076⟩,⟨Z811,(R Z1657 u92 92),Z3322,Z811⟩,⟨(R Z995 u28 28),(R u44 (R u43 Z2233 43) 44),Z3591,(R Z995 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1058,Z2371,Z3756⟩,⟨(R u1 Z392 1),(R u57 Z1254 57),Z2683,Z3993⟩,⟨Z704,Z1555,(R u57 Z3111 57),(R (R Z4164 u56 56) u120 120)⟩,⟨Z884,Z1856,Z3412,Z884⟩⟩,⟨⟨Z152,Z1123,(R Z2484 u108 108),Z3830⟩,⟨Z483,Z1358,(R u101 Z2742 101),Z4019⟩,⟨(R u71 Z748 71),Z1585,(R Z3208 u125 125),(R u71 Z748 71)⟩,⟨Z909,(R u101 Z1932 101),Z3503,Z909⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1167 71),(R (R Z2588 u113 113) u122 122),Z3875⟩,⟨(R u44 Z559 44),Z1475,Z2798,Z4047⟩,⟨Z794,(R (R Z1630 u30 30) u64 64),Z3300,Z794⟩,⟨Z954,(R u106 (R u105 Z2148 105) 106),Z3550,Z954⟩⟩,⟨⟨(R u71 Z321 71),Z1209,(R (R Z2646 u113 113) u123 123),(R (R Z3956 u56 56) u120 120)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1536,(R (R Z2856 u103 103) u120 120),(R (R Z4110 u56 56) u120 120)⟩,⟨(R u65 Z840 65),Z1728,Z3327,(R u65 Z840 65)⟩,⟨(R Z1017 u92 92),(R u44 Z2243 44),Z3615,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1097 u30 30),(R u43 Z2388 43),Z3776⟩,⟨Z446,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2693,Z3998⟩,⟨(R u7 Z714 7),Z1559,(R u57 Z3118 57),(R u7 Z714 7)⟩,⟨Z894,(R Z1865 u108 108),Z3443,Z894⟩⟩,⟨⟨Z160,Z1128,(R u57 Z2493 57),Z3841⟩,⟨(R Z487 u73 73),(R (R Z1366 u28 28) u59 59),Z2760,Z4029⟩,⟨Z768,Z1590,(R (R Z3234 u59 59) u64 64),Z768⟩,⟨Z917,(R u101 Z1937 101),Z3509,Z917⟩⟩,⟨⟨Z267,(R u71 Z1174 71),(R Z2593 u122 122),Z3880⟩,⟨(R Z593 u92 92),(R Z1497 u125 125),(R Z2802 u120 120),Z4053⟩,⟨Z798,Z1635,Z3309,Z798⟩,⟨(R Z966 u67 67),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3568,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z336 7),Z1220,Z2651,Z3961⟩,⟨Z659,Z1540,(R u57 Z2927 57),(R (R Z4149 u56 56) u120 120)⟩,⟨Z864,(R u106 Z1752 106),Z3335,Z864⟩,⟨(R Z1021 u92 92),Z2329,Z3620,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1104,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3784⟩,⟨Z457,Z1331,Z2700,Z4002⟩,⟨(R u7 Z722 7),Z1564,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u7 Z722 7)⟩,⟨Z901,(R Z1870 u108 108),Z3452,Z901⟩⟩,⟨⟨Z179,(R u7 Z1141 7),Z2548,Z3860⟩,⟨(R u43 Z512 43),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2773,Z4033⟩,⟨Z775,Z1595,(R (R Z3260 u123 123) u125 125),Z775⟩,⟨(R Z938 u3 3),Z2026,Z3519,(R Z938 u3 3)⟩⟩,⟨⟨Z287,Z1184,(R Z2615 u59 59),Z3886⟩,⟨(R (R Z597 u92 92) u108 108),Z1528,Z2817,Z4072⟩,⟨Z802,(R Z1653 u92 92),Z3318,Z802⟩,⟨Z974,(R u44 (R u43 Z2229 43) 44),Z3574,Z974⟩⟩,⟨⟨Z360,(R Z1232 u120 120),Z2662,Z3968⟩,⟨(R Z673 u30 30),Z1544,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4156⟩,⟨Z869,(R u106 Z1758 106),Z3353,Z869⟩,⟨Z1028,Z2344,Z3663,Z1028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
