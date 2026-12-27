import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2444692 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12175328519692063703106) (lf 15301927012) (lf 9518817198302440767492)) (node (lf 119307817394327) (lf 1876069) (lf 139650057355316) (lf 119307817394327)) (node (lf 100617059377319) (lf 130307497500845) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107974297) (lf 3326247) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 22541666230281) (lf 1958095) (lf 136349643374616) (lf 22541666230281)) (node (lf 10805829783) (lf 62129454243913) (lf 123157785346106) (lf 10805829783)) (node (lf 8560118009301034107016) (lf 16175145169) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12752216218) (lf 3457353) (lf 12752216218) (lf 12752216218))) (node (node (lf 1302673) (lf 66526426882073) (lf 100066832859176) (lf 1302673)) (node (lf 11476967587) (lf 136904835916005) (lf 139651399532616) (lf 11476967587)) (node (lf 7449468967) (lf 16980476124) (lf 7449468967) (lf 7449468967)) (node (lf 12819292335) (lf 3441009) (lf 12819292335) (lf 12819292335))) (node (node (lf 12147957909) (lf 68725987057693) (lf 131952938975276) (lf 12147957909)) (node (lf 125906229436579) (lf 68726792478821) (lf 136354475212896) (lf 125906229436579)) (node (lf 169328347742228) (lf 3350935) (lf 169328347742228) (lf 169328347742228)) (node (lf 11953940561512599404548) (lf 3506557) (lf 11953940561512599404548) (lf 11953940561512599404548)))) (node (node (node (lf 10000343173) (lf 5436448837) (lf 16912449543) (lf 10000343173)) (node (lf 7969822190145161560200) (lf 129757943210180) (lf 13893025846) (lf 7969822190145161560200)) (node (lf 6715398561535624495238) (lf 69826572574823) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16711622839) (lf 3522857) (lf 16711622839) (lf 16711622839))) (node (node (lf 92919001391241) (lf 101553901283135817486237712) (lf 98966515908636) (lf 92919001391241)) (node (lf 12819095703) (lf 57731273269289) (lf 139650460008506) (lf 12819095703)) (node (lf 129204227498147) (lf 991287) (lf 129204227498147) (lf 129204227498147)) (node (lf 8389091381) (lf 3342667) (lf 8389091381) (lf 8389091381))) (node (node (lf 9731940489) (lf 66526426767385) (lf 125355600674856) (lf 9731940489)) (node (lf 55528088969251) (lf 136904835915945) (lf 16644694136) (lf 55528088969251)) (node (lf 26941055115281) (lf 2089209) (lf 26941055115281) (lf 26941055115281)) (node (lf 140200551866551) (lf 3408249) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1237015) (lf 14832738461) (lf 100067638165556) (lf 1237015)) (node (lf 125906229469349) (lf 68727060930605) (lf 136354743648356) (lf 125906229469349)) (node (lf 101167217803412) (lf 3326221) (lf 101167217803412) (lf 101167217803412)) (node (lf 15369609413) (lf 11275395112) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 13221798021) (lf 14832738445) (lf 94568200896536) (lf 13221798021)) (node (lf 12483543195) (lf 1892455) (lf 126456051843126) (lf 12483543195)) (node (lf 10920940888539839889416) (lf 140203907735783) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12416622745) (lf 3350935) (lf 12416622745) (lf 12416622745))) (node (node (lf 86321394720901) (lf 1810581) (lf 123155772080156) (lf 86321394720901)) (node (lf 10805829789) (lf 66527500738633) (lf 16643981379) (lf 10805829789)) (node (lf 90673421184014633310388236) (lf 843863) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 3557138461) (lf 3490145) (lf 3557138461) (lf 3557138461))) (node (node (lf 1220629) (lf 16711884953) (lf 138549740404776) (lf 1220629)) (node (lf 55528894308389) (lf 136904835670185) (lf 15301640278) (lf 55528894308389)) (node (lf 11879702701) (lf 2072817) (lf 11879702701) (lf 11879702701)) (node (lf 1564849) (lf 3506553) (lf 1564849) (lf 1564849))) (node (node (lf 100615985504407) (lf 69825498701855) (lf 13893009460) (lf 100615985504407)) (node (lf 125905692565637) (lf 132507057873069) (lf 138553901154406) (lf 125905692565637)) (node (lf 855785096552431766) (lf 3424537) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 113263121064070) (lf 12214919222) (lf 113263121064070) (lf 113263121064070)))) (node (node (node (lf 1237127) (lf 909391) (lf 109961363914776) (lf 1237127)) (node (lf 990879889489084556) (lf 1908841) (lf 139650191573046) (lf 990879889489084556)) (node (lf 92919941079177) (lf 13577312605488510992464) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711622825) (lf 3227973) (lf 16711622825) (lf 16711622825))) (node (node (lf 647185) (lf 53332287348809) (lf 138548935098396) (lf 647185)) (node (lf 15100813469) (lf 66528037642281) (lf 126457259802696) (lf 15100813469)) (node (lf 1062946280693907620) (lf 16712016089) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12819325111) (lf 3457381) (lf 12819325111) (lf 12819325111))) (node (node (lf 29138736029701) (lf 1810525) (lf 13892943916) (lf 29138736029701)) (node (lf 99517145063587) (lf 16040943787) (lf 16912449622) (lf 99517145063587)) (node (lf 16174686381) (lf 1974497) (lf 16174686381) (lf 16174686381)) (node (lf 1613893) (lf 3391869) (lf 1613893) (lf 1613893))) (node (node (lf 10330573015638421454868) (lf 12986944728738600517712) (lf 126455917625396) (lf 10330573015638421454868)) (node (lf 30239321546787) (lf 139104396091621) (lf 139654083887216) (lf 30239321546787)) (node (lf 855785096552431766) (lf 3195163) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 99135754527527676485861384) (lf 704519) (lf 99135754527527676485861384) (lf 99135754527527676485861384))))) (node (node (node (node (lf 1106053) (lf 1695949) (lf 15436144742) (lf 1106053)) (node (lf 6789122479188201341064) (lf 1603340847951945796) (lf 102266795671606) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 139104127393965) (lf 127005875314855) (lf 127005875314855)) (node (lf 136901614297269) (lf 3424553) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 40134926082057) (lf 62128917192781) (lf 138548666662936) (lf 40134926082057)) (node (lf 10671579287) (lf 62129454243881) (lf 131953878499386) (lf 10671579287)) (node (lf 1400875) (lf 1040505) (lf 1400875) (lf 1400875)) (node (lf 104466155389082) (lf 3490121) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 1433745) (lf 66526963769417) (lf 109962437656616) (lf 1433745)) (node (lf 11476983971) (lf 128108608659657) (lf 704591) (lf 11476983971)) (node (lf 11745452199) (lf 2089087) (lf 11745452199) (lf 11745452199)) (node (lf 12819292319) (lf 3457393) (lf 12819292319) (lf 12819292319))) (node (node (lf 10537312389) (lf 16980386013) (lf 136350985551916) (lf 10537312389)) (node (lf 99517413531813) (lf 59930565189677) (lf 138553498501216) (lf 99517413531813)) (node (lf 101167217803412) (lf 3482023) (lf 101167217803412) (lf 101167217803412)) (node (lf 125907840344261) (lf 3539325) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 10000375941) (lf 7315497029) (lf 16912539772) (lf 10000375941)) (node (lf 10404369013426501148690) (lf 129757943210148) (lf 12214517814) (lf 10404369013426501148690)) (node (lf 8486285992611741450374) (lf 69826572574767) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101717107875993) (lf 3522861) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 110511187435657) (lf 8855446076609906966728) (lf 100066027552796) (lf 110511187435657)) (node (lf 53328528793625) (lf 66528037642341) (lf 704579) (lf 53328528793625)) (node (lf 129205167038635) (lf 1040487) (lf 129205167038635) (lf 129205167038635)) (node (lf 3959791645) (lf 3211601) (lf 3959791645) (lf 3959791645))) (node (node (lf 11879456905) (lf 15101272217) (lf 126455112319016) (lf 11879456905)) (node (lf 29140078370853) (lf 128108608430249) (lf 16913129596) (lf 29140078370853)) (node (lf 62125695672361) (lf 2089201) (lf 62125695672361) (lf 62125695672361)) (node (lf 140200551833775) (lf 3424633) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 30238247673875) (lf 16980353181) (lf 102266661453876) (lf 30238247673875)) (node (lf 125905424130181) (lf 68726792429645) (lf 138553766936676) (lf 125905424130181)) (node (lf 12148048020) (lf 3211535) (lf 12148048020) (lf 12148048020)) (node (lf 13758931077) (lf 11543830572) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 188423) (lf 663631) (lf 98966247473176) (lf 188423)) (node (lf 85837127537679366701088780) (lf 130857454854342) (lf 131953610063926) (lf 85837127537679366701088780)) (node (lf 10920940892388331929608) (lf 140203773485287) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16711622837) (lf 3547567) (lf 16711622837) (lf 16711622837))) (node (node (lf 95118293082253) (lf 1613973) (lf 126454307012636) (lf 95118293082253)) (node (lf 10805829785) (lf 66527500738601) (lf 13422477384) (lf 10805829785)) (node (lf 97318390292621) (lf 712759) (lf 97318390292621) (lf 97318390292621)) (node (lf 8389042221) (lf 3514795) (lf 8389042221) (lf 8389042221))) (node (node (lf 29138736029715) (lf 136903761928345) (lf 139649252048936) (lf 29138736029715)) (node (lf 55528894341157) (lf 9150666052579048063176) (lf 15435874390) (lf 55528894341157)) (node (lf 11879702697) (lf 2072801) (lf 11879702697) (lf 11879702697)) (node (lf 104465954111648) (lf 3539321) (lf 104465954111648) (lf 104465954111648))) (node (node (lf 86871620378758) (lf 123160269275294) (lf 12080300084) (lf 86871620378758)) (node (lf 125906229436549) (lf 139104127639781) (lf 139653412798566) (lf 125906229436549)) (node (lf 104465954168998) (lf 3473689) (lf 104465954168998) (lf 104465954168998)) (node (lf 1646665) (lf 13422878792) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1368199) (lf 1712335) (lf 10201251864) (lf 1368199)) (node (lf 990879889489035404) (lf 62129454243941) (lf 109963645616186) (lf 990879889489035404)) (node (lf 128104447402149) (lf 13577312605488510992432) (lf 128104447402149) (lf 128104447402149)) (node (lf 16711622809) (lf 3211591) (lf 16711622809) (lf 16711622809))) (node (node (lf 647199) (lf 53332287348761) (lf 139648446742556) (lf 647199)) (node (lf 10805780625) (lf 62129453998121) (lf 131954818023496) (lf 10805780625)) (node (lf 1062946280693907596) (lf 136904768684216) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12819325103) (lf 3539301) (lf 12819325103) (lf 12819325103))) (node (node (lf 10537345173) (lf 68725987057755) (lf 11543429164) (lf 10537345173)) (node (lf 125905424130211) (lf 130857723322538) (lf 17046683734) (lf 125905424130211)) (node (lf 11879653521) (lf 1144052860462170336) (lf 11879653521) (lf 11879653521)) (node (lf 55530505183301) (lf 3416479) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 10330573011789929414664) (lf 12986944728738600517664) (lf 131953475846196) (lf 10330573011789929414664)) (node (lf 30239724216359) (lf 132507057823949) (lf 138555109113976) (lf 30239724216359)) (node (lf 104465886920854) (lf 3522845) (lf 104465886920854) (lf 104465886920854)) (node (lf 647245) (lf 15033171975) (lf 647245) (lf 647245))))) (node (node (node (node (lf 1335431) (lf 1925327) (lf 16107233392) (lf 1335431)) (node (lf 7969822190145161576596) (lf 1603340847951945764) (lf 109963377180726) (lf 7969822190145161576596)) (node (lf 127005875298467) (lf 62129856929895) (lf 127005875298467) (lf 127005875298467)) (node (lf 12416639145) (lf 3457321) (lf 12416639145) (lf 12416639145))) (node (node (lf 84122371432581) (lf 62128917192777) (lf 139648178307096) (lf 84122371432581)) (node (lf 12819095707) (lf 66527500755017) (lf 136351925076026) (lf 12819095707)) (node (lf 102816082665643) (lf 991335) (lf 102816082665643) (lf 102816082665643)) (node (lf 12550750362) (lf 3195211) (lf 12550750362) (lf 12550750362))) (node (node (lf 1695903) (lf 53332287234073) (lf 11274993704) (lf 1695903)) (node (lf 93469629776035) (lf 128108608659625) (lf 1695830) (lf 93469629776035)) (node (lf 16040452263) (lf 140203706269886) (lf 16040452263) (lf 16040452263)) (node (lf 17114325175) (lf 3482023) (lf 17114325175) (lf 17114325175))) (node (node (lf 12147990677) (lf 15101304989) (lf 138550008840236) (lf 12147990677)) (node (lf 125905692598437) (lf 68727060930661) (lf 139653010145376) (lf 125905692598437)) (node (lf 12349513892) (lf 3547567) (lf 12349513892) (lf 12349513892)) (node (lf 15369576645) (lf 10201653272) (lf 15369576645) (lf 15369576645)))) (node (node (node (lf 11074183301) (lf 15906513101) (lf 17046757502) (lf 11074183301)) (node (lf 102815008792731) (lf 127558718357668) (lf 123157516910646) (lf 102815008792731)) (node (lf 1384489) (lf 110621361574202983892762670) (lf 1384489) (lf 1384489)) (node (lf 136901614297257) (lf 3473717) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 9887797112474236461060) (lf 1777861) (lf 102265050841116) (lf 9887797112474236461060)) (node (lf 53328528777241) (lf 62129454227529) (lf 15033172035) (lf 53328528777241)) (node (lf 837765199746654370) (lf 1040471) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8389091373) (lf 3408225) (lf 8389091373) (lf 8389091373))) (node (node (lf 7674638256168252833928) (lf 16711885001) (lf 131952670539816) (lf 7674638256168252833928)) (node (lf 24741763391493) (lf 132506789388489) (lf 17047347326) (lf 24741763391493)) (node (lf 62125695672337) (lf 2089185) (lf 62125695672337) (lf 62125695672337)) (node (lf 140200551833759) (lf 3449251) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 30238650343447) (lf 69825498701915) (lf 109963242962996) (lf 30238650343447)) (node (lf 99517413499013) (lf 68726792429613) (lf 139653278580836) (lf 99517413499013)) (node (lf 1499191) (lf 3326223) (lf 1499191) (lf 1499191)) (node (lf 15369543813) (lf 12080701492) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 319495) (lf 647239) (lf 100065759117336) (lf 319495)) (node (lf 88521223397525) (lf 127558852591782) (lf 136351656640566) (lf 88521223397525)) (node (lf 10920940892388331913224) (lf 9372026984762365821102) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 136901614280857) (lf 3178821) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 95118293049477) (lf 120960776175764) (lf 131951865233436) (lf 95118293049477)) (node (lf 10805813401) (lf 57731139051561) (lf 123158724870216) (lf 10805813401)) (node (lf 130303739125925) (lf 2039929) (lf 130303739125925) (lf 130303739125925)) (node (lf 8389042205) (lf 3391845) (lf 8389042205) (lf 8389042205))) (node (node (lf 15944596496389) (lf 1117015867454455960) (lf 98967589650476) (lf 15944596496389)) (node (lf 88255274414894044026257412) (lf 9150666052579047833768) (lf 16107044950) (lf 88255274414894044026257412)) (node (lf 11879686313) (lf 2040049) (lf 11879686313) (lf 11879686313)) (node (lf 565315) (lf 3187075) (lf 565315) (lf 565315))) (node (node (lf 100066162565254) (lf 1843297) (lf 123157382692916) (lf 100066162565254)) (node (lf 8412490009117514285188) (lf 130307900350637) (lf 136355548954736) (lf 8412490009117514285188)) (node (lf 104465954168982) (lf 3490073) (lf 104465954168982) (lf 104465954168982)) (node (lf 99135754527527676485877828) (lf 1105999) (lf 99135754527527676485877828) (lf 99135754527527676485877828)))) (node (node (node (lf 1630343) (lf 1695943) (lf 125354526933016) (lf 1630343)) (node (lf 2214846487) (lf 57731273498665) (lf 13893058618) (lf 2214846487)) (node (lf 6789194545579406164104) (lf 13577312605488242360368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1531963) (lf 3342663) (lf 1531963) (lf 1531963))) (node (node (lf 647215) (lf 66526426882121) (lf 94569274638376) (lf 647215)) (node (lf 1335331) (lf 66527500509225) (lf 136352864600136) (lf 1335331)) (node (lf 1062946280693858444) (lf 2072701) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12819325087) (lf 3342703) (lf 12819325087) (lf 12819325087))) (node (node (lf 99516071190661) (lf 68725987057741) (lf 123156845821996) (lf 99516071190661)) (node (lf 99517413499043) (lf 1941613) (lf 125359358771296) (lf 99517413499043)) (node (lf 16174686377) (lf 3162371) (lf 16174686377) (lf 16174686377)) (node (lf 55530236715013) (lf 3441021) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 10330573015638421454856) (lf 12986944728738332016672) (lf 136351522422836) (lf 10330573015638421454856)) (node (lf 88859811120685952352403462) (lf 139104127590605) (lf 139654620758136) (lf 88859811120685952352403462)) (node (lf 12416639157) (lf 3178789) (lf 12416639157) (lf 12416639157)) (node (lf 745551) (lf 15033491552) (lf 745551) (lf 745551))))) (node (node (node (node (lf 10872733828) (lf 15705161932) (lf 16644104312) (lf 10872733828)) (node (lf 7969822190145161576584) (lf 13134568226422339960868) (lf 12214460470) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 69826572574827) (lf 127005875364007) (lf 127005875364007)) (node (lf 12416639129) (lf 3506473) (lf 12416639129) (lf 12416639129))) (node (node (lf 92918464454789) (lf 62128917192721) (lf 92369446043676) (lf 92918464454789)) (node (lf 14966579355) (lf 66527500754985) (lf 138550948364346) (lf 14966579355)) (node (lf 102815948431523) (lf 991319) (lf 102815948431523) (lf 102815948431523)) (node (lf 3959857181) (lf 3244363) (lf 3959857181) (lf 3959857181))) (node (node (lf 927837191354318982) (lf 66526963769369) (lf 123156577386536) (lf 927837191354318982)) (node (lf 1351717) (lf 136904835915977) (lf 16643981391) (lf 1351717)) (node (lf 62125695688745) (lf 2089213) (lf 62125695688745) (lf 62125695688745)) (node (lf 105015911309487) (lf 3252619) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 12147925125) (lf 16980353229) (lf 139649520484396) (lf 12147925125)) (node (lf 99517145063557) (lf 62129722662957) (lf 131956697071716) (lf 99517145063557)) (node (lf 12349513876) (lf 3195149) (lf 12349513876) (lf 12349513876)) (node (lf 13490495621) (lf 10470088732) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 13221666949) (lf 15906611405) (lf 85772107743256) (lf 13221666949)) (node (lf 10604478619) (lf 129757741613220) (lf 125356540198966) (lf 10604478619)) (node (lf 10920940892388331929636) (lf 132507192090855) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12416622761) (lf 3522869) (lf 12416622761) (lf 12416622761))) (node (node (lf 9887797121270329483268) (lf 1810629) (lf 10469687324) (lf 9887797121270329483268)) (node (lf 53328528744465) (lf 62129454227497) (lf 15301640259) (lf 53328528744465)) (node (lf 1417261) (lf 1040439) (lf 1417261) (lf 1417261)) (node (lf 8389091357) (lf 3440993) (lf 8389091357) (lf 8389091357))) (node (node (lf 1812127763) (lf 14564270233) (lf 136350717116456) (lf 1812127763)) (node (lf 55528357437477) (lf 136904835899593) (lf 15033172054) (lf 55528357437477)) (node (lf 62125695639569) (lf 2072825) (lf 62125695639569) (lf 62125695639569)) (node (lf 1564857) (lf 3473785) (lf 1564857) (lf 1564857))) (node (node (lf 47832447000599) (lf 69825498701911) (lf 12080242740) (lf 47832447000599)) (node (lf 125906229502117) (lf 132507057873125) (lf 136354877866086) (lf 125906229502117)) (node (lf 105015642742935) (lf 3408153) (lf 105015642742935) (lf 105015642742935)) (node (lf 98531217821735768159698950) (lf 12214255623) (lf 98531217821735768159698950) (lf 98531217821735768159698950)))) (node (node (node (lf 581639) (lf 778319) (lf 102264782405656) (lf 581639)) (node (lf 720662262378037388) (lf 130857387475110) (lf 138550679928886) (lf 720662262378037388)) (node (lf 97318121824421) (lf 1974385) (lf 97318121824421) (lf 97318121824421)) (node (lf 12416524441) (lf 3195205) (lf 12416524441) (lf 12416524441))) (node (node (lf 112711552966797) (lf 1777753) (lf 136349911810076) (lf 112711552966797)) (node (lf 10805813393) (lf 66528037642313) (lf 125357748158536) (lf 10805813393)) (node (lf 792728653582860428) (lf 206716307046488) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8388976669) (lf 3424613) (lf 8388976669) (lf 8388976669))) (node (node (lf 29139004497941) (lf 6376087579) (lf 100067101294636) (lf 29139004497941)) (node (lf 95119098552483) (lf 16040960235) (lf 16643981398) (lf 95119098552483)) (node (lf 11879686289) (lf 2040033) (lf 11879686289) (lf 11879686289)) (node (lf 581699) (lf 3219847) (lf 581699) (lf 581699))) (node (node (lf 1253401) (lf 53332555800657) (lf 125356405981236) (lf 1253401)) (node (lf 1368103) (lf 139104127639725) (lf 138554572243056) (lf 1368103)) (node (lf 101167352037526) (lf 3522841) (lf 101167352037526) (lf 101167352037526)) (node (lf 99135754527527676485877768) (lf 1695879) (lf 99135754527527676485877768) (lf 99135754527527676485877768)))) (node (node (node (lf 22541666164741) (lf 1827023) (lf 131951596797976) (lf 22541666164741)) (node (lf 6375596055) (lf 66528037642343) (lf 12482953274) (lf 6375596055)) (node (lf 8560118009301034123400) (lf 13577312604388730732592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12752216234) (lf 3424585) (lf 12752216234) (lf 12752216234))) (node (node (lf 9961593105864873607174) (lf 48934106505241) (lf 98967321215016) (lf 9961593105864873607174)) (node (lf 11208532131) (lf 132506789404901) (lf 138551887888456) (lf 11208532131)) (node (lf 7449485359) (lf 208915598770268) (lf 7449485359) (lf 7449485359)) (node (lf 17114325179) (lf 3408241) (lf 17114325179) (lf 17114325179))) (node (node (lf 10268876933) (lf 53332555702301) (lf 126455380754476) (lf 10268876933)) (node (lf 125905692565667) (lf 62129722712165) (lf 131956428636256) (lf 125905692565667)) (node (lf 1482805) (lf 3195139) (lf 1482805) (lf 1482805)) (node (lf 11953832472922519257092) (lf 3473789) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 10330573015638421438472) (lf 12986944727638820388896) (lf 138550545711156) (lf 10330573015638421438472)) (node (lf 100616656707747) (lf 139104127590573) (lf 139654889193596) (lf 100616656707747)) (node (lf 101717107974313) (lf 3211559) (lf 101717107974313) (lf 101717107974313)) (node (lf 876623) (lf 15301640199) (lf 876623) (lf 876623))))))
set_option maxRecDepth 65536 in
private def p2444692 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140606c80e7000d 0xa141c683c50771 0xd7c1eb836a871b 0xf62281c001007e) (w 0x98413d450587b6 0xfc1b0836c8a0f 0x1940b54361873a 0xe7606d800686db)) (q (w 0xe3a120c2410965 0x3cc003438f86ca 0xbf4103450981c2 0x8bc147450b85e6) (w 0x143e03081668a1b 0xeb2119c233051d 0xcea1ecc3d907b6 0xecc1d8451184a2))) (q (q (w 0x144e116828c8763 0x5cc0bb80a900e5 0xdac1eb83a48a2b 0x5aa01fc03f0402) (w 0xf341db436b8a12 0xede1f98500874b 0xa321f9c1e50511 0xfac003451783ca)) (q (w 0xfb61f6800687d7 0x11860aa815d08c1 0xde228cc407000d 0x3640b2437987ae) (w 0xed61ed83b48a37 0x54c02343db877e 0xdee1b2837a8a3b 0x5da28fc1c102e1)))) (q (q (q (w 0x40428f452181fe 0x6f60de80468a3f 0xf7a291c24d0675 0x38c0b24525878a) (w 0x14a628081688a4f 0x5921b1c363079d 0xc9c222452b81ba 0xbfe17f828a8a5b)) (q (w 0x3740b5452f81de 0x14ce08080468a63 0x48229ac1b902e9 0x148a08fc11f017e) (w 0x6ec0de42d185a2 0xbdc1818206837b 0x14e60e3819e8a6f 0xd0217fc0e505fd))) (q (q (w 0xc2418c453b85ba 0x14e609285388a7b 0x14fe23e80d109d1 0x10ba113c227063d) (w 0x36c1454541864e 0x151603880468a87 0x151e07581ed0519 0x68228bc2c30a2d)) (q (w 0x92419b45498372 0xaec11281f68a97 0x150e162854283ef 0xf441bac3b306e9) (w 0x4522a6c33700f2 0x7a414740cd819a 0x1546162828a8a9f 0x1fa2a9c32509e5))))) (q (q (q (q (w 0xdca2aac0ad0046 0xdce03f8385078a 0x12621d3c3a70401 0x89413f45578652) (w 0x156e15f828a8ab3 0x5ca1c1c3cd0705 0xd8c1c2455d8206 0xe16087833706c7)) (q (w 0xdda2afc06502cd 0xf341b8436586ca 0x1556122855486ef 0xebc2acc2450ab1) (w 0xee21b8c371079a 0x2b413f43b98a4a 0x55c0a880468a4b 0x1b403585028ac3))) (q (q (w 0x140e19384da80db 0x158e06882af0229 0x58a100c3a90401 0xccc26d43a9831e) (w 0x61428f44998932 0xc4618882928a3f 0xf2e1e583cd0781 0xe62037c06f00f5)) (q (w 0xd740004399878e 0xb34144435d87aa 0xf56014804c878f 0x72e0e581cd008d) (w 0x12e20e6c15b0a39 0x112a153c443054e 0xa9615382bd054a 0xa9e0e181c1008d)))) (q (q (q (w 0x14ca25cc3230aa5 0x14760ba817300e2 0x14ce19383290915 0x10b22a9c3230aad) (w 0x67a216c1b50352 0x6c0b845578256 0x6c0bd45658032 0x84409d45678032)) (q (w 0x4a4062413b841e 0x83e093819e8253 0x84615982b909cd 0x9ca000c35f0001) (w 0x88418a4273843e 0x42600d8108862b 0x1d2085c01b0215 0x6403940758032))) (q (q (w 0x86e10d822a80e7 0x7ba115c1c90689 0x7540ef41ef802e 0x7860ea81e083bf) (w 0x8a210cc2190619 0x5407e42138426 0x4e009806c802b 0xe82036c18b0a39)) (q (w 0xf141e140fd878a 0xc361d983a28453 0xe2a1afc3cd073d 0xe4c1c4438b8726) (w 0xd9e1eb83668713 0x21c9c3d7072d 0xe441b4400187ae 0xe061c8838086d3)))))) (q (q (q (q (q (w 0x75e10a81d703dd 0x7c20f7c3f7000d 0x7400341f1843a 0xe461fa8006843b) (w 0x1a1cbc3e9000d 0x1004003439f881a 0xe8e1f380068743 0x1a1d9c403000d)) (q (w 0xf9400343c387e2 0xf362058006878b 0x1a1ebc3fd000d 0x2340d143e5880a) (w 0x5440ab81bd008e 0x9e013804c82a3 0x106a1f3c1c9033d 0x106211ec23d0492))) (q (q (w 0xf1211ec23d0482 0x5d2120c3d7048e 0x61c0e9856100e2 0x28c03a42498372) (w 0x137415984468147 0xfd60c9816687d3 0x85610a836103ad 0xd8618f83830781)) (q (w 0x4a1c1c14b063d 0x7da07cc0fb01f2 0xb7418f41f78046 0x1e4010801287ef) (w 0xaec08a401380fe 0x2bc03f43fd8046 0x9c401f44018042 0x3dc088426d84da)))) (q (q (q (w 0xa540a283148807 0x60c19d44058526 0x111e160828a8817 0x1ca28ec3db0635) (w 0x15a60b981770152 0x5dc028806900f5 0x44c06380f702d2 0x33c142407b822a)) (q (w 0xbcc23882068ad7 0xd9403d456d85fa 0xdcc2b1407b8712 0x158e19684d686e7) (w 0x5ea0f1c1e3078d 0xb7c142417b839e 0x3b406e83cc839f 0x3b40b142df88ca))) (q (q (w 0x44c0a0831c878f 0xf4c1c48023044a 0x44e0a383cf0452 0xc761a3835309c9) (w 0x592232c17d02cd 0x32414244e582fa 0x15be19484688193 0x81a08ac1490229)) (q (w 0xdf406a41498996 0x33600f80cc81ab 0x3cc07780e107d5 0x3521bec16501df) (w 0x4fc08740d586ba 0x27c13d413f8282 0x514084409d813a 0x42614a8293013f))))) (q (q (q (q (w 0xeba0a0c2ed0ad5 0xb8c2b5427b86ee 0x5d4083854485c7 0x15160c382a702e6) (w 0x7e00f805500fd 0x15606f80f1000d 0xc6a2b8c18302cd 0x15c2aa457385ce)) (q (w 0x15de11682888aeb 0x9b410a81db03e9 0xb5c2bb41db84de 0x9f20fac293080a) (w 0xf6413c427d844a 0xcb425443d9867e 0x148a2bcc49f0692 0x344142457b858e))) (q (q (w 0xb0419d457d85ca 0x2d402d80848aff 0x160e02881668b03 0x11a188c2bf0621) (w 0xa1a2c2c0b70162 0xe540ef458781a2 0xc8c254435d86ba 0x12940da84a7068e)) (q (w 0xe3c0b043958af2 0x11c0388178871f 0x65c0ad8153054e 0x5e6112827882a7) (w 0x1fa13cc3290905 0x142a253c023048a 0x87414a450b8992 0x14522c4c0eb01b6)))) (q (q (q (w 0xa5400e81f104a6 0x94e164833b0206 0x13e228ac10502ed 0xa122c5c34906aa) (w 0x95c045458d8536 0x95e1a784e28117 0x13da2c7c35509a9 0xf922c8c355069e)) (q (w 0x1a2c9c0d901ce 0x6c0bb459580ce 0x39c1e645978032 0x2a40b9459981b2) (w 0xb9c2c640a982ee 0xcb423940d381a6 0x4040e381728b37 0x16760dc8172838f))) (q (q (w 0x7d200ec01d03e1 0xf6c29e41f183e2 0x76a069c2e701a6 0x9fc183830b015e) (w 0xd7c11483b10632 0xf741ef83e104e2 0x914172833f07b2 0x1112057c2ad044a)) (q (w 0xb1414a41db865a 0x8a6031851883eb 0x14620fac10303e9 0x81a075c0db01d6) (w 0x4940cf4271899a 0x30e061810a860f 0x42e04d8035073d 0x81a185c5790949))))))) (q (q (q (q (q (q (w 0x127410343198992 0x5e00b821486bf 0x94a0f1c2fb03c5 0xb142c4418d831a) (w 0xd760ea835c842b 0x44a10bc21704d9 0x63c29341138576 0x65c014808284db)) (q (w 0xbc418782da87b7 0x61c0ba42f18256 0xbec177814887bf 0x2dc018809a8293) (w 0xc26184851c8063 0xa120d1c1bb0345 0xa121f0c2b9074a 0x12961e48445876a))) (q (q (w 0x774000837f0029 0x163414380c9028e 0xe241da83fd0222 0x8c2a583d30792) (w 0xd8c1fe40018572 0x85a088c2b90a96 0x12ea0a7c14f028e 0x12da0eec4e7056a)) (q (w 0x7760ee82af0576 0xdb210bc301040d 0xbd410b428781ba 0xff41128360842f) (w 0x37c180854e86c7 0xcb4197848a86ff 0x6fc29ec4990a3b 0x153e093819f0372)))) (q (q (q (w 0x1626196832b09a5 0x13a427a82e509f5 0x14b6296844e8b3f 0x168627e832f0929) (w 0x16322d1c1890b39 0x84427a43098612 0x148c00e458d889a 0x169e0c7851a8b4b)) (q (w 0x12222d4c19302c9 0xc8c266422b8456 0x37407681ee8b57 0x16b619684c483df) (w 0x13122d7c06508c9 0x6040b344c58666 0x7be0f784e48b63 0x13322d9c0bf0ad1))) (q (q (w 0x74a2d6c5ad0692 0x16aa2dac187016a 0x132c2d684c9068e 0x122626284888997) (w 0x242262c1910a1d 0x1332022c045033a 0x88419183290456 0x80c022835f043e)) (q (w 0x1162d684c9040a 0x6b423881ef08b1 0x132c2a4849d0352 0x5ca022c489008a) (w 0x9ac27d41ef830a 0xabc2b54203886e 0x58210fc2e7040b 0x34415782e5071a))))) (q (q (q (q (w 0xe2420185a282c3 0xa140d483bb0616 0xa52110c0d105ca 0x169429181f10036) (w 0xd5426982c10afe 0xcac1a1851d0312 0x8ae1918563065a 0xd7e196834f09b1)) (q (w 0x884011857b0965 0x122c2688189055e 0xcbc195832309a6 0x163c196822b06be) (w 0xcb419184d7065a 0xcac269818d03b6 0xcb426b851d065a 0x114103418d8646))) (q (q (w 0x81e0c6849883b7 0x7ae03181eb0469 0x81e0c48349040d 0x4dc09d800d0135) (w 0x24404b413b806e 0x119c0d984fe8457 0x13cc19884da86bf 0x11e0228046871b)) (q (w 0x1b20dec0450379 0x1140e5406d808a 0xa9e02282a68397 0x542124c0450491) (w 0x1142b04151808a 0x11c6022854488b3 0x54a244c0450b09 0x11410b4153808a)))) (q (q (q (w 0x12760228536842f 0x76a022c0450399 0x6341c641cd83d2 0x1326103852283d3) (w 0x1324163834903d1 0x6341a784fe83d3 0x88427644c98692 0x162c1aa82bb03e2)) (q (w 0x1304011840d066a 0xcc427982070676 0xe7a0f8c18d09b6 0x155c138826903d6) (w 0xc2c21d854f0372 0xcd40d481b506be 0x6340f88339067a 0x13240f4818d08a6))) (q (q (w 0xd240c684990692 0xcc412984f283d3 0x6340f4820709b6 0xd2424c41e98692) (w 0x13f20f4c18d03d2 0x7c60c681e90a06 0x81e15e82b90975 0x886277833109ad)) (q (w 0x13620f3c1e70469 0xbd418c4253864e 0x4142b442f58602 0x134c18884d48603) (w 0xd1c27e440d803a 0xf9a229c18d03d2 0xc2c2318135826a 0xb0c0d481b307e6)))))) (q (q (q (q (q (w 0xc402343e78a2e 0x2342b3851904b2 0x153c2a48539067e 0x10dc185846307ba) (w 0x6a40d98051074a 0x5841578285036a 0xf9c274853f0b3e 0x13f40e2815f062e)) (q (w 0xc60f484fb031a 0x13bc018834b09e9 0x135c19984950662 0xc60f4818d09fa) (w 0xc6428c826903d5 0xc2c231854f0aae 0x6d40d481b3086e 0x135c1998495038a))) (q (q (w 0x7a412a818d09fa 0x114c27d803100ee 0x2ac00b403183d2 0xcfa00bc401094e) (w 0x2ae0f082590416 0xc4193818d09b5 0xc9c1a384d8831b 0x116a0f0c18d0062)) (q (w 0x6cc1f9849f026a 0x145c16185330352 0x5c0fb4135864e 0xc341e983650226) (w 0x2aa00bc4b307a2 0x7641cd82350726 0x8940fb81f903ae 0x1dc25982550046)))) (q (q (q (w 0x7a400b805100b2 0x14141408327064a 0xcdc1e8830d0792 0x63409a82470572) (w 0xc94269803103c2 0x103200bc031064e 0xc41938325026a 0xc9c192801709a6)) (q (w 0x133c0f0818d0062 0x134200bc031064e 0xcdc1e483b50afa 0x91c00b83270572) (w 0x1352055c03103c2 0x63405583270696 0x79c12040ab8062 0x153c25a8259046e))) (q (q (w 0x1174000833f066e 0x14c1ee83c90942 0xed40d481b300a2 0x15f41728161074a) (w 0xfa41a580d109be 0x2ac25683fb09ba 0x634018832900ee 0x12da000c01703c2)) (q (w 0x10e200bc2bd0566 0xd340f84031834e 0xccc26b40018002 0x14b2089c4950157) (w 0x76a000c1e90002 0x4d61f982f305fa 0x12da0b0c49d0681 0x12ea0c6c2b70556))))) (q (q (q (q (w 0x6360c684e70562 0x75e08181c503dd 0x7a426b8333092a 0x75c29941e18002) (w 0x60f8800103c2 0x884192832709a5 0x60f4800103af 0x78626c81a9093d)) (q (w 0x106a0f3c4b909f9 0xe320f4c425065a 0xcb426c41eb8b12 0x7c62b184fc83df) (w 0x5d40838071008d 0x72e2cb81cb02e6 0x7de17d82ef0631 0x116a0f7c1ef09fd))) (q (q (w 0x9241af8221865a 0x168c00d84710176 0x14f40d481b30af2 0xd3c0f7800103d2) (w 0x7a61a481eb0692 0x7ae27c832d09a9 0x2ce05d80b3008d 0x44a0f7c1e903e1)) (q (w 0x40f48421030e 0x7b4078828e846b 0x118c22c81d2846f 0xf7c03884070366) (w 0x10841998495038a 0x72a120c00103d2 0x421082410176 0x125411a834709f6)))) (q (q (q (w 0x135c0f781e90666 0x6a418541cb83d2 0x7a40e581d683df 0x75e08181528397) (w 0x7a6193832309b5 0x420d42358396 0x8d2000c1cb064e 0x2d41244241868e)) (q (w 0x6d40d9842f08b6 0x72c19384d903c2 0x40c385650482 0x72c2998235038a) (w 0x72e2cd84808003 0x39c28c41e18002 0x3cc28c423581b2 0x3b41eb424181c2))) (q (q (w 0x5cc0a180c284ab 0x62c0ba40c3833e 0xa0616683f28287 0x76a0a0c29d0281) (w 0x78e14081e305de 0x146209ac2c30269 0x3f41e7428580be 0x3cc070839681fb)) (q (w 0xa4c05f809e8563 0xaa425e409f852a 0x59a152c2a509de 0xb0c2974195832a) (w 0xbbe076816a859b 0xf1a17dc0ed0765 0x294047430d80ba 0x14ac17d8164811f)))))))) (q (q (q (q (q (q (q (w 0x67c04781a4814b 0x6560308194811f 0x5e6137823902f1 0xabc19f83b90b0d) (w 0x9540b541a585ca 0x95612c81788473 0xa3217dc32d085d 0x142428b438d858a)) (q (w 0x17407981628727 0xe6e070828a80bb 0x10f407680dd072d 0x36407383ea8773) (w 0xac2071c3b901c6 0x8d422740e981d2 0x33c1738308846b 0x3b406e85188563))) (q (q (w 0xee601480888613 0x14621e3c0e302c9 0x5221e7c09b006a 0x434152414985f2) (w 0xf6e05d83da854b 0x42a069c29b01a5 0xa74158410b8a9e 0xac617283e08537)) (q (w 0xbfa14dc14b0535 0xe041de42ff858a 0x18412081688703 0x1ce0508072877b) (w 0xf92050c0630789 0x19c1e643df80ce 0xf96031809a87c3 0xa8615082a30885)))) (q (q (q (w 0xf3a1f3c06707ad 0x19c28c43cf8a9e 0x8a611483ce87d3 0xfa1e7c54f08ad) (w 0xfe26184ab07f2 0xfe615780cf021d 0x110c22482cd0879 0xae415b82ab0896)) (q (w 0x153c11442cd853e 0xf5e2a783d68453 0x5ca119c2170465 0x52c1fc417382fa) (w 0x87e1d2821e87f3 0x68e24481250345 0xe7628b85470739 0xcfa1fdc54f0821))) (q (q (w 0x19c17742e185c2 0x4193847285df 0x11fc0d78428881b 0x104421680308823) (w 0x7ae1a481ea8063 0xf92208c1a30131 0x16cc1d943e5806a 0x594232800d00c2)) (q (w 0x157c21943b382fa 0xca42484425836e 0x109427844298766 0x117c21484ef069e) (w 0x52c06640a5814a 0xba61748382819b 0x13ba12dc25b067d 0x124405281930652))))) (q (q (q (q (w 0x6e42da40a58766 0x29400084788707 0x25604a81a2814b 0x20605980810a3d) (w 0x68e2ac827b0ae9 0x5ea10cc3810431 0xfc42cb801b0032 0xb5200dc3290033)) (q (w 0xafc052417b8522 0xb4e14882d2857f 0x292149c2930149 0xa5c0524295852a) (w 0xb0e16180a4852f 0x292163c2c70149 0xb2405242cb8596 0xb1616280a48593))) (q (q (w 0x292160c2c10149 0xc3c05241038206 0xc3e18980a485ab 0x292082c1050149) (w 0x145c0524107820e 0xe062a180a48627 0x2921d9c4470149 0x42405243f188e2)) (q (w 0xc4618880a48213 0x292212c57f0149 0x101405244298ab6 0x85610a80a4880b) (w 0x292178c2f10149 0xa440f34135826a 0x10be2ae80a483cf 0x292180c3010149)))) (q (q (q (w 0x145405241d783ae 0x27e04f80a48867 0xa92061c2910185 0xe3405242918522) (w 0xe361c980a4854b 0x29217fc2ff0149 0x154405241f583ea 0x2961ce80a48727)) (q (w 0xe7a00dc01b080d 0x6c00c8349065e 0x1c001c003000a 0x1e0a5831a800b) (w 0x661aa83390809 0xa3200dc3cf0905 0x6d423d431b8582 0x11e0018046873b))) (q (q (w 0x1b20dec0030379 0xc153406d8006 0x9260018248854f 0x11620a8c00302a1) (w 0xc1f843cf8006 0x156001805487e3 0x1402203c0030911 0xc0a944398006)) (q (w 0x116001804482a7 0x2ca21ec0030b29 0xc0eb40b38006 0x111e001852883af) (w 0xe321b5c00306d5 0xc284438d8006 0x29600180a48897 0x252208c0030821)))))) (q (q (q (q (q (w 0xc04040958006 0x2060d4847a8007 0x10ba229c071008d 0x6f40d0442f8316) (w 0x2ec0e0806c88b3 0xa9c03641c18166 0xb0c1f9445b8052 0x1760c0805c8587)) (q (w 0x152a0c0c2f90851 0x14c411c42f9857a 0x138c191831c8473 0xfce194848c863b) (w 0x95e18e825709c1 0x59a18ec44b0a25 0x10c21f3c52b07ce 0x10a612b81b70abe))) (q (q (w 0x64c21483e708b9 0x4cc046841087cf 0xcea099c151079e 0x6cc12b42c7858e) (w 0x2ec1f843cf88ba 0xee605d83b88823 0xf9c27085af07e5 0x6dc21883cf08ea)) (q (w 0x5a21e7c45d04ae 0x5fc0b443e782fa 0x5fe1eb83ce82d3 0xc3209bc151026d) (w 0x66c28841518322 0xf94183840687af 0x11d4177817e860f 0x10c20bfc3cf0002)))) (q (q (q (w 0x423a8065035e 0x8e412b817f0942 0x5fe1e7800108ea 0xa4c20282d70511) (w 0x95e1ab817e8473 0x292188c01d0621 0xd4c0bf40a58596 0x2e605c817e8597)) (q (w 0x5fa1a6c34d02fd 0x92c0bf426384c6 0xd4e1ac817e8497 0x9ca0bfc26502fd) (w 0x9d410d426584ea 0x9ce13a835a8437 0xc20f3c32b03cd 0x65c1dc4031833a))) (q (q (w 0x661a48018833b 0xe4213ac327007d 0xe413a435780ce 0x7f40fd803d0076) (w 0xcc401f427583fe 0x7ec01e803b0072 0x15c21acc1ff03fa 0x121c0c1830106ae)) (q (w 0x423781950666 0xd6401f8275098e 0x7ec01e803b0072 0xcda01cc1ff03fa) (w 0x52c088403b87a2 0xfe03d83d2807b 0x4a03dc2b70885 0xe41d340138072))))) (q (q (q (q (w 0x3e601c80f88223 0x2ba0c1c0390401 0x18429840398072 0x77c1cc8110815f) (w 0x77e1a385528223 0x7ee12384a5066d 0xb9415883dd067d 0x7fe00e829283fb)) (q (w 0x67a053c0a704c9 0x85418941bd837a 0x85613482708403 0x101c0dd8307073d) (w 0x42e10a854f0216 0x494106804d008d 0x3409d8009027a 0xdc04c808d073e))) (q (q (w 0x42c04a82710a9e 0x1202004c2150266 0x4dc076804d8002 0x241cf812b006a) (w 0x2cc04440098a9e 0x12a4004843a812b 0xcf40d481b506be 0x614081859c8013)) (q (w 0x42e13d827c8133 0x4ae234855f0855 0x12099c59902c9 0x157c213413781b2) (w 0x4f60ae81d28277 0x105c20783fb0141 0x4f60cb813c8143 0x108a047c0c1011d)))) (q (q (q (w 0xd020cbc4130352 0x7140f041bb84c6 0xfc210ac439085e 0x75c10a811d0052) (w 0xe7a0ebc18b0206 0x20c1ea800b0656 0x48407f816f0642 0xd2c1538029023a)) (q (w 0xc0c5815d027a 0x834147413d83ae 0x3c00580270436 0x5bc1698083000a) (w 0xa408e812101fe 0xc0c581d3054e 0x4f40eb824f066a 0x56c0e8806c8017))) (q (q (w 0x74a005c24b0016 0x62c0a18071008a 0xa141ed40038006 0x48407f816f0672) (w 0xa9c0e88029023a 0xe005818b0006 0x62c0a9845b0239 0x67422980848017)) (q (w 0x12007c0b30316 0xc00780ff00be 0x10ea001c00b0202 0xa9c0b8400b85f6) (w 0xc0c581190052 0x20c2908284801f 0x62c28f80b3001e 0x2cc007808704a2))))))) (q (q (q (q (q (q (w 0xb4a007c18b0a3e 0x10da013c51901b6 0x35c231805b0362 0x43411a851908fa) (w 0x2241aa8003001a 0x62c28840298316 0xc2c1a7803080bf 0x16c001800d026e)) (q (w 0x22402f811b0b46 0x47a018c0030316 0xa40188519004e 0x1c402281f303ae) (w 0x62c044800d001e 0x94422d81c10006 0x135c19881d6801f 0x13f2007c00f004f))) (q (q (w 0x62c1684029865a 0x3c1db80028063 0x126a02fc0270062 0x46c25f85a30352) (w 0x17c23683d7069e 0xc00780270062 0x3e0d384348007 0x9e07680dd0009)) (q (w 0x15a2001c003089d 0x113c00181850206 0x45c1f481688063 0x614054405f81fe) (w 0x113c022805f089e 0x17e0d984fa808b 0x135c02f83470051 0x11423e815508c6)))) (q (q (q (w 0xcac27e4029889e 0x1cc0ba4045838a 0xa40c2804503a6 0xe22780030062) (w 0x146c11a83e90751 0x119a014c44f031e 0x118c1a480318442 0x1b603383ea808b)) (q (w 0xb1a039c2c10511 0xb5c1d94083849a 0x2161498405013e 0x5aa01dc3750075) (w 0x31c2014087887a 0xc60e280308153 0x119427280bf00d9 0xc40b9800108aa))) (q (q (w 0x115a018c00108aa 0xc602280310652 0x252022c2d9052d 0xae0c880610056) (w 0x1492009c01f0025 0x38c1d4406d84c2 0xc24a4095821a 0xb9c1b083fc81af)) (q (w 0x3fe2d781de81c7 0x11f41a385af0b41 0x123a080c001069e 0x3fc08041178652) (w 0x4660a6822681ff 0x3fe07f840d0201 0x5ec08280450189 0x7940f68005003a))))) (q (q (q (q (w 0x112c145828f039a 0x3161a884ea808b 0xd3c1a381e70131 0x4060d383948133) (w 0x72a08dc5a50529 0xcbc234411d8692 0x4861a481e0823f 0x21209bc1590061)) (q (w 0xb5c14940858582 0x3960728030827b 0x50e1a4832d09fd 0xad40a5822501c5) (w 0xccc26c40e3819e 0xb3c14d84ea829b 0x62419d82c70b22 0x12fc126814d092e))) (q (q (w 0x6441de415388a2 0x37e06f803082ab 0xbd427d81b30061 0x4940de41598a16) (w 0x720aec0b7080e 0x5a608181f50402 0x106a0b7c52b0061 0x52c2b9417b864e)) (q (w 0x5ec1a784208317 0x7061d88254833b 0xf320e5c3290829 0x2be0c8830d015e) (w 0x11620e8c19d0845 0x10605180750082 0xea203ac1250061 0x28e2d383df0b26)))) (q (q (q (w 0xc4230815d03a5 0xca427a41258366 0xdb20ebc49303d6 0x6140eb41df8b26) (w 0x13dc0ef808083c3 0x49423d4081868e 0x204251855f037e 0x2060f0834709ee)) (q (w 0x13d4040832309f1 0x149c23d408183d6 0x10d40d581a70062 0x4960c784a30102) (w 0x3e2518081001d 0x3e007812508f5 0x28c040839d0869 0x3c04c81d68103))) (q (q (w 0x30a007c08109ee 0x8408a40818372 0x2660ab80308043 0xc2051c0f10061) (w 0x37401840c381da 0x3b609c803081bb 0xc2078c3030061 0x4bc0964037806e)) (q (w 0x3d609780f4822b 0xc2092c1270061 0xbdc0184035806a 0xce0198030824f) (w 0xc2096c5310061 0x155c018412f8a72 0x55e12480308273 0xc202ac0550061)))))) (q (q (q (q (q (w 0x83c01841ab86fe 0x786143803083bf 0xc20f2c2170061 0xbfc01841e78a9e) (w 0x7d6184803083d7 0xc2094c1290061 0xbc4018416182c2 0x83611980308403)) (q (w 0xc2107c2ef0061 0x8dc018415182a2 0x85e1368030842b 0xc2013c0270061) (w 0x574018421b8452 0xc6057803082bb 0x4b400280c302d5 0x8860f38004815f))) (q (q (w 0x6bc1854227841e 0x78401380868453 0x49e09381da810f 0x786057823102c1) (w 0x129a118c0270b51 0x12fa119c55904f6 0x3c2264235869e 0x9260d68450846f)) (q (w 0x6a40d682310239 0x7be19a81ee8497 0x93614482d50399 0x13fa12ac02702c9) (w 0x1440574263836e 0x9b62a0843684cb 0x55c19581070165 0x10b4004842b0b46)))) (q (q (q (w 0x8aa004c1b50366 0xfc402580490706 0x6dc1d14049816a 0x2240ab80250092) (w 0xfc408280710176 0x6a418585a30a6a 0x55a012c19b066a 0x9408e40498822)) (q (w 0xab422140258b62 0x9141b8807e8097 0x6409e83b280e3 0xd24005407f884a) (w 0x21600e80848017 0x8e2044c01d013d 0xb041aa85a5045a 0x2c136409f884a))) (q (q (w 0x2ce22584e48017 0x7e205dc061015d 0x83209ec2250486 0x10c01540ef81de) (w 0x6f404c80ec8057 0x86400a4043824a 0xfe409f82e30192 0xf4c1e48389076a)) (q (w 0x8c200ac2e7019e 0xfd427e4099836e 0x98a076c00b00ca 0x3b427e8231069e) (w 0x21e043800a81db 0x3b205cc0b90015 0x19400540ed8a06 0x136076804c80cb))))) (q (q (q (q (w 0x46a076c17f0015 0x2a092c1030592 0x49a07fc1b101fe 0x16c00540f181e2) (w 0x4fe0f7811c824f 0xc2c00580410b01 0x66c19a824b036a 0x22020c195023a)) (q (w 0x1040b6802500b6 0x1341958195023a 0x50c26c400984a2 0xfc2004c34f0012) (w 0xd3c12440258056 0xae19a830b0462 0x594033808f072d 0x64c01581670abe))) (q (q (w 0x113c19484408057 0x15ba020c17d0056 0x408f405b8002 0x23e08e847c80cf) (w 0x114427580a5097d 0x29615c82ab056e 0x9203bc0770479 0xca424b4025849e)) (q (w 0xaa415084ba823f 0xad42744143821a 0x55e0ee8355097a 0x7a40ab835503ed) (w 0x65612681fe82ff 0x2c0d4821b0615 0x5fc0ca419b836a 0x55c14c83550522)))) (q (q (q (w 0xaec27a417f83d2 0x6240424195897a 0x50c0ca810d013e 0x2160f4815702fe) (w 0x134204fc0550625 0x6cc0a94143865a 0xd3c0478143013e 0x43415182af0326)) (q (w 0x148c0f981e9009a 0x75a04fc299010a 0x27c0c4814386aa 0x21604282990a46) (w 0x6a40cd815d0615 0x23a04fc00b011e 0x16bc005415d8366 0x2140f481f082ff))) (q (q (w 0x66e0fb8280810b 0x75e105820907b1 0xe8204dc09b0015 0xd2400440d981b2) (w 0xa8c12083128013 0xc420eec4f5032a 0x7740cd81e98522 0x7a4042419b810a)) (q (w 0x564161408583c6 0x2140ca84f50546 0x107a042c19b011e 0x8820acc42106aa) (w 0x55a0cac00b00c6 0x3c2c64017802e 0x55e11881f4801f 0x1fa0c5c2af0315))))))))) (q (q (q (q (q (q (q (w 0x754088407f8582 0x10e06f80428223 0x23a09ec2b70279 0xae4003419b8ade) (w 0x29614f80a4800f 0x1320eac25d03ad 0xd1c02641d78692 0x78e1a5804c83bb)) (q (w 0x1320e4c1c90099 0x6fc02641c5838a 0x7a6187804c837f 0x1320f7c34d0099) (w 0xd0c18a404d868a 0x7ce1a1827283e3 0x2a046c08d0015 0xdc00541f584d2))) (q (q (w 0x7de135800a806f 0x2a05ac0b50015 0x18c00540b7816e 0xd601a800a80c7) (w 0x2a019c0330015 0x25c00540b18162 0x7c416b839a8017 0xa541498109028a)) (q (w 0x9f204bc2c106aa 0xed41d781cf029e 0x8cc1b7837704be 0x15c056857506e6) (w 0x91401180d1055e 0x1360e4804c828b 0x6dc0a7c06502cd 0x13405381a0839f)))) (q (q (q (w 0x8fc037404d8392 0x2e048800a80df 0x442048c1f70681 0x146c1f040a78412) (w 0x68619484fa8223 0x58a0e4c00108fd 0xb5c00c416385be 0x2427d41f18526)) (q (w 0x2412984fa83f3 0x4f407e82f883ff 0xab425e40fd8046 0x3e0c6800f09d2) (w 0xe8201dc03b003d 0x362061c0c301ba 0x26427540d981ce 0x2660c9814f069e))) (q (q (w 0x592006c00d02cd 0x11a06ec1b70186 0x53a046c459011a 0x84422440dd81ba) (w 0x7d401b809a81cf 0x4f610783a0806f 0x264274817d022d 0x107206ec0dd022f)) (q (w 0x3407a414f898a 0x10cc19581c4801b 0x1a407c848f02e2 0x340b3805100f2) (w 0xec087802101ee 0x131420e8247015a 0x36422482110296 0x139c2578165018e))))) (q (q (q (q (w 0xe241b2809909d2 0xcda006c11707a6 0x13a40c7802181ce 0x84419b40798132) (w 0x59406c802081cf 0x3404c84e900f2 0x86123814e801b 0x3604c84e9001a)) (q (w 0x3600680dd0189 0x264274802101cd 0x5440b783a08043 0x35408740798322) (w 0x15340a380fb00d6 0x2f409680510026 0xe2409e801f02be 0x123c01083d306ca))) (q (q (w 0x91c25783ff09ca 0x112403c841d015a 0x13ac2738217059a 0x264274800d01ba) (w 0x13ac1a8800d0186 0x45c0b3400d81ba 0x13ac165800d00ca 0x423b400d81ba)) (q (w 0xd4002400d801a 0x74a009c09b03ce 0x71c04680b702b6 0x8605681a2803f) (w 0x3400b804b046d 0xd6043808e802f 0x12e11880bb0841 0x1ae09581930929)))) (q (q (q (w 0x124a03cc1b1011d 0xa0a046c49506aa 0x96c13f82e1014e 0x26e03284468133) (w 0x29e0ee81b708fd 0x23c0eb81dd00bd 0x131405dc32500bf 0xae015844e817b)) (q (w 0x7a061c0ff011d 0x26a00fc1bf030a 0x57c035409b831e 0x3160eb802880d7) (w 0xda409880cd0059 0x6fc0cf81830246 0xc7c18583050446 0x6b412d818b0232))) (q (q (w 0xe2c1c483dd0782 0x6dc0a583bb074a 0x13ec2cf84f50282 0xa740eb84b10842) (w 0x340f180c5019e 0x77405d80bd03de 0x7c02d402d864a 0x11fc21f81ad08d6)) (q (w 0x7e02f800103ba 0xca413b8015066d 0x7f41e082e9000e 0xacc06782ed043e) (w 0x7c0f1847b000f 0x7bc00681dd08fe 0x56000805f005a 0x5600a8001014d)))))) (q (q (q (q (q (w 0x63c099401f8136 0x7c00a81b700bf 0x131400a401f83ba 0x1040db813a8137) (w 0x540ee801f08a2 0x13ec1aa84f6803f 0x78c0eb84f4814f 0x78c0ee84f68177)) (q (w 0x26c0fd841e817b 0xbb400f82b3019e 0x78c0f780bd001a 0x77427d409b8176) (w 0x75c05540bb83ae 0x2f6032846500d6 0x31621083630979 0x2ec0db80bd0029))) (q (q (w 0x108c1238384817b 0x7140b981ff01ee 0x5419481dd092e 0x52c00682af019e) (w 0x7bc04d80bd003e 0x7c04d80bd000e 0x1e0f7800d005a 0x722005c0330015)) (q (w 0x44404a401583ba 0x540ee8451031e 0xc4211401f800e 0xb6003801503ba) (w 0x8c427d817d023d 0xc403281628063 0x25611881a08067 0xcc05685830a99)))) (q (q (q (w 0x125c0e2817500d2 0xb41238031012a 0x77427d801f0566 0x7bc00680150462) (w 0x40474015800e 0xa016c40d003f 0x66422040318312 0x256206808e8067)) (q (w 0x26e00380870059 0xb402584c502f5 0x8c401440bd800e 0xf1c0c78040819b) (w 0x8a2020c007005a 0x77c18540cf837e 0x2bc11883e9035e 0xb400a809b019e))) (q (q (w 0x55c27240cf800e 0x24c027808a81ab 0xeac1b38379005e 0x27404c82eb0426) (w 0xd942aa84010a9a 0xec1da83d306f6 0x9841e48505035e 0xec403680ad0a0e)) (q (w 0x91c159833707a2 0x156404c402f84ca 0x2b401d802f05ca 0x14141d8809b04c2) (w 0xcdc1e483d1076a 0x10406782470566 0x1c00a802d017a 0x13d2003c00d03de))))) (q (q (q (q (w 0x29c2c8801586a2 0x1a017c08f0366 0xbe017803b8646 0x1a020c351014d) (w 0xcbc046404f865e 0x1c017806508ca 0x10602081b7005f 0x10427a834f014d)) (q (w 0x1c191802f036e 0xc60188032805f 0x19423280ab00d5 0x7c03283f5003e) (w 0xb2c12b84fa8067 0x1ae03c80328083 0xa6c006406d8052 0x1c017806d0117))) (q (q (w 0x9418083e880db 0x13c24a817d08ca 0xca012c06b00da 0xd3c02f406d836e) (w 0x94035802b00bf 0x1c045802e80d7 0x20c0c980788117 0x1ac04580250066)) (q (w 0xa4061402580da 0xed4102403389f6 0xcc0a5831f077e 0x12f41128317001e) (w 0x3401782e7004a 0x6cc007c4fb0596 0x167405f83e88067 0x12540be846509ca)))) (q (q (q (w 0xc2c019808f009e 0x532007c00f035a 0x40c08d40338186 0x894069812480d7) (w 0x30c22884bf092e 0xbc00680330062 0x3c0478025000e 0xc60ae800f04ae)) (q (w 0xc4015805f001d 0xce0c981ce8057 0xae0158031001e 0x9600780250469) (w 0x74401780e30019 0xac0078009004a 0x23a012c00f04ae 0x9400781b30066))) (q (q (w 0x89c007c0070646 0xae03a81bc804b 0x125a017c0630785 0x3c0b04031829a) (w 0xde01b81da8067 0x10202fc2cb09f5 0xcbc24b40418076 0x1b6007808680c7)) (q (w 0x23a03ac1b50081 0x8a401d8075004a 0x4a012c0410076 0x1040d4830b032a) (w 0x23c05c800f01da 0x9601d802500da 0xb9419f838f07c5 0x7e42114041801a))))))) (q (q (q (q (q (q (w 0xc6410081f280db 0x1c025806680eb 0xca025c03b001e 0x70c005403383ee) (w 0x7cc09b81d3054e 0x61c09380490012 0x3c0128007016a 0x2dc09780468017)) (q (w 0x6e409c80370162 0x119420981a9082e 0x65c0504037801e 0x108c007803700ca) (w 0xcac019804b0016 0x1d4185400b800e 0x3c04f81a903ea 0xde0af8025000e))) (q (q (w 0x322009c00f0025 0x7541ee835d074a 0xcfc01c805300b2 0x940038041034a) (w 0x3415782e501a2 0x2dc01580468073 0xe412c80130162 0xbc245823b04de)) (q (w 0xc2c02783ef0036 0x94003800f0352 0xd401b81430016 0xcac003400b801e) (w 0x1a005c0310016 0x3c00580cd00ce 0x1ac00b400b8076 0x4e04183550532)))) (q (q (q (w 0x3c00180cd0241 0x5e0c480828007 0x3c00580d5003d 0x482005c0330076) (w 0x6e258800f0462 0x44a005c00b0076 0x7e01d800f0462 0x19a015c1790835)) (q (w 0x1a00fc007003e 0xa017c03b0ac6 0x40400540038076 0xec00780d5011e) (w 0x51425f4031803e 0x940da8409014e 0x35404780030016 0xec0078007003e))) (q (q (w 0xeb40154033801a 0x1b41728261088a 0x9401981590832 0x23c00180d10016) (w 0x24006800f01aa 0xbc0c48013002e 0xd3c003803b003e 0x2040184007805e)) (q (w 0x6240038003021a 0xec00d801f005e 0x1e032836b0007 0x2e10a80430009) (w 0x6dc05780ef0005 0x3e02d800d800e 0x832009c1b7015d 0x6dc00183e901c2))))) (q (q (q (q (w 0x3c04780070026 0x1c08f84fa800f 0x2e0058002800f 0xa007c0550005) (w 0x5a40014013871a 0x13940748002802f 0xdf40db817e8037 0xa00fc00302fa)) (q (w 0xa2c0014025851e 0xbe0f680028057 0xa018c2fd0005 0x3cc001403381c2) (w 0xde06d8002806b 0xa01cc28d0005 0x151c001403b85e6 0x10e2b680028083))) (q (q (w 0xa023c50b0005 0x52400140498356 0x13e09a80028097 0xa029c1cd0005) (w 0x15dc00140558a1a 0x16e225800280b3 0xa033c31b0005 0xb04001406b854a)) (q (w 0x1d61d9800280db 0xa040c2bf0005 0xe0400140838626 0x22e1c98002810f) (w 0xa046c2c50005 0x17400140938302 0x26618e800280bb 0xa022c0450005)))) (q (q (q (w 0x3ac001409b8586 0x1ce0398002813b 0xa04fc0df0005 0x85400140a183ca) (w 0x2be0aa80028157 0xa058c1eb0005 0x28c00140b581ca 0x1fe03f80028147)) (q (w 0xa059c0b30005 0x25c0014085810a 0x1c00f80948007 0x12e025809a803f) (w 0x1440bb80a907cd 0xe2403e855500d2 0x2b417c83d306ca 0x1a601182bd02fa))) (q (q (w 0xd601780350071 0x108c03b806906a5 0xcc1e64039897e 0xe4030803387ce) (w 0x5fc040804b006a 0xfc17c40358036 0xca01cc0770046 0xe4211806100ba)) (q (w 0x2940a58013097e 0x5f412a803509ee 0x25400f84fb0036 0x4a40ed4007800e) (w 0x1fc21c80028027 0x1b40c985a503ae 0xc04c840a8007 0x1c08e800380da)))))) (q (q (q (q (q (w 0x6e103807a800f 0x8da000c001000d 0x2003c2070036 0x3f423d401b867a) (w 0x7e21f841308da 0x3c4012822f02c1 0x2b402b80708067 0x8c00a825903ee)) (q (w 0x113c25e808f02c2 0x9c191842100be 0x3c4058809b0066 0xec02940158036) (w 0x4035808d0056 0x23402083ec804f 0xae07f80370872 0x9a019c0ff08d1))) (q (q (w 0x9e00080150056 0x52c0ec83f70049 0xbe41e5822501fa 0xca422084850926) (w 0x40498007002a 0x1e0e580270106 0x54013c3290065 0x1e003805b0002)) (q (w 0x76a015c0430681 0x1c16540338076 0x11c04d40078002 0xde023808a806b) (w 0x52c101853b0189 0x113c03c80850196 0xda01cc08f09ea 0x6c01a8039013a)))) (q (q (q (w 0x1c0008351002a 0x1bc056810a806f 0x9bc0b5805100ca 0x9141a884f509ae) (w 0xa401a84bd0046 0xe1c0e084d68047 0x31c06283fd0a76 0x52c01a84bd0046)) (q (w 0x5401b8029010a 0xd4427a8421092a 0x6ea00ac0070002 0x40038015008e) (w 0x5600d811e800f 0x52011c0310065 0x2ea00ac00703ba 0x1e00d8015000e))) (q (q (w 0x124082809f0025 0x8bc00780248027 0x92007c16101e2 0x11ec0ec803d018e) (w 0xd4421f846d003e 0x24a00ac19d0166 0x6e00b804500b6 0x3c00b809b0029)) (q (w 0xb2c0008023000e 0x400780ff0002 0x24412c8020801f 0xcf4078816100be) (w 0x12f404784f501fe 0x35c01a80b306a2 0x5b4000819d001e 0x8c00d4007800e))))) (q (q (q (q (w 0x2ac0098004801f 0x169403f40138142 0x5603680b50332 0x5e01780a300cd) (w 0x1b40f3821d0211 0x18a00ac017002a 0x1c00a8003027e 0x440438004802b)) (q (w 0x1d4044807500e6 0x16003806d0136 0x6642d281f10675 0xaec1b1401780da) (w 0x1144065814b02a6 0x95c08e8335014e 0x6cc001801705ba 0xc08e8015000a))) (q (q (w 0x1600381d7000e 0xa4c00c82d700b1 0x1b40c485a50676 0x1404f83c4802b) (w 0x1cc03a8011002a 0x108c08e81b3000e 0x1c0018015000a 0x440d980a08023)) (q (w 0x47400a80050846 0x1a001c0070006 0x66a001c003069e 0x3c4005400583c2) (w 0x1c0d38278800f 0x158c00280f10122 0x16009800103ba 0x1400184c5004d)))) (q (q (w 0x13c00040078002 0x407f802a8017 0x13408a4011800a 0xb6c14b80c1020e) (w 0x8c0ed805503d2 0x740008267000a 0x1c00583230022 0x3e00780008017)) (q (w 0x1c007800b0595 0x30c00040078002 0xa000c007000a 0x240008007015e) (w 0xe19280018006 0xb2000c32b0001 0xc05d4005801a 0x1000a))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2444692 : (runProg 5 (evenMask 217) (s2444692,get4 s2444692 0) p2444692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h58 h59 h64 h73 h96 h105 h107 h109 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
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
  have good : Claims4 f s2444692 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R Z1888 u5 5) 37),Z3928,(R (R u1 Z18 1) u5 5)⟩,⟨Z579,Z2541,Z4033,Z579⟩,⟨Z948,Z2798,Z948,Z948⟩,⟨Z1423,Z3506,Z1423,Z1423⟩⟩,⟨⟨Z158,(R u101 (R u71 Z2000 71) 101),Z3957,Z158⟩,⟨(R u71 Z736 71),Z2653,Z4058,(R u71 Z736 71)⟩,⟨Z1022,(R u128 Z2902 128),Z1022,Z1022⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3656,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z2233,Z3982,(R u71 Z320 71)⟩,⟨(R u65 Z843 65),Z2675,Z4113,(R u65 Z843 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u96 Z1584 96),Z3828,(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩,⟨⟨(R u106 Z482 106),Z2345,Z4013,(R u106 Z482 106)⟩,⟨Z899,Z2758,Z4150,Z899⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3328,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R Z1737 u42 42),Z3878,(R Z1737 u42 42),(R Z1737 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1906 37),Z3935,(R u65 Z63 65)⟩,⟨Z598,(R (R Z2588 u113 113) u122 122),Z4040,Z598⟩,⟨Z964,Z2811,Z964,Z964⟩,⟨(R u96 Z1427 96),Z3515,(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z184,Z2034,Z3962,Z184⟩,⟨(R u71 Z748 71),Z2657,Z4064,(R u71 Z748 71)⟩,⟨Z1056,(R u59 (R u57 Z3003 57) 59),Z1056,Z1056⟩,⟨(R u30 Z1507 30),Z3670,(R u30 Z1507 30),(R u30 Z1507 30)⟩⟩,⟨⟨(R u71 Z361 71),Z2243,Z3993,(R u71 Z361 71)⟩,⟨Z868,Z2682,Z4127,Z868⟩,⟨Z1194,(R u128 (R u96 Z3297 96) 128),Z1194,Z1194⟩,⟨Z1592,Z3859,Z1592,Z1592⟩⟩,⟨⟨Z493,(R u106 Z2373 106),Z4017,Z493⟩,⟨Z905,Z2768,Z4155,Z905⟩,⟨(R (R Z1338 u89 89) u122 122),Z3380,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u106 Z1755 106),Z3900,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1940 101),Z3941,(R u65 Z71 65)⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z2594,Z4045,(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨(R Z994 u28 28),Z2837,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u96 Z1432 96),Z3613,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z284,(R u106 (R u105 Z2150 105) 106),Z3973,Z284⟩,⟨(R u96 Z787 96),Z2661,Z4097,(R u96 Z787 96)⟩,⟨Z1099,(R u59 (R u57 Z3013 57) 59),Z1099,Z1099⟩,⟨(R u30 Z1517 30),Z3762,(R u30 Z1517 30),(R u30 Z1517 30)⟩⟩,⟨⟨Z440,(R u106 Z2265 106),Z3997,Z440⟩,⟨Z879,Z2693,(R Z4141 u107 107),Z879⟩,⟨(R u96 Z1210 96),(R u128 (R u96 Z3305 96) 128),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z3863,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩⟩,⟨⟨Z525,Z2392,Z4024,Z525⟩,⟨Z909,Z2783,Z4160,Z909⟩,⟨(R Z1388 u89 89),Z3434,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R (R Z1813 u97 97) u107 107),Z3906,(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u7 Z1974 7) 37),Z3948,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z702 u94 94),Z2647,Z4049,(R Z702 u94 94)⟩,⟨Z999,(R Z2880 u64 64),Z999,Z999⟩,⟨(R u96 Z1438 96),Z3635,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u7 Z306 7),Z2228,Z3978,(R u7 Z306 7)⟩,⟨(R u96 Z800 96),Z2665,Z4109,(R u96 Z800 96)⟩,⟨(R Z1124 u94 94),(R u128 Z3095 128),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u96 Z1580 96),Z3780,(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨Z454,Z2329,Z4007,Z454⟩,⟨Z892,(R u101 Z2742 101),(R Z4145 u107 107),Z892⟩,⟨(R u96 Z1223 96),(R u128 (R u96 Z3310 96) 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1712,Z3874,Z1712,Z1712⟩⟩,⟨⟨(R Z569 u28 28),(R Z2456 u64 64),Z4029,(R Z569 u28 28)⟩,⟨Z919,Z2790,Z4164,Z919⟩,⟨(R Z1392 u123 123),Z3443,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z1844,(R Z3923 u107 107),Z1844,Z1844⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1889 101),Z3930,(R u65 Z19 65)⟩,⟨Z593,(R (R Z2562 u49 49) u58 58),Z4034,Z593⟩,⟨Z952,Z2799,Z952,Z952⟩,⟨Z1424,Z3510,Z1424,Z1424⟩⟩,⟨⟨Z161,Z2025,Z3958,Z161⟩,⟨(R u71 Z742 71),Z2654,Z4061,(R u71 Z742 71)⟩,⟨Z1023,(R u59 (R u57 Z3000 57) 59),Z1023,Z1023⟩,⟨(R (R Z1497 u94 94) u125 125),Z3658,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z2240,Z3987,(R u71 Z321 71)⟩,⟨(R u65 Z849 65),Z2676,(R Z4116 u107 107),(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z3211,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u96 Z1585 96),Z3829,(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩,⟨⟨(R u106 Z484 106),(R u106 Z2367 106),Z4014,(R u106 Z484 106)⟩,⟨Z901,Z2760,Z4151,Z901⟩,⟨(R (R Z1335 u89 89) u94 94),Z3335,(R (R Z1335 u89 89) u94 94),(R (R Z1335 u89 89) u94 94)⟩,⟨Z1750,Z3879,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u37 Z1911 37),Z3936,(R u65 Z66 65)⟩,⟨(R Z625 u5 5),(R (R Z2589 u113 113) u122 122),(R Z4042 u107 107),(R Z625 u5 5)⟩,⟨Z966,Z2815,Z966,Z966⟩,⟨Z1428,Z3534,Z1428,Z1428⟩⟩,⟨⟨Z185,Z2058,Z3963,Z185⟩,⟨Z765,Z2658,(R Z4087 u107 107),Z765⟩,⟨Z1058,(R u59 (R u57 Z3010 57) 59),Z1058,Z1058⟩,⟨(R u30 Z1508 30),Z3690,(R u30 Z1508 30),(R u30 Z1508 30)⟩⟩,⟨⟨(R u71 Z366 71),(R u106 Z2262 106),Z3994,(R u71 Z366 71)⟩,⟨Z875,Z2683,Z4129,Z875⟩,⟨Z1195,(R u128 (R u96 Z3299 96) 128),Z1195,Z1195⟩,⟨Z1597,Z3860,Z1597,Z1597⟩⟩,⟨⟨Z496,(R u106 Z2374 106),Z4018,Z496⟩,⟨Z906,Z2770,Z4156,Z906⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3384,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R u106 Z1756 106),Z3902,(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u7 Z1962 7) 37),Z3942,(R u7 (R u1 Z99 1) 7)⟩,⟨Z674,(R (R Z2641 u113 113) u123 123),Z4046,Z674⟩,⟨(R Z995 u28 28),Z2843,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u96 Z1433 96),Z3620,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z287,(R u106 (R u105 Z2152 105) 106),Z3975,Z287⟩,⟨(R u96 Z790 96),Z2662,(R Z4106 u107 107),(R u96 Z790 96)⟩,⟨Z1105,(R u59 (R u57 Z3015 57) 59),Z1105,Z1105⟩,⟨(R u30 Z1518 30),Z3763,(R u30 Z1518 30),(R u30 Z1518 30)⟩⟩,⟨⟨Z443,Z2269,Z3998,Z443⟩,⟨Z882,Z2694,(R Z4142 u107 107),Z882⟩,⟨(R u96 Z1213 96),(R u128 (R u96 Z3306 96) 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z3864,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R (R Z2430 u107 107) u109 109),(R Z4026 u107 107),(R (R Z541 u73 73) u107 107)⟩,⟨Z910,Z2784,Z4161,Z910⟩,⟨(R (R Z1389 u89 89) u123 123),Z3436,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z1818,Z3916,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u71 Z1988 71) 101),(R Z3952 u107 107),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z704 u94 94),Z2648,Z4053,(R Z704 u94 94)⟩,⟨Z1000,(R Z2881 u64 64),Z1000,Z1000⟩,⟨(R u96 Z1439 96),Z3644,(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u7 Z315 7),Z2230,Z3979,(R u7 Z315 7)⟩,⟨(R u96 Z801 96),Z2666,Z4110,(R u96 Z801 96)⟩,⟨(R Z1126 u94 94),(R (R Z3102 u122 122) u123 123),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u96 Z1581 96),Z3783,(R u96 Z1581 96),(R u96 Z1581 96)⟩⟩,⟨⟨(R u106 Z479 106),Z2332,(R Z4009 u107 107),(R u106 Z479 106)⟩,⟨Z894,(R (R Z2748 u113 113) u125 125),(R Z4146 u107 107),Z894⟩,⟨(R u96 Z1225 96),(R u128 Z3311 128),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1724,Z3875,Z1724,Z1724⟩⟩,⟨⟨(R Z570 u28 28),(R Z2458 u64 64),Z4030,(R Z570 u28 28)⟩,⟨Z922,Z2791,Z4165,Z922⟩,⟨(R (R Z1393 u89 89) u123 123),Z3458,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u37 Z1873 37),Z3925,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u101 Z1896 101),Z3932,(R u65 Z26 65)⟩,⟨Z595,(R (R Z2563 u49 49) u58 58),Z4038,Z595⟩,⟨Z958,Z2807,Z958,Z958⟩,⟨(R u96 Z1425 96),Z3512,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z178,Z2028,Z3959,Z178⟩,⟨(R u71 Z745 71),Z2655,Z4062,(R u71 Z745 71)⟩,⟨Z1051,(R u59 (R u57 Z3001 57) 59),Z1051,Z1051⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3663,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z2241,(R Z3991 u107 107),(R u71 Z331 71)⟩,⟨(R (R Z859 u89 89) u113 113),Z2677,(R Z4117 u107 107),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1174 71),(R (R Z3263 u123 123) u125 125),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u96 Z1586 96),Z3830,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨(R u106 Z485 106),(R u106 Z2368 106),Z4015,(R u106 Z485 106)⟩,⟨Z903,Z2764,Z4152,Z903⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),Z3339,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,⟨(R u106 Z1752 106),Z3896,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1934 101),Z3938,(R u65 Z69 65)⟩,⟨Z628,(R (R Z2591 u113 113) u122 122),Z4043,Z628⟩,⟨Z970,Z2832,Z970,Z970⟩,⟨Z1429,Z3568,Z1429,Z1429⟩⟩,⟨⟨(R Z269 u5 5),(R u106 (R u105 Z2145 105) 106),Z3964,(R Z269 u5 5)⟩,⟨Z771,Z2659,Z4089,Z771⟩,⟨(R Z1070 u69 69),(R u59 (R u57 Z3011 57) 59),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u30 Z1509 30),Z3759,(R u30 Z1509 30),(R u30 Z1509 30)⟩⟩,⟨⟨Z386,(R u106 Z2263 106),Z3995,Z386⟩,⟨Z876,Z2685,Z4131,Z876⟩,⟨Z1198,(R u128 (R u96 Z3300 96) 128),Z1198,Z1198⟩,⟨Z1598,Z3861,Z1598,Z1598⟩⟩,⟨⟨Z499,Z2385,Z4022,Z499⟩,⟨Z907,Z2771,Z4157,Z907⟩,⟨Z1341,Z3390,Z1341,Z1341⟩,⟨(R u106 Z1758 106),Z3904,(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u7 Z1971 7) 37),Z3943,(R u7 (R u1 Z100 1) 7)⟩,⟨Z679,(R (R Z2644 u113 113) u123 123),Z4047,Z679⟩,⟨(R Z996 u28 28),Z2856,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1436,Z3632,Z1436,Z1436⟩⟩,⟨⟨Z290,(R (R u106 Z2169 106) u122 122),Z3976,Z290⟩,⟨(R u96 Z796 96),Z2663,Z4107,(R u96 Z796 96)⟩,⟨Z1109,Z3052,Z1109,Z1109⟩,⟨(R u30 Z1519 30),Z3776,(R u30 Z1519 30),(R u30 Z1519 30)⟩⟩,⟨⟨Z451,(R Z2274 u107 107),Z3999,Z451⟩,⟨Z889,Z2698,(R Z4143 u107 107),Z889⟩,⟨(R u96 Z1219 96),(R u128 (R u96 Z3308 96) 128),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3866,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z2435,Z4027,(R (R Z545 u73 73) u107 107)⟩,⟨Z913,Z2786,Z4162,Z913⟩,⟨(R (R Z1390 u89 89) u123 123),Z3437,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1839,Z3919,Z1839,Z1839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u71 Z1997 71) 101),Z3954,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z710 7),Z2651,Z4055,(R u7 Z710 7)⟩,⟨Z1017,(R Z2884 u64 64),Z1017,Z1017⟩,⟨Z1447,Z3651,Z1447,Z1447⟩⟩,⟨⟨(R u7 Z316 7),Z2231,Z3980,(R u7 Z316 7)⟩,⟨Z811,Z2667,Z4111,Z811⟩,⟨(R Z1128 u94 94),Z3158,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u96 Z1582 96),Z3825,(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨Z480,Z2343,Z4010,Z480⟩,⟨Z895,Z2753,Z4147,Z895⟩,⟨(R u96 Z1226 96),Z3317,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1728,Z3876,Z1728,Z1728⟩⟩,⟨⟨(R Z571 u28 28),(R Z2460 u64 64),Z4031,(R Z571 u28 28)⟩,⟨Z943,Z2796,Z4166,Z943⟩,⟨(R u96 Z1421 96),Z3488,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u37 Z1879 37),Z3926,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3934,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z597,(R Z2567 u58 58),Z4039,Z597⟩,⟨Z961,Z2808,Z961,Z961⟩,⟨(R u96 Z1426 96),Z3514,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z179,Z2031,Z3960,Z179⟩,⟨(R u71 Z746 71),Z2656,Z4063,(R u71 Z746 71)⟩,⟨Z1054,(R u59 (R u57 Z3002 57) 59),Z1054,Z1054⟩,⟨(R u30 Z1506 30),Z3665,(R u30 Z1506 30),(R u30 Z1506 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2242,Z3992,(R u71 (R Z333 u69 69) 71)⟩,⟨Z864,Z2681,Z4126,Z864⟩,⟨Z1189,(R u128 (R u96 Z3294 96) 128),Z1189,Z1189⟩,⟨Z1590,Z3854,Z1590,Z1590⟩⟩,⟨⟨(R u106 Z486 106),(R u106 Z2372 106),Z4016,(R u106 Z486 106)⟩,⟨Z904,Z2766,Z4154,Z904⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z3373,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,⟨(R u106 Z1753 106),Z3898,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1939 101),Z3939,(R u65 Z70 65)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R Z2592 u113 113) u122 122),Z4044,(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨(R Z992 u28 28),Z2833,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u96 Z1431 96),Z3570,(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u106 (R u105 Z2148 105) 106),(R Z3972 u107 107),(R Z270 u5 5)⟩,⟨Z776,Z2660,Z4091,Z776⟩,⟨Z1076,(R u59 (R u57 Z3012 57) 59),Z1076,Z1076⟩,⟨(R u30 Z1510 30),Z3760,(R u30 Z1510 30),(R u30 Z1510 30)⟩⟩,⟨⟨(R u1 Z398 1),(R u106 Z2264 106),Z3996,(R u1 Z398 1)⟩,⟨Z877,Z2687,(R Z4140 u107 107),Z877⟩,⟨Z1201,(R u128 (R u96 Z3303 96) 128),Z1201,Z1201⟩,⟨(R u128 (R u96 Z1639 96) 128),Z3862,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩⟩,⟨⟨Z503,Z2388,Z4023,Z503⟩,⟨Z908,Z2780,Z4159,Z908⟩,⟨Z1384,Z3433,Z1384,Z1384⟩,⟨Z1791,Z3905,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u7 Z1973 7) 37),Z3944,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z699 u94 94),(R (R Z2646 u113 113) u123 123),Z4048,(R Z699 u94 94)⟩,⟨Z997,Z2859,Z997,Z997⟩,⟨(R u96 Z1437 96),Z3633,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z293,Z2223,Z3977,Z293⟩,⟨(R u96 Z798 96),Z2664,Z4108,(R u96 Z798 96)⟩,⟨(R Z1123 u94 94),(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u30 Z1520 30),Z3778,(R u30 Z1520 30),(R u30 Z1520 30)⟩⟩,⟨⟨Z452,(R u37 Z2291 37),Z4000,Z452⟩,⟨Z891,(R u101 Z2729 101),(R Z4144 u107 107),Z891⟩,⟨(R u96 Z1222 96),(R u128 (R u96 Z3309 96) 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3868,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z546,Z2446,Z4028,Z546⟩,⟨Z917,Z2788,Z4163,Z917⟩,⟨(R (R Z1391 u89 89) u123 123),Z3439,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z1843,Z3920,Z1843,Z1843⟩⟩⟩,⟨⟨⟨Z155,(R u101 (R u71 Z1999 71) 101),Z3956,Z155⟩,⟨(R u7 Z723 7),Z2652,(R Z4057 u107 107),(R u7 Z723 7)⟩,⟨Z1021,(R Z2885 u64 64),Z1021,Z1021⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3654,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2232,Z3981,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u65 Z840 65),Z2674,Z4112,(R u65 Z840 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u96 Z1583 96),Z3827,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R u106 Z481 106),Z2344,Z4012,(R u106 Z481 106)⟩,⟨Z897,Z2754,Z4149,Z897⟩,⟨Z1288,Z3319,Z1288,Z1288⟩,⟨(R Z1734 u42 42),Z3877,(R Z1734 u42 42),(R Z1734 u42 42)⟩⟩,⟨⟨(R Z572 u28 28),(R Z2461 u64 64),Z4032,(R Z572 u28 28)⟩,⟨Z945,Z2797,Z4167,Z945⟩,⟨Z1422,Z3500,Z1422,Z1422⟩,⟨(R u37 Z1880 37),Z3927,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2444692 ok2444692)
