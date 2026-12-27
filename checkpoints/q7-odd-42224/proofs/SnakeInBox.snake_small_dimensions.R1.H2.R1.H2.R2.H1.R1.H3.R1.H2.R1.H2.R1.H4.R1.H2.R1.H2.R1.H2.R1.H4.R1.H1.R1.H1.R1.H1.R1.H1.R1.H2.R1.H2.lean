import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2034938 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 140200686117039) (lf 16443547861) (lf 1161964988953313284)) (node (lf 7969822190145161560200) (lf 1827023) (lf 3277079) (lf 7969822190145161560200)) (node (lf 15369347237) (lf 68725718556749) (lf 3383707) (lf 15369347237)) (node (lf 1515577) (lf 127558852821190) (lf 125357211287616) (lf 1515577))) (node (node (lf 112711552966797) (lf 9445602264933595545760) (lf 208915598770236) (lf 112711552966797)) (node (lf 103914386137229) (lf 1531274456747122708) (lf 3359035) (lf 103914386137229)) (node (lf 26941055131661) (lf 139103053717661) (lf 17046896664) (lf 26941055131661)) (node (lf 1414163272302936090) (lf 16846266603) (lf 14227767375) (lf 1414163272302936090))) (node (node (lf 1220629) (lf 57729796874309) (lf 1153061709118554302) (lf 1220629)) (node (lf 8191210140627843104918) (lf 999917328870719638) (lf 3342667) (lf 8191210140627843104918)) (node (lf 1450033) (lf 12986944728738332016672) (lf 98967589650476) (lf 1450033)) (node (lf 68723839311925) (lf 15906676941) (lf 15034138720) (lf 68723839311925))) (node (node (lf 1252017190627065862) (lf 7315628109) (lf 3227907) (lf 1252017190627065862)) (node (lf 123705863938193) (lf 119311307448473) (lf 3482023) (lf 123705863938193)) (node (lf 1482805) (lf 59930430971973) (lf 138550545711156) (lf 1482805)) (node (lf 139101174472877) (lf 17248919761) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 73735) (lf 17114325179) (lf 729145) (lf 73735)) (node (lf 120409073885339) (lf 14027432137) (lf 3522841) (lf 120409073885339)) (node (lf 127555698196616) (lf 123709890977949) (lf 1753095) (lf 127555698196616)) (node (lf 4362543129) (lf 7047258185) (lf 14227767363) (lf 4362543129))) (node (node (lf 1302673) (lf 581699) (lf 141304224768221) (lf 1302673)) (node (lf 8117414155484147122316) (lf 9003002018649834406084) (lf 3350935) (lf 8117414155484147122316)) (node (lf 130304812884109) (lf 9298154428528259072156) (lf 105563585773596) (lf 130304812884109)) (node (lf 1126003273486385306) (lf 16040943787) (lf 1884239) (lf 1126003273486385306))) (node (node (lf 46731190542357) (lf 99135754527523827993837576) (lf 1148555359906676926) (lf 46731190542357)) (node (lf 53328528777241) (lf 5973385289) (lf 3473749) (lf 53328528777241)) (node (lf 11879702701) (lf 123710025212065) (lf 14362705964) (lf 11879702701)) (node (lf 33538661785629) (lf 15906480301) (lf 2080982) (lf 33538661785629))) (node (node (lf 117658348617879) (lf 14832738501) (lf 3416479) (lf 117658348617879)) (node (lf 123708011454609) (lf 6376087579) (lf 3424633) (lf 123708011454609)) (node (lf 103916265447573) (lf 1603340847951945796) (lf 13893058618) (lf 103916265447573)) (node (lf 139100905971869) (lf 1153052362061512880) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 40133852274697) (lf 1581121) (lf 16980599003) (lf 40133852274697)) (node (lf 1286173) (lf 14027399313) (lf 3309873) (lf 1286173)) (node (lf 58827831877675) (lf 123709890928845) (lf 85772107743256) (lf 58827831877675)) (node (lf 1581241) (lf 15638257865) (lf 1884227) (lf 1581241))) (node (node (lf 3288473609) (lf 125908377215173) (lf 9445872513900345000124) (lf 3288473609)) (node (lf 6375858207) (lf 9003002017000365523092) (lf 3506497) (lf 6375858207)) (node (lf 8707709976289488486540) (lf 123710025195735) (lf 13892812828) (lf 8707709976289488486540)) (node (lf 35738222026781) (lf 68726792478765) (lf 2080847) (lf 35738222026781))) (node (node (lf 46732801187861) (lf 12175328519692063703106) (lf 17249067201) (lf 46732801187861)) (node (lf 88521357631641) (lf 53332287234073) (lf 3408225) (lf 88521357631641)) (node (lf 11879686289) (lf 9445746397716005126304) (lf 17047060524) (lf 11879686289)) (node (lf 103916399665325) (lf 16040943847) (lf 17047486560) (lf 103916399665325))) (node (node (lf 84628054252196339615170568) (lf 14832738445) (lf 3547567) (lf 84628054252196339615170568)) (node (lf 1351717) (lf 14967070875) (lf 3187075) (lf 1351717)) (node (lf 1098979476296204436) (lf 9003074085041039229124) (lf 15436562490) (lf 1098979476296204436)) (node (lf 1564735) (lf 2007251) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13490069641) (lf 11806208975238511067168) (lf 17114816699) (lf 13490069641)) (node (lf 121506572230797) (lf 14698586323) (lf 3424565) (lf 121506572230797)) (node (lf 12550774955) (lf 123709890863261) (lf 13892780056) (lf 12550774955)) (node (lf 12416622745) (lf 1908965) (lf 123158724870216) (lf 12416622745))) (node (node (lf 14026940553) (lf 1468216364241534982) (lf 141304358887647) (lf 14026940553)) (node (lf 12819095707) (lf 999917878962176198) (lf 3490121) (lf 12819095707)) (node (lf 4228259887) (lf 140202699612375) (lf 125354795368476) (lf 4228259887)) (node (lf 68723570860085) (lf 16980484331) (lf 125358553464916) (lf 68723570860085))) (node (node (lf 117110136348821) (lf 1794255) (lf 141304224555201) (lf 117110136348821)) (node (lf 88521223381137) (lf 119311441764553) (lf 3424613) (lf 88521223381137)) (node (lf 12953460881) (lf 1876195) (lf 13893009460) (lf 12953460881)) (node (lf 139100906021037) (lf 140203773452463) (lf 16913318012) (lf 139100906021037))) (node (node (lf 101715631349909) (lf 647239) (lf 3244303) (lf 101715631349909)) (node (lf 1876133) (lf 68725718605909) (lf 3416479) (lf 1876133)) (node (lf 12752191638) (lf 9003074085041038983332) (lf 13893107776) (lf 12752191638)) (node (lf 12953575611) (lf 137455329886418) (lf 12953575611) (lf 12953575611))))) (node (node (node (node (lf 2483101701) (lf 140200686117023) (lf 16443547829) (lf 2483101701)) (node (lf 1269787) (lf 1958095) (lf 3408153) (lf 1269787)) (node (lf 101166882259080) (lf 68725718556701) (lf 10469212167) (lf 101166882259080)) (node (lf 35737953542169) (lf 130857454854342) (lf 15436611648) (lf 35737953542169))) (node (node (lf 94568470151309) (lf 9445602264933595480224) (lf 208915598639164) (lf 94568470151309)) (node (lf 121508719730829) (lf 1531272257522401300) (lf 3391803) (lf 121508719730829)) (node (lf 59926403964965) (lf 139103053652125) (lf 94568469331996) (lf 59926403964965)) (node (lf 855787295844155546) (lf 15906726059) (lf 1753167) (lf 855787295844155546))) (node (node (lf 29138736029715) (lf 57729259970569) (lf 1153061709118423230) (lf 29138736029715)) (node (lf 1318945) (lf 1777753) (lf 3178833) (lf 1318945)) (node (lf 35737416622125) (lf 12986944727638820388896) (lf 102266124582956) (lf 35737416622125)) (node (lf 35738221912093) (lf 15906676909) (lf 15302574180) (lf 35738221912093))) (node (node (lf 10671562903) (lf 14027432133) (lf 3252619) (lf 10671562903)) (node (lf 123708011454621) (lf 1008925627905638600) (lf 3252619) (lf 123708011454621)) (node (lf 1387141674337476644) (lf 59930430971941) (lf 17047126068) (lf 1387141674337476644)) (node (lf 139101174472861) (lf 1153052362330144976) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 188423) (lf 17114325167) (lf 206715166064696) (lf 188423)) (node (lf 102265185861787) (lf 15101206733) (lf 3195163) (lf 102265185861787)) (node (lf 127555698294920) (lf 139103053766869) (lf 15033171975) (lf 127555698294920)) (node (lf 12953526453) (lf 15638257893) (lf 1753155) (lf 12953526453))) (node (node (lf 1433745) (lf 1613893) (lf 141304224768189) (lf 1433745)) (node (lf 8117414157133615890572) (lf 8117540287063797563540) (lf 3375425) (lf 8117414157133615890572)) (node (lf 6936768500368374268044) (lf 9298167940976408625308) (lf 10469531676) (lf 6936768500368374268044)) (node (lf 1548349) (lf 16846250155) (lf 1884367) (lf 1548349))) (node (node (lf 29138736029701) (lf 119310502125765) (lf 17249067261) (lf 29138736029701)) (node (lf 53330676293661) (lf 48933972287513) (lf 3490133) (lf 53330676293661)) (node (lf 12953460911) (lf 9445746397716005191888) (lf 123156845821996) (lf 12953460911)) (node (lf 68723570810925) (lf 139104127590605) (lf 125359358771296) (lf 68723570810925))) (node (node (lf 1253401) (lf 15906480325) (lf 3449251) (lf 1253401)) (node (lf 7084274890716363292816) (lf 14967087323) (lf 3449251) (lf 7084274890716363292816)) (node (lf 103915996881045) (lf 1603340847951945764) (lf 14362820666) (lf 103915996881045)) (node (lf 139100905906333) (lf 1153051262549885104) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 9740205138888510980100) (lf 11806208975238779568176) (lf 16980598971) (lf 9740205138888510980100)) (node (lf 85837127663781805736280076) (lf 15101206673) (lf 3326257) (lf 85837127663781805736280076)) (node (lf 1342130966160048171) (lf 139103322218709) (lf 94568200896536) (lf 1342130966160048171)) (node (lf 12953526425) (lf 1908967) (lf 2080835) (lf 12953526425))) (node (node (lf 5436219409) (lf 125908377247941) (lf 9445872513899808129212) (lf 5436219409)) (node (lf 12819112095) (lf 9003002018649834291348) (lf 3522881) (lf 12819112095)) (node (lf 8707709974640019669132) (lf 140202833862875) (lf 116558702215196) (lf 8707709974640019669132)) (node (lf 68723839311931) (lf 68726792429613) (lf 2080975) (lf 68723839311931))) (node (node (lf 99516339658901) (lf 1695949) (lf 141304358772929) (lf 99516339658901)) (node (lf 106113677910173) (lf 6510288921) (lf 3440993) (lf 106113677910173)) (node (lf 1450157) (lf 9445746397715736690848) (lf 102266661453876) (lf 1450157)) (node (lf 103916399665309) (lf 17114718443) (lf 15436906596) (lf 103916399665309))) (node (node (lf 84628054252200188107210760) (lf 15906480269) (lf 3178761) (lf 84628054252200188107210760)) (node (lf 55528894341157) (lf 9224371956933029675162) (lf 3219847) (lf 55528894341157)) (node (lf 12819308695) (lf 9003074085041039229092) (lf 138550948364346) (lf 12819308695)) (node (lf 35738356244527) (lf 2056419) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 13490135177) (lf 11806208974138999439392) (lf 16846250171) (lf 13490135177)) (node (lf 103914654638229) (lf 14698602707) (lf 3473717) (lf 103914654638229)) (node (lf 129205167038635) (lf 139103322218653) (lf 123155503644696) (lf 129205167038635)) (node (lf 12953526425) (lf 1908937) (lf 15436677192) (lf 12953526425))) (node (node (lf 11879587985) (lf 127008023060679) (lf 140204578824383) (lf 11879587985)) (node (lf 14966579355) (lf 999917878962176150) (lf 3162443) (lf 14966579355)) (node (lf 12819243183) (lf 140202699579551) (lf 15436316700) (lf 12819243183)) (node (lf 68723570860061) (lf 15906726061) (lf 15436775508) (lf 68723570860061))) (node (node (lf 98966516727957) (lf 1925339) (lf 17248821441) (lf 98966516727957)) (node (lf 106113677893785) (lf 119311441764505) (lf 3457381) (lf 106113677893785)) (node (lf 1581233) (lf 15772475619) (lf 14362771508) (lf 1581233)) (node (lf 139100906021021) (lf 9372022478413690945710) (lf 2080998) (lf 139100906021021))) (node (node (lf 119309428007061) (lf 778319) (lf 3260687) (lf 119309428007061)) (node (lf 12148121765) (lf 68725987057749) (lf 3441021) (lf 12148121765)) (node (lf 1507478) (lf 131407277777095) (lf 116561118134336) (lf 1507478)) (node (lf 12953575599) (lf 16980549861) (lf 12953575599) (lf 12953575599))))) (node (node (node (node (lf 4630585349) (lf 12819325103) (lf 16443416757) (lf 4630585349)) (node (lf 10404368998033204142098) (lf 12396644407632502292496) (lf 3424537) (lf 10404368998033204142098)) (node (lf 127555698294948) (lf 123709890978005) (lf 12080021511) (lf 127555698294948)) (node (lf 4362543157) (lf 130857387704518) (lf 138551351017536) (lf 4362543157))) (node (node (lf 253969) (lf 9445602264933327044768) (lf 1711436585126035516) (lf 253969)) (node (lf 6936696433977169445004) (lf 121510330785941) (lf 3277119) (lf 6936696433977169445004)) (node (lf 95119232770189) (lf 9298167940976811344076) (lf 98966515908636) (lf 95119232770189)) (node (lf 1126004373065261226) (lf 16040943843) (lf 15033172047) (lf 1126004373065261226))) (node (node (lf 46730922074131) (lf 57729796874249) (lf 9445881521099197104318) (lf 46730922074131)) (node (lf 35736342749209) (lf 6510288981) (lf 3391829) (lf 35736342749209)) (node (lf 35737416605713) (lf 123710025212113) (lf 105564659515436) (lf 35737416605713)) (node (lf 68723839311917) (lf 16980484301) (lf 1884374) (lf 68723839311917))) (node (node (lf 14429659287) (lf 14832771277) (lf 3260675) (lf 14429659287)) (node (lf 123705863905425) (lf 1008925627905540248) (lf 3375481) (lf 123705863905425)) (node (lf 1387141674337476628) (lf 57731139018789) (lf 105565599039546) (lf 1387141674337476628)) (node (lf 103915996946589) (lf 1153052362330144944) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 581639) (lf 17114325151) (lf 17114833147) (lf 581639)) (node (lf 119857371906203) (lf 14027432081) (lf 3522845) (lf 119857371906203)) (node (lf 1400875) (lf 121510733455517) (lf 1884167) (lf 1400875)) (node (lf 1515701) (lf 128108608659657) (lf 15033172035) (lf 1515701))) (node (node (lf 113261375897744) (lf 55531042054213) (lf 9445872513900345131228) (lf 113261375897744)) (node (lf 2080595991) (lf 9003002018649834406036) (lf 3408193) (lf 2080595991)) (node (lf 8707709976289488486564) (lf 1826911) (lf 109961632350236) (lf 8707709976289488486564)) (node (lf 35738222026805) (lf 1941613) (lf 16912449615) (lf 35738222026805))) (node (node (lf 46730922074117) (lf 8560262142083443769540) (lf 141304359002337) (lf 46730922074117)) (node (lf 35736342700049) (lf 5973385241) (lf 3277151) (lf 35736342700049)) (node (lf 1450159) (lf 8302034753247350751392) (lf 15436447788) (lf 1450159)) (node (lf 68723570810909) (lf 130307497500845) (lf 15436873824) (lf 68723570810909))) (node (node (lf 84626873552489231146975240) (lf 13758931085) (lf 3482023) (lf 84626873552489231146975240)) (node (lf 1400997) (lf 16846135515) (lf 3506553) (lf 1400997)) (node (lf 846777897163456660) (lf 1603338648727093284) (lf 123157785346106) (lf 846777897163456660)) (node (lf 7084401006900703232156) (lf 2056437) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 10268844169) (lf 11806208975238779568160) (lf 17114816747) (lf 10268844169)) (node (lf 88521223397517) (lf 8265082710607389065360) (lf 3375413) (lf 88521223397517)) (node (lf 102816082665643) (lf 123709890928797) (lf 105563317338136) (lf 102816082665643)) (node (lf 1515673) (lf 15638257865) (lf 116561655005256) (lf 1515673))) (node (node (lf 10805715081) (lf 125358017413317) (lf 9335178535360133824700) (lf 10805715081)) (node (lf 14966595743) (lf 119311441649815) (lf 3547567) (lf 14966595743)) (node (lf 8707709976289488437388) (lf 140202833862871) (lf 14362574876) (lf 8707709976289488437388)) (node (lf 33539064504365) (lf 68726792233005) (lf 14363033684) (lf 33539064504365))) (node (node (lf 117108525703317) (lf 1794253) (lf 17249050849) (lf 117108525703317)) (node (lf 123705863954589) (lf 5973286937) (lf 3490145) (lf 123705863954589)) (node (lf 12953460909) (lf 9445746396616225063072) (lf 105565196386356) (lf 12953460909)) (node (lf 139100906021045) (lf 17114718439) (lf 138553766936676) (lf 139100906021045))) (node (node (lf 84628054252200188107194376) (lf 8707854109071898083468) (lf 3162383) (lf 84628054252200188107194376)) (node (lf 1417381) (lf 1810525) (lf 3375485) (lf 1417381)) (node (lf 12752191638) (lf 8707908163813707907236) (lf 17047175226) (lf 12752191638)) (node (lf 35738356244511) (lf 2056403) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 109961364504713) (lf 7121298999747529801888) (lf 16846119099) (lf 109961364504713)) (node (lf 121506840682645) (lf 1744981) (lf 3506485) (lf 121506840682645)) (node (lf 1053944579064430763) (lf 139103053717709) (lf 125354526933016) (lf 1053944579064430763)) (node (lf 1414164371881812010) (lf 7315742763) (lf 138551887888456) (lf 1414164371881812010))) (node (node (lf 7674638256168252833928) (lf 117661570236615) (lf 140203773386943) (lf 7674638256168252833928)) (node (lf 12819095703) (lf 972895731106496662) (lf 3195211) (lf 12819095703)) (node (lf 12819226795) (lf 1843297) (lf 138548935098396) (lf 12819226795)) (node (lf 35738221977645) (lf 139104127639725) (lf 138552693194836) (lf 35738221977645))) (node (node (lf 116560313385109) (lf 128657491869900) (lf 3187075) (lf 116560313385109)) (node (lf 123705863938201) (lf 123709622509769) (lf 3178861) (lf 123705863938201)) (node (lf 1450129) (lf 1892579) (lf 123157382692916) (lf 1450129)) (node (lf 139101174472885) (lf 16040960209) (lf 17047715964) (lf 139101174472885))) (node (node (lf 6789122479188201341064) (lf 1712335) (lf 3293455) (lf 6789122479188201341064)) (node (lf 15369412773) (lf 53332555767837) (lf 3506557) (lf 15369412773)) (node (lf 12752191638) (lf 1071984270166999238) (lf 14362869824) (lf 12752191638)) (node (lf 12953575583) (lf 16980549845) (lf 12953575583) (lf 12953575583))))) (node (node (node (node (lf 4630814725) (lf 12819325087) (lf 1135041811574325428) (lf 4630814725)) (node (lf 102815008792731) (lf 123709085556937) (lf 3490073) (lf 102815008792731)) (node (lf 127555161325704) (lf 139103322218715) (lf 14227767303) (lf 127555161325704)) (node (lf 3825639449) (lf 1908841) (lf 17047224384) (lf 3825639449))) (node (node (lf 9961593105864873607174) (lf 9445602263833815416992) (lf 141304224768237) (lf 9961593105864873607174)) (node (lf 8117414157133615939724) (lf 119311307415701) (lf 3326271) (lf 8117414157133615939724)) (node (lf 130303739125901) (lf 9298167940976811344028) (lf 102265050841116) (lf 130303739125901)) (node (lf 1126004373065261210) (lf 16846282987) (lf 15301640271) (lf 1126004373065261210))) (node (node (lf 29139004497941) (lf 99135754527527676485877828) (lf 1153061708313116862) (lf 29139004497941)) (node (lf 35736342732825) (lf 53332287332377) (lf 3424597) (lf 35736342732825)) (node (lf 1369121227842879504) (lf 141302345490653) (lf 13892943916) (lf 1369121227842879504)) (node (lf 68723839311901) (lf 16980484269) (lf 16913186940) (lf 68723839311901))) (node (node (lf 14429708439) (lf 15906513101) (lf 3293443) (lf 14429708439)) (node (lf 123708011454617) (lf 6241869851) (lf 3408249) (lf 123708011454617)) (node (lf 1387139475112755220) (lf 59930162274341) (lf 109963645616186) (lf 1387139475112755220)) (node (lf 139100905971885) (lf 1153052362329948336) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1122313) (lf 9371810785588751483038) (lf 16980599019) (lf 1122313)) (node (lf 119859250970779) (lf 15101206729) (lf 3326251) (lf 119859250970779)) (node (lf 32438747504683) (lf 139103053766813) (lf 2080775) (lf 32438747504683)) (node (lf 12416622745) (lf 15638257893) (lf 15301640259) (lf 12416622745))) (node (node (lf 1187857) (lf 117111747322053) (lf 9445872513900345131196) (lf 1187857)) (node (lf 4228112407) (lf 9002984002601856041108) (lf 3440961) (lf 4228112407)) (node (lf 8707655931444491223180) (lf 1576312102422429726) (lf 10469629980) (lf 8707655931444491223180)) (node (lf 35738222026797) (lf 68726792478821) (lf 16913129596) (lf 35738222026797))) (node (node (lf 46732801155093) (lf 8560262142083443753096) (lf 17249067233) (lf 46732801155093)) (node (lf 53330676293657) (lf 6510288969) (lf 3318163) (lf 53330676293657)) (node (lf 12953460909) (lf 9445746397716005191840) (lf 138550008840236) (lf 12953460909)) (node (lf 106115557187757) (lf 139104127393965) (lf 138553498501216) (lf 106115557187757))) (node (node (lf 84628054252200188107210772) (lf 15906611405) (lf 3514795) (lf 84628054252200188107210772)) (node (lf 15167996068) (lf 14832853147) (lf 3539321) (lf 15167996068)) (node (lf 1098981675520925860) (lf 1603340847750348836) (lf 125356808634426) (lf 1098981675520925860)) (node (lf 9298023808194401632412) (lf 2007267) (lf 9298023808194401632412) (lf 9298023808194401632412)))) (node (node (node (lf 110511187435657) (lf 11806208975238779502624) (lf 17114816731) (lf 110511187435657)) (node (lf 121506840682651) (lf 14430150867) (lf 3391797) (lf 121506840682651)) (node (lf 129204361732267) (lf 139103322218701) (lf 109961363914776) (lf 129204361732267)) (node (lf 12953526453) (lf 15638241481) (lf 14362935368) (lf 12953526453))) (node (node (lf 11879456905) (lf 1630279) (lf 9445872510601273245884) (lf 11879456905)) (node (lf 10671579287) (lf 122609976533143) (lf 3227975) (lf 10671579287)) (node (lf 3288719403) (lf 140202833862815) (lf 123155772080156) (lf 3288719403)) (node (lf 33539064504349) (lf 13429720636300764741676) (lf 123159530176596) (lf 33539064504349))) (node (node (lf 117110136316053) (lf 1925325) (lf 17249050817) (lf 117110136316053)) (node (lf 123708011454623) (lf 123709622509781) (lf 3514795) (lf 123708011454623)) (node (lf 11879686289) (lf 15504023779) (lf 12080242740) (lf 11879686289)) (node (lf 103916399599773) (lf 17114718383) (lf 17047519332) (lf 103916399599773))) (node (node (lf 119307280507029) (lf 663631) (lf 3211535) (lf 119307280507029)) (node (lf 1482917) (lf 68725987057755) (lf 3391869) (lf 1482917)) (node (lf 1556664) (lf 9003056068993060733092) (lf 109964048269376) (lf 1556664)) (node (lf 1432179320012783646) (lf 1859795) (lf 1432179320012783646) (lf 1432179320012783646)))) (node (node (node (lf 95118293082253) (lf 9445602264933595545776) (lf 2072701) (lf 95118293082253)) (node (lf 121508719763613) (lf 1531274456747122756) (lf 3522869) (lf 121508719763613)) (node (lf 1417261) (lf 121510330736797) (lf 15436283928) (lf 1417261)) (node (lf 1414164371881811994) (lf 16040960235) (lf 17047289928) (lf 1414164371881811994))) (node (node (lf 1812127763) (lf 126457663258823) (lf 1153061709118554334) (lf 1812127763)) (node (lf 14966841503) (lf 999917878962077846) (lf 3244363) (lf 14966841503)) (node (lf 16040452267) (lf 12986944728738600517664) (lf 17046929436) (lf 16040452267)) (node (lf 35738221977629) (lf 16980484325) (lf 17047388244) (lf 35738221977629))) (node (node (lf 1237015) (lf 6241755205) (lf 3195139) (lf 1237015)) (node (lf 106113677893777) (lf 123709622493337) (lf 3285391) (lf 106113677893777)) (node (lf 12953460881) (lf 1876069) (lf 15436513332) (lf 12953460881)) (node (lf 106115557073053) (lf 17248936113) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 7969822190145161576584) (lf 1695943) (lf 3211543) (lf 7969822190145161576584)) (node (lf 12148121765) (lf 68725987057693) (lf 3539325) (lf 12148121765)) (node (lf 1556630) (lf 130857454854370) (lf 123158187999296) (lf 1556630)) (node (lf 17114341567) (lf 16980549813) (lf 17114341567) (lf 17114341567))))))
set_option maxRecDepth 524288 in
private def p2034938 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7c2e883550a7e032c2c383f50562098e13582630bb60e4c3554355881a16cc05485bf081e17cc05c852107ea0fb402a82ad05b61722139c40d015216fc2d9865307121abc11985d6817310341f6840f0822104c2d98653015216fc2f982a70172174406186b90d6902e606185b30192033c29f8587086e078c1108273014e02e404742a7881a16cc32980a90b7e1afc1f6840f0be60fd415382ad032a1af2041c497094605940b1804701e203cc04142a78b66098c06185f3054e0d542e886b7032a148235fc40d0b66103c05485bf0be60fd41f682a900f61af629086b70d77174435cc2d70b911abe20685b30ca60fcc1f6838707121abc2eb46b7819e06442c346b587ea0fb435a407b87ea0fb4154807b05610b7e1fa83ed05be1ad61aa8263055104ee209840d02f605dc031813b041d1ab60c681768be311542f846a388ae161a264c36d09920a8a054c0a9031a1ab4054840d0b6617240bd817700ce1a8a359c18d02e112fe25f82508d63031c10a46ad881a0e4c2ed4687831a05ba041c551010614fa33fc2c7019e01ba2f1c28b06a910de2f181e3086d14ce032817886d307c40bb414f81e203cc2a88021029e04d2054c0a9081a17241b483950bb50da61f9848b0bb502a620685db081a02a41b4856288df03c40b3408383d6020a1b4c40d0b3e11bc2c38393081a16cc32983f307da0da41c485d7079614ca31ec04f05450da6164840d081e16cc2f185c9021a194c209857507e60fb41b4863d0bae08b431d80f101e615440f58021086e04d41ef837e8c7718ec343463d881a172408684130aea0fcc1f6837301e21a1c24b846909ce102a237c40d081e16cc2f183ed03c6115c3414369882610342ba85b30ca6103c1f683ad084e0f2c1e781b50bae154411680f30cfe0da2054c40d0ac614fc20685c9015210342ed83f50b9218f402884130aea06dc2d9865307e60fb40b2869b092e12741c3846908de139c26582a105460bf411585d10d5a1abe1e583708d5b0e1c340859f05120b7411d824c8c7b0b0c16682c90a4218f42cf46a188aa1742086c40d015306040c386a0810700840548133010604340d04651881a16cc32846ab82b60faa0dac5b3035606dc0da853f0aa2178c1e784368c6710342d98653081e0fd41f686328c7b18f42ed469b8d36102a354c3f507da08bc16c82a88d4f102c03784ed0d4b135c24346a381ee0424082813b006e00b2350c5210d3f01940bd469d85aa102a2f8c437085e103c2f8469b8bd6059234cc38f0209187e067861f08411a5e2f581628d2b072c0b143a384de0e8c12e44a5804e07dc23d84df094902ee1c680ba8d230fec1df842c85730cc414d82b88a6703e41b9452d8a661a4429683870a7e14ec29a83d50d2708ec1c146918a660e1c1c485390a760d5c29f868987aa0dfa319c5f30c6514ce29986890a6d190620686408a6714d429d853f066a14cc205468f851e0d2a319c22f0551057e0af86328d1b0a44016468b878a0972299c2c30d16144403282bb057e0a5c11d8533059214b2345c2c305aa0b3429685330476185222ec45d09760942344c68908160b4c288468988160b0c16282cf0a7614d4299852d052e18f6032863c8d0f06b40b1468589d613ea341c433086219461dc83c50ca11a0620583890bad19fe2fa81628cfb036c06e857e8cf713ec33cc4eb098d10ce21983ed086d1996332802d010e081c0d3465d822a197233bc45b044919d611883708ce704640d246718346034c08a802c8cdf06ac336c3ff0cd706342ef466986b20dca333c18d03d20ffc2ef4665822a08140d24663835e15ca330c44d0cbf0cd4221465d810e00b232dc3f50575196608c81a88caf104c20c85dc829305240164655880a01642fb4653881e1946208825c8c9f06f40d6854284070804101802c8c9b1844151464b823204b2324c1bd0382153a0f0c1e10c55191e1df837281d7054c1e383ea816b0d2c1aa80b501d519161ff81e702dd190e206842c8c830f54220463f80ae17da31ec23b057918ee2fa836c89c303d408144c989b61384264463989ae13f2059c13b016600b231bc14d005918d60fd8174891b11c424640bb880208c405d4633829600b2318c0f906ed18be0a5810a8c5b06642ef462b885e10dc20785f2891708ec1c0447f88fe13cc245462982a6056c2a24627898a139a05dc35906ed023605d808c897b009c128847709e612f2312c17702f602f40344623864210c2310c3130559187e300821a89630cfc25884d589ae135230ec33f09ee13e4268461b89d613a230cc3190612097230bc471093d185614b82b88c27125c27c848286cb108c27d846b0932131c0b18365053d1846303849c88eb0c0c2114473801e01ca009c027002611d427884728c1f007c09a40d781ae03a4016460d87860dca305c15d002a042a304c5ef09f5181e23784ca81db04d407681308c0b033c10a86038846180625685ff89f213da2fec29306a117ee07b81028bf3022c17945f781ee05c2231c21509d213ac25744618002118c23045f58936138426d44b388e212ca2f9c30b063a0972262c4f9098917c6183831704b9096e12d83288bdf11ac24c45ed852605741f445eb89ce17a627c84968bcf105420b825c81ab038406a802c8bcb0e4c08545e3861e0c8c12e45e184620aa22efc0f702dd) (ReplayFast.packedGroup 6 0x6e422c8295008203c4052813502560bbc1d14273809e09ca04bc155083e0a740ef81f9012e0d960c8821c84e709cc0b3425b8b0e15fc20f829d072e006c17a84450aca0c9c0c081870a2a18a412d85e50b050c9e0b584fb09d6131c27b84f909ce06e41628295081603c41c38365053e160411583c3064d11160eb8419078308243394203839a06e429341a98526080a04ec6190236106c09881d70351025e06f809d012d0b2616482c50b310ca6028845884b305ac27b84ff09f212d4273849f0a5a0144086425384a60964194427189be11ea04bc25503be0e5c13880970ce10c9616282cd0a3509c61e0827104de0c9221bc2c50b810f2e342816a84e30e5c12a83c1064a09c4052865d02610f0617682ef034d0e5e129825906490de61e483e686930e441ea83e884070f4c1dd83e681d30d2407480d704060f5c2234375866a0b7432d844286d7106c12e41a9813206a216fc10106ae0dd200dc46b00360b7c2c342eb8d3e172216fc5210b92064c34f40e787d20fac137839f04b9036e06d80e704a905360fe81fb0059006e00d846b089e053428a82db83fe06440bb414d832a066c073814c82fb05f4016425b832a00540bb825784160834016419b832a1a7c2be403d802a00f204fc25704b5006e235801b013e066c28a427d875a099607c8326833706541cc857905b60b820bec06302f9027e20f829d013e066a100c28304fa0fa20cdc45102b607fc0c88224813f114412a80df01a6036c28c815b005a099410083d707820c942f382eb0889006e17a841f053a095423581cb003611440cd851d02b603cc14a818103fe089404f821e829b056c0ff82248037072c28a858101e60ecc14a8425030213ec27584d906d615e41c383890aee006c08582df029a00b4106817686570f2c274432786f20fbc1ba4295886e058a132c02d07ae0f941f3839704ca0a5212ac32b04aa0c9a0cdc19b08df07fc0bb446d87aa10fa235c1cb009e11a60c38165059a0bd4027827288b3059421bc49907971a14211436d80be0cb415d435581ea0bce08c812a85cb03d408c80ee85bf057400c810a85b70834105860b00590ace1f783808557083422042a787aa0df2144c35d07f109d60b282738c220a820a7c2b1029e0a5c172426b85fe108a131c1c10b0d08be02381e083db130412841e7858e013c0f0c0750c2605920eec1ad02c906d618582f282d706e4211416983e205fa0a7c2ab07e20aca09dc1870c6a017c03784870d4e135c1c3849d08de0412086c1b902c902e617d85d0816b19ec15040798c72121a03bc4eb0909015602a818d07da0154011842b0bbd01562068563021a103405485bf0b66194c2b18077045e167c139807b0bae104c2ba8041004610ac21380550a420b5434e869b09ce016c0d684690b0e125c0a7816680ab103405485bf0b66194c03b822f0b3e09cc136822b00f6175c20985750082008c215842700aa14fc0db8079059e174422c85870c76065407880f3027604d42a84077881a104c2ba8041004601dc0d686a280ef0fb420680a90b7e0fd42d9840f0be60aa416180790302061c03b852080f310342d9840f015216fc2f986530d3609cc2cf86a90b91008e20680230ba216cc20780a90b7e17cc1fa83ed00f21ae41564079881a16cc05485bf07da194431580b50046174403c840f0be6194c05c86b50137026c02d40b5881a008c2e880790b66103c05485bf0be6194c20983f507e60fb41e2828b0be207740f481e701720ab405a816b0056047407740b9881a02a42df80230d7502862388488810711dc0134023881a16cc20780a90b7e17cc32983ed00f6175c041856301420e1c1c4859f078a1a0c117828903d2079c13a83eb02ba008a050c40d0b66103c05485bf0be60fb4341840d015216fc041856307ea16cc20785f307da028415880790a420b4c05c81ab03ba05a42c38189081613a423584af086d028620680830ac601ec03c852105a602e405485bf0b66194c1f6822f04d6167c31581ab03ba161c0c4868109d211ac257818d086d020e206807b0bae01e429082d30b66103c05485bf0be6194c209857507da06d40c380a1045e09ac2cf827303c20104041846909ce1a02050c161081a01ec2eb85b3081e02a42df85f30ca6104c1fa83ed056201040f083870712167c1e28683051209d407583eb0142056c0f641e1881a01e4290818705a6104c2ba83ed081e16cc32981b50d3501ee20685b3015216fc32983f307da0f2c11983710716176a03cc40d0b66103c05485bf0be6194c03c85d7046601ec03b4079881a0fb42d98653015216fc03c858703c21544131859f081e17cc13984130aea0a9c2b181b501e60b6c086c10d0b9101de1fa83ed055201dc15841e1879e078216dc3f507da058c24d846d09b60db42e4822b05b60aa203cc3ed081a103c20985750b66194c1538563036a098c2cf80b9015216fc2f98273030a0d54020869b02ca0b3c24b85d108d20b7c2568079086f0da410a435587ea0fb415682c3081613a423584af042a07c4170c19502ed0a9e0cc840d015216fc1f6863e84c7103405485bf05c218ca05cc40d0b66194c05485bf081e17cc06180b90a420b7c2e882a7086e0fb41aa853f0196161c1fa807704c60aa203bc07702f510de20680a90b7e02e429083ed081e16cc32985f30186)) (q (ReplayFast.packedGroup 6 0x12fa12fc04105ea0ab212dc61d0845096614b82a884ab003c0a0810281bf037c0ac822684a70ef412e4251852e0fe211fc18d0c4908d61568269046908e61ab838083cf008c34841678732191a05ac1c10366154a003c0cf0306079a002c049060602d40dd40038096000c03a84830bd213140b380070c79000e0018005047108f60ae8636847319340b342298d4a1354037836d067d089618885e2844710843048162843b0be410e842284430bec302421d89f619e414f42078b3208ec2e041bb837611d2102c3d3082a10fa101c35d06fd08060d981b90aa907fe29b81e50a9507f614d83f88317062c23741fb8b5e09720efc28b06a106060c084ac8013002c004807283bb112c35041cf811e0d020dac27704f60d020d4c2a104be0a8a0d2c0c503ea08520d1c04f03b9066e0f484308327156412e4185819e031c29b4181898a0b1c02482fd054105f626a834282f30f1c219416b8a8e1a2a0aac04f02c9052615f82bd08720fdc1be413b8276148c0d78526827706c40e18542826b0fb41fa82ac8263075c307412f8a420b4c2e8412d8a420b542cf412b8256146c16a859882570b4c1678516825310042f04087810e081c0d14125830a18ea08ac1d70cc9027e208809e821b09fc11e40e984fe08fa006c27904520032073c4a9094d038e254849281c312a42474027899e009a000c4cf000102ae26f80aa81b7138c25b407f89e601fa05cc4d70971009e23e8026816711e4013400188ce0002055c4650001029e10080e680270024009409f853206d204ec1910c5d023e13d832e801b003411c406184ee0a12028c00b00c1006e104808e802f006c00b809d013e1024053830300a2080c05240a7813e060429f81ff08a2089204fc20301b614b429384ef04b212d417d853f093e14dc0ff810d08a6089402781930a21027600d81cf0139017611d837c807b09c401340178036005c14e816103be00f402e8181030e087428c809e80bb00f400d805d05060a0413f8519059a013c053856903721a6c2d9838703fe11242d583f306f9029e00d81df013b07e41b2408f8832112202ec01b002e0174047809c813f077c094814c811f077c22d822303fa053400f85fd014e0bc4047409d80ba00f400d81df013a07fc2288222813b02e4177405d807a006c00b829d02c207e402e407f88be000201ec01b03be00f40c9821d03fe16ca01ec01b03be064c10e814d003e03b411383e10079018e28084a0807700ec059401b8036047c314401b80fe066c28a8187009e0b342bc812b0a52018c00d85650372038c34d857f070e03542c3857d0b060cd41ec8449012b0fcc1bf401b80c6066c28a812b0a5201fc2bc81d7013a006c17d857f01c203543328115083a068c12e8095079204c200dc19b0a2a04ac294806303ae061c2bc80c101e2006c04f82f280c7066c28a812b0a5201fc0c3857900c61594071857f01c203a203fc19b0a2a061c02782cd0af2005c14e8161025614a403f805d0aca06e4086869b093212741c384eb09ae160c27d84cb084218f41d6822b06c20b7c2c0405d83ae0274055805d0042049412e8089034502ae00d809f015504ae0c3804f039a0c0c22c407f833614540c38579002e0a740b0812b0aca038c03f857e8257081410381d7005a04a600f805c824f0054081411b870e0f9208bc251097613c426e83b680ff01fc074c2570b0d01fe01580290526083c03f844f0bfa0ccc21e837904b9038e17d832681b70c0c194409f83ae008404f40ab83ae017602e80aa8147055c0a4409f824e068c0d2808906d5006e0eb864a802f006c00b85450c52027c20f829d04aa116c071409f813e11442a8409f813e151c0518513009e061c06d80e30322034e0ac814b0442034c01640e3813e028c289804f030e036c0c8821e81b70bd40d584588147027c14e841f01b6064c1128547032605640a5817c813f07fc2a84017802e028c0aa809e81bb019c0bc40c1859a09ca04fc191013e037420f829d04a6095417a845b043e08940e780e9018103760fc81ff05ea03062908575030e096204fc41f053a095406d81930cee0a7420f8253029a107c14e80db04a6027c12a801503f607fc0c9845b05261794113803d07b604a41f340a5816a108a051c0170a5201440e684690145018e1048586802f005c031815501c6077c0c8845b044d018e031801b0c51018e03181870147066c28a409d83ae025e20d811b0349018e04b80170af2186417a83bb00c606ac0eb80a30aca05ac27f84b5093e058c078812f07520eac2c38099889e1102031c5790c320eec17a809d00c615941e5849880c715e430c83bb013a15940dc810d02c6013c0788515026a04b406e801f0132045c1d4802d00c603041a3834507cd025e00b85790c32161c03fc44f0352095a00bc25b02aa01fc12d81df083e0a741cb8017083e0a740c081df072e04ac20f829d0302061c0ef839703fe053406f801f044e025c290841f053a0e5c0a680df0079025e1f080ec80ff096c0aa825b03be107c14e8397012e005e16182c5086e0c9416480650cfa064c10e807f002e053204bc097083e0a741cb80a502750bbe2ba852103720a5602784588277077c14e841f032204ae10e821f01b6037c069802d08a2030c0c88521009e04ea052c1df083e0a741cb82f503fe053406f801f0aea) (q (ReplayFast.packedGroup 6 0x2be2ec853b0a9a0d542b8407b841205fa034c29d04fe0ca2028c40d037e06b429a856b041201a403d401185a20704067816503c2125424e85ef0022018c35284af09f601bc13b82150842108c13580af0272098417b84a5097a01441ce81a080db07040678165092a12742f780630d4a12bc27d8277042a1084211826b062204e413083b305ee07b407080e301ce051c012803103ee01b4028811281db13ec15340c982ca12742f786a5095e0b7c037407b83b6069a034c06902fd00d603585db025e172403d819101be167c01a85bf009e0e4c0ad8105078603c42eb8389026500d603d85db032206ec2ba85c901be167c108806b025e00d42ee81b90702175c340838909de0c0c3148617072609c40b1403580f600d422b8022806b17242ed807b01be0644035812f0ba20e4c22b815b02160724007801d006a032411381e30a7d01ee035812f0ba201ec2eb80ed0b7e04742cf86810c4e094a08ec5db07260df42e440ed8ba201ac09785c90bb603b41c9811d06fa167a08ec587038201ec2eb85b10b26143c340838906f103b62e8806b00f6175c2c385c90bb617741fe811d07e6008c32b840f0822109c214842b00aa0e4c2ba814d0d52053c1bf826d0b3e08ac1ef838901da0b0c092411d8bb60a242e4407b8b0e176c1ab807b0b7e052c2ee80f902cd01ee2ed8357071e161c06785c90b62164c287829708020fe403d85dd04c604040bf81f1042a12b417983cb0bfe012c02182690aa104062e482970bb60d5c2008239071e0fe403d85dd06fe0e9c15a810101f203bc1bb813f0466107408e42af862a0b5c119805b80b60aba12cc2d704660962128c5c90bb60d5c2008250846708cc12e41c987fa06ac3118431075e10bc18581c885130ff414b828887230f5414c409b889a026a1a7c28f07190c9e20683fb077e079c193842e81370ff4206833505ae0c4c141843101360d3a1c6c3d507220f8a1bcc69b09ce012c02182ef8bfe0a9e2308378850b0e441534223838206b42b9865707f104a609482af05ea010422c40bb871a0d5c05d828501e20eb41114229819e0b6414b83fd046204a415782f506420104114853b093a0bba19dc2570886110419d83a187ae00b21b9c5850af6013c17d8274839314fc0a681c9077a1542042c5b7010a16dc12985ca85db054408a42cb815e04e400942538596094a12fc41503f504d62f485ff04bd04061f9810106e60eb41e683a10842053427f82ed0c2e05540b285bf008204d21e5c10106ae1832010c315052e04a200fc021003d037e01080de86ab00841aa408980420222069c02101a50aa601082a8847b008411e425d8042097201dc0210075095e010825681470084051415f8042057a06bc02101ad04560108114805b008401640d5804203521e4c5d90382160a0e5c6490b0a072c2a241cd839a14f40e0852884c7098c2ee43b185960ec40aa43c381f21a620c1c04f030619fa13ec22b04f90eee1ca823b05650e061c78380876f0e541be43b18c22094a1c0c0f902110df61ae848a82530b6409440858c220552028c03f010a11fc028422f818e08ba194c5bd0a7a0c7c18681fa84ff0c84185831d0651094e116863c8227044c0d040b7816e139a064c0c9045d03ee07d818d0c8904660a284bc810f0ffc1be40218b560e4c13f401f83ae046400f8087004104ce11684c8811302240998253070104ce0eb8119003e03d4099435587fa0ec21a6c315069900860518354803f0224010801f04ba106c08a43b18112075c2098321086a094e1e78252875f10bc13784308113075c044841d0cb10a8602782a0808b011415043a9863602a4218426984f21184134426787d2099c1f243a581d20b021d1c3b908650e5e20e8089034d0e2e01e848100a1083e0e085e902c504f61b8817701de04f410742e586ba0b921c0c3c9077607ea1b2c02307fa0c2c21642c381e615420d1c18303450a0e14b82c282b3106420a841702b109fe13f8283070502ce0da80b281bf064406f40d38322034a1a4c1d70ce50b0e1fe834882cf0fec0b3416b878e05aa14ac3bf0585087e2a3825c82b315a412e414d8b6609720a5c2fb03820a5206fc0df02b2052c10f40df872a0d92069c0d301be053211cc38f04710276015801d0139087e0a680dd0059034e069821e86fb07542ef4109806e04221bcc31104d1042600e810886e305ec05e8176846b08d4157436d841605da1b5c3a507f10d960bb810b003205320fcc20902ed06ee0fc8176816f17fc0dd4069816e01a21a4c2d70c410d1e199841708850d1617d8422806f041401b810886830bfc12d41cd839a06fc2c2432f83060852194c53104b90c9e0d582f504e9066e1ff819a864b0e5434941fd882e07f2188c3af08410c0e079840b0bd61a5217ec2ff039a061c023845885e712b42f48164816704e41a1833f006602c405942ef837e059216fc21500be05a2167c1950d3d0b262258640858b03cc0a342c387160d5c1fd8370832f056c0cb8104857f0f441ad837e857b0e1c2b8856b0aea0f5415e83570ade0e243498566857b0e1c1bf42ab81fe1a1a154c34905021a3214cc335089e10fa142c4010ce90a061ea82aa84f30ec42104277819e086a12fc16504be108a0a4c23b029109ce16382fb067d01fe022804d00fd09c6078810484d3108c210826105ee) (ReplayFast.packedGroup 6 0x19a2059c01f0a49002e005838a815f07a42ef40ab84f20462053c11502ae04c204ec07504aa086204dc033068501ee03d8342812b032c0e382148113153c0d98542810b07ac0bc407d877205aa03dc033004f009c248814680db007c021404b8362012a034c0f50146040a02dc4050bed015600a80d900f90076068801c80a30ebc1dc830f04b9012e0038552808f032c0e38340808719242b081c50a8100e63278553035e1502018c0b50062158201ac18d06ba03dc09e4001806a171400082cf0a3d00d607085c900020b3c2904021882e0ce421f401d81b200b2008c02d04ae0372001c25705c100060c3800305b6000c000806b0bb6172406f845b002216fc16b829707260afc04e80d7003a0894198814c803b037c1c9809d01ae064415d806702be179400e803906a5004600181910bb606ec2ba800100d6172406f845b004200442eb83b10b3d00860d581b701a614fa008c19101be0e02001c001000600442e285db0042174c01a85bb009e0b340aa8275093a17bc17a860709f6094c31e859b0086176434d83610841010e16e8335089a1a3a01ac0110002176c2e2833505ae0a5c30a82bb01d2019c227839b051e08f41a58305014d008600880010bb6171419a800300d6058401a85d9004216ec02782cd02aa1a6c24e85ef070e181c27d863d04fa1082010c2d7052e100430a80e90462008402d4035802200042ed85c500d60584226809b0b76013c166832680371034226843e802f0f541c98016802303840084017812a0a62008c0110006177400b85bf009e0b340aa869b093a17bc1c3860709f618f4210822b075a0d8413285d6802f1724000806b02c20b5c14b83b70b3e04b400b838f06ae0944200810106fe0e9c15d8331055e096200bc5c9052e175c340838909de139c27683030c2e17fc09a80b90aa20e4c0a9816308420acc0788367046e0322008c001002e10342268011083e01a200bc0010b92005c0548055050616fa00bc5c90006000414485bf009e0b340aa8275002e127417a86070c7a08ac00d842d006a167c12985d7071e0d5c318403585ba0e5411d8325049a0ae41cf82870299006e1fd83bb0bae094c2cf4017867a0772001c0030bb6171400080ef0b060f240d6844d0ae2082432f4003800201ac001826301de006c0188209002d00c60b08031040207042b2403181da161200bc1cd039600c4059833502c211241ec80d5006a08040e0801705da159201ac1cb039a16140d680ea80630cd416b8615052e0aec03380310892082c12b817301aa05441a6803909c100c61ec837b005a03540a8834d007203d4083401b8afa07040284003800201ac20f800301de11340288011866a11b2003c06d037e06b429340038b0e06f40d6855105ca15d2000c047000200d400185cd0b82001c1c983d5064a0dfc2cc83570109001e2bf81bd035a152c172856c8007000404480070b76000c2c1400781120b4c0008035000e0dcc00185bd0b6a16842c4850701561654008804b008602ec00d85b8800f0224003815500061274303807b006215da03dc2d30c7a08ac12982950b0100c601a80070112000c055857c800f00d403d81f101120b4c000857b019e0854257861b08160e1c057400385a6055424e86070c7a17bc25784d50d4a013c067800703061a6c10d8003036a085412180310595038e05884a48113000407185bb0b06052c0df81bd035a14ec2a680890ae103be0b083f307da0fd4206841904461614100856481db06b42b940eb869215ca073c3870d4d02ce2bd81c10b7902ae1ea832480f70b2401a406d8aca06dc294405180a215f2000c001008f0b6c01a4001806a0004023401b871e0d5c3444001803600d403d850d0b9a16442d485c505a60a5c000859b0022012c02180bb0ba610041cc835901f203bc1bb83f903fa0eac119400185a6033c2e285a90b2214340e080e70ba601b4025804301da17bc30d816308160d8c00080ab08c2108430f8491099a13fc27e84b309aa085409c80b3058a0bdc0128033039d039e200829705b208c409440bb83820e2420582ef09cd01ee01a83d5072602ec00d81c100d60edc1bf838302560fbc1ab823700f616642e5838908160c0c27784e709da152c30b85ff0172054c0b1842101e20d9c064c107001e092203dc2970382033c064804100f6039c20584ef09ce12cc09a8215056a05a2073c0cf052e070411a82b502fe07c419784ad0bfe083c1b1842080f70a5c0e085a70b1e08d415a807b02fe15bc0f8832f095612b403185e90bfe067c0ce81630842108c1738123073a098408b40bb8036070401a85a30b16170417e85350176170c036839307aa010415f838306fe04341f783f701ce0c3418f825c81cf0ab412582b0817702ec0868238803700d400d804781c2160a00dc03500d6006c07185d90b9a17141fe844b05a6039c2cd804703ce190c2e983c70712153420580f30d2d011e06782d305ea0c8429d8047045e1a6c0b2824502fa1272073c44b081a0b641cd82290ba60cec0ae8019052203ac12783eb0a9a08ac1d680f302c617d41b740e3806a03861c980af87aa080a034c39307aa171c206844b05920e0c140820b021a08f4154401b835606fc0de81ad00a202bc1c983d5057e0dfc1c1806907de0fcc070857300f60adc00d40e1889610c2028c0510b8d)))) (q (q (ReplayFast.packedGroup 6 0x2c000801b0a7e084433581d3002f00d42ed40018312000401080170ab600b420185c30042005c2c585a30a12171405d85c1059a0fb422780ab07aa0034140802f00560a4c04c8597071a082415483ad0ad6028c2a4807f084100b62ad83ff0b8d0086000802d059a0144021801707da00142ae8561019e112c10a8021095e0cec1e2828d0abe186c1ea840b070e0f8a016c2cd00a2010c00b83ed053a0cf419a844f07220a64221803307ae02f402f802d0abe013c024835f080e08242b881a3093a1a94064806f01fa030c0304049866a0fb41c8803300be113c2218205059a08242ec83fb009215bc06486130345018618d85fc80a3010c028807880670fc40194043802e0ffc03082cd080617541f683ef000a020c2e780cf042a12bc2ec861b07aa010c2054061802e100c1f78051059a02ec2c685a50b9617340068599040e0a12006c0bb000a08b41c4869d043a0cac27784e709da0c0425985ff0172085418880cd097e117406d84c3001a01841234051802e0fc41f68335072200cc00d801707da113c14c83d7066a0e44033853b01aa038c039404985320f5c19a844f0a72035419d809b0bfa0c2412e40258962085200bc0170092031c0028025059a062400d8215095a12bc26280770c360a8c06480750816017c1c38243015a112c02840ad889a17642e3859d05ba0522012c1890049029619c8624804b005c0128051059a029425684af030217a403b80c900be02b416482090ada068c075855c815b005c05281810b99029600b80c7000a0852028c01b018e00142e781810429009601280a9002e024401d8051014a0f5421f833304ba0ee41ad80d9021a0e12052c0170122009405485c500a300ec19a820504ba1984104820d00a1009600b801b014a171c00d8417082a07ec19a802500361762052c017003602942e340ab84ae02d2052c0170036020e1c885d88037031c002801a80a30c1c028403380660b02028c29b066a17e201dc3c501a100ce07482ba804b0a2c1ea839304ce111c1f1803b0155006e06b8214802f062400080170896009400d855d058e033c2928017000a00cc010c215095e186c205855b070e157c1ea8021057e064a00dc0250a4a005c18d864300660ee40c9833300360f5c1ee80d506a100960128051000a0614231852c80a3005c22581e90152009e0cd8051085d009600b844d004a0cf405480fc802f009c00b80010ac1005e013801700f302ec000855c802f009c00b40738136081412e4017807e000400b855a807f00042af40278cd6009c0c680050a7a0b340e9857303ca153c1b685c7002200a4017823d00e6173c06785ad042a12ac257806300ee06740cf85d9021e00fc23985e480e7035419a844f0bfa026c052830904bd009e0b0800500f214ac281852f0a5a139427784e700c612cc2ff821504260314066807301da149c0138137033901e605d8079016e17040c6836d002200bc0ff80bb0a1616942c6807f08420eb41d980ad0b9501fe166800509ea13fc27d8063096619e410a8213034a050c041807f033902de166844f0d5a02dc12b8335087a17b41c985c480f3074c05d82cd0ada03d42278335016e01e422140a5814a038e18485fc8177001411040b78416095c06a85fd05ea0c24052843b084613ec08285ec815709bc1a840a5887e0f4c12e809b8632077a039c103017602aa02ec05f00ee0322026c3ff0015001600280ef001500160008004808b112c0424043870e0e2402e85d880670f141918642804b0ffc0f483a8800b07c400280ef0ac2004e164855e800b03bc002800b8002158a002c001083e03bc0128419006200142ab855d0aa607cc0fa80cf05f60b1c21184fd09aa0d0c27d8679008a186c27f80a1031204042058033014a0a7c005804d0482004c0394025800203bc002855d05f60b1c06781f1004a06cc12d832d0abe0f54224402581de00142ae85050aae107c2a9804300490016000818901de07c404d84190aa6001420b84150326038c2ad4005800a149204dc0ef03e2113c32f855a800b02dc16680050a5901e60ac844f066a038c223852707aa01e402f809a81c7113c19a828b0632111c1a883d701a9026e19a83f506ea0e92012c0cf0312040409c809b004a038c1a24101831209dc25685ff0689026e17d80cf03120b342528101095a134404d8276816b113c2218441066e0e8203fc11100fe02d2046c44305e20232082c61b070e102a081c3010205038e16384ff09fa028426a800901c609ca081c3b5084902d605a81a9097904062ff842281fb14fc29b853b072214d207cc0390636115404240898112071433140e181c20e8c21983c702d60e5c29140f58ad6074c29a40f3831e14ca077c1f10d59010e0e3804281db03b429281d70a8103b60e981d10a4502d617c80a48167063432a40438166010a056c399016900fe056803f001502be0c680ae81d706340bd40e985ba03a2003c0070a4903860ed81d90a4502ae0a180aa8183061c060404b8422012a055c1c50155037e0ea866c8097024402540dd838e09aa06cc44f069d02d620180b480630844018406780ce00b2064c0c7009201ba041c0c5010501e6063804900f2032202ec05d0b3901e603c806e81af180406440d3873608f408240d1862e10b2064c1c708e902ee17c84228107033404140b581fa) (ReplayFast.packedGroup 5 0xb541c386a70d3a017c2778175096602840f8809c800f160c2ed8009000e00842ed851f01be00042dd80b301f604ec0c680cf05a6062400783c5077209740bb80a500270834045809e801f008c1ff85db085a0d9417a831d00260974102800f065a07c401240078b06176400e851f000206242dd8007016614ea00ec33d003e14ec0598053031e0db400180f7003a00a400a80550102019406982e2803f03dc2c185d9031e032c0e382ff02ee007c0f881410c06085a004c0270b7602cc29d84050b06063422585d901ee05c402b851f0312001e00480070129009e2c180010a3e00860018015031e05742fd401f832a049c0014013854a016a007c41506d61102006c333060e17f2004c00d023e06240e382d3000e09dc09c82ff019e037402384ff09fa09ec05880a109aa002403d400d8312071c169800704ee04e417f80cf001a051406e804709ea13fc13d80b100c602842468009007a1294266808f05d206840908092801b07c417e86ad0a81001e25685ff01b900060038001001a158c0df81bd035a14fc2a8801f0ae900360038001001a15d40d981b10bba199c29f400d800e0004006853f038e070c2ee80fb0aa10036003800d0cce1772006c0070002071400f8550800f0624000821100260034013804b000d0036009800d0002008400780cf01f200aa007c001001a004c01080f9007202a4166802d035a112c1e3808505ea0c8c1878193001e0f4c10284d3088202fc30d80a30236102a016c001001a004c0108039059a154c15e840b0896021427382f5098a0a82010c00d000206ac0548020805715b40d6855c8027003405480010356004c10481a708960232009c001035608241cb8027001a02a4009807d0056025c02282f50646064c06080f1014d00ae0d583970122112c070844106460f4c10f4013837a004a013c00d0cde0002010c3ff0896009a007c55d03260cfc1968204801b00040068419011200c41f681ab05550036000800f001a00842b981b10a7900860e381b30a4d00360008211001e0734010800d0ac1008600081ab038e07141e08522801f008400780010062022416681ab0056173c067806b01fe06341b6816d008208fc0bd801100be039c01b402b801e0004010803100d6020c11f400f800200840188089059a06ac0d982bd081613bc05080ff031a05b4020817b06e2017c034800f00e10086000800d00d9006e19a8032801b06340fc4005847a0f9a000c1890002001402680010bba002c00080050806175c00085930b62176c00282cd0b9200341dd859e800b00040058001003617741668005015e14fc0638215095e0174075401b8002)) (q (ReplayFast.packedGroup 3 0x1c2e685db001216ec000851f00061714032801a8007160c00485bb0002147c2ed80070b9a000c226840d007602ac149802901ca003412e83b907a60012001c583001216ec000851f031e000c02985f68007160c00485bb0002147c2ed8003041203cc2e240038022000c0f740118b0600242dd80010c5a147a001c583001216ec000851f031e176c0018029002a01a2004c5db0b061014059853b002606341b680f702de05c402080570a3e08fc063801103f20dc4004801900d207ba009c5db0166101400385cd062611342068431085a07541e283b904ba11341998013068d003e1b880d28013147c0c4859b0212) (q (ReplayFast.packedGroup 2 0x240c680010bba021c1088016800303dc00480110a4200042df84050d66016429f8041031a0034007812c801b0624063818d002612bc1b4800c802701dc037805f01d50026004858680230664175400d838e1ac2004c0f7000e065a001c2030005001e1c98002800b0f54001c03f0006062c2ed40038b06) (ReplayFast.packedGroup 0 0x1000e000a000c0050016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2034938 : (runProg 5 (evenMask 217) (s2034938,get4 s2034938 0) p2034938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h60 h64 h81 h84 h91 h120
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s2034938 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1588,(R u121 Z2980 121),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z598,(R u101 (R u71 Z1999 71) 101),Z3427,Z598⟩,⟨(R u84 Z903 84),Z2346,Z3881,(R u84 Z903 84)⟩,⟨Z1394,(R (R Z2644 u83 83) u123 123),Z4073,Z1394⟩⟩,⟨⟨Z293,Z1655,(R (R (R Z3180 u58 58) u61 61) u64 64),Z293⟩,⟨Z695,(R (R Z2140 u41 41) u58 58),Z3589,Z695⟩,⟨Z1079,Z2374,(R Z3959 u63 63),Z1079⟩,⟨(R (R Z1472 u25 25) u61 61),(R u101 Z2734 101),Z4114,(R (R Z1472 u25 25) u61 61)⟩⟩,⟨⟨Z440,Z1830,(R Z3259 u123 123),Z440⟩,⟨Z754,(R Z2222 u123 123),Z3670,Z754⟩,⟨Z1182,(R Z2460 u64 64),Z3999,Z1182⟩,⟨Z1513,(R u120 Z2791 120),(R Z4140 u43 43),Z1513⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R u37 Z1913 37),Z3321,(R (R Z519 u27 27) u43 43)⟩,⟨Z799,Z2264,Z3830,Z799⟩,⟨Z1288,Z2553,Z4032,Z1288⟩,⟨Z1541,(R u120 Z2899 120),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 Z1592 91),(R u60 (R u59 Z3062 59) 60),(R u7 (R u1 Z89 1) 7)⟩,⟨Z635,(R u120 Z2049 120),Z3439,Z635⟩,⟨(R u84 (R Z1020 u83 83) 84),Z2359,(R Z3923 u43 43),(R u84 (R Z1020 u83 83) 84)⟩,⟨(R u60 Z1413 60),(R u60 Z2661 60),Z4085,(R u60 Z1413 60)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1672 1) 37),Z3187,(R u71 Z320 71)⟩,⟨Z703,Z2164,Z3613,Z703⟩,⟨Z1122,Z2380,Z3965,Z1122⟩,⟨(R Z1498 u89 89),(R u101 Z2742 101),(R Z4122 u51 51),(R Z1498 u89 89)⟩⟩,⟨⟨Z453,Z1842,(R Z3263 u123 123),Z453⟩,⟨Z771,(R u60 Z2237 60),Z3712,Z771⟩,⟨(R u84 Z1209 84),Z2465,(R Z4009 u43 43),(R u84 Z1209 84)⟩,⟨Z1517,(R u120 Z2795 120),(R (R Z4146 u43 43) u63 63),Z1517⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R u101 Z1936 101),Z3331,(R (R Z541 u67 67) u73 73)⟩,⟨Z804,(R u37 Z2291 37),Z3860,Z804⟩,⟨Z1326,(R (R Z2562 u49 49) u58 58),Z4055,Z1326⟩,⟨Z1545,(R u120 Z2910 120),Z1545,Z1545⟩⟩⟩,⟨⟨⟨Z159,Z1606,(R u121 Z3137 121),Z159⟩,⟨Z652,(R u120 Z2056 120),Z3550,Z652⟩,⟨Z1032,Z2366,Z3939,Z1032⟩,⟨(R u91 (R u84 Z1425 84) 91),(R u120 Z2679 120),(R Z4093 u51 51),(R u91 (R u84 Z1425 84) 91)⟩⟩,⟨⟨(R u7 Z340 7),Z1752,Z3207,(R u7 Z340 7)⟩,⟨(R u7 Z725 7),Z2168,Z3618,(R u7 Z725 7)⟩,⟨Z1126,Z2409,Z3970,Z1126⟩,⟨Z1503,Z2762,(R Z4130 u63 63),Z1503⟩⟩,⟨⟨Z459,(R u37 (R Z1888 u5 5) 37),(R u120 Z3299 120),Z459⟩,⟨Z785,Z2241,Z3759,Z785⟩,⟨(R u84 Z1220 84),Z2485,(R Z4016 u63 63),(R u84 Z1220 84)⟩,⟨Z1531,(R u120 Z2833 120),(R Z4152 u63 63),Z1531⟩⟩,⟨⟨Z570,(R u101 Z1940 101),Z3339,Z570⟩,⟨Z864,(R u101 Z2317 101),Z3866,Z864⟩,⟨(R Z1338 u89 89),Z2588,(R Z4060 u51 51),(R Z1338 u89 89)⟩,⟨Z1553,(R u121 Z2933 121),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z1631 u64 64),(R u121 Z3144 121),(R u84 Z186 84)⟩,⟨Z687,(R u121 Z2096 121),Z3566,Z687⟩,⟨(R u81 Z1054 81),Z2370,Z3950,(R u81 Z1054 81)⟩,⟨(R u84 Z1434 84),(R u120 (R u84 Z2686 84) 120),Z4107,(R u84 Z1434 84)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1791 u43 43) u51 51),Z3245,(R u71 Z367 71)⟩,⟨(R u71 Z745 71),(R Z2217 u123 123),Z3658,(R u71 Z745 71)⟩,⟨(R u7 Z1137 7),Z2420,Z3974,(R u7 Z1137 7)⟩,⟨Z1507,(R u120 Z2781 120),Z4134,Z1507⟩⟩,⟨⟨Z485,(R u101 Z1895 101),Z3306,Z485⟩,⟨Z795,Z2251,Z3778,Z795⟩,⟨(R u84 Z1225 84),(R u121 (R u81 Z2523 81) 121),Z4024,(R u84 Z1225 84)⟩,⟨Z1535,Z2850,(R Z4160 u51 51),Z1535⟩⟩,⟨⟨Z584,(R u37 (R u7 Z1971 7) 37),Z3385,Z584⟩,⟨(R u84 (R u81 Z894 81) 84),Z2335,Z3875,(R u84 (R u81 Z894 81) 84)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2593,Z4069,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u91 Z1580 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1589,(R u121 Z2981 121),(R u1 Z38 1)⟩,⟨Z599,(R u101 (R u71 Z2000 71) 101),Z3433,Z599⟩,⟨(R u84 (R Z1017 u83 83) 84),Z2348,Z3897,(R u84 (R Z1017 u83 83) 84)⟩,⟨Z1406,(R (R Z2645 u83 83) u123 123),(R Z4074 u51 51),Z1406⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1656,(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z294 u66 66) u69 69)⟩,⟨Z698,(R (R Z2141 u41 41) u58 58),Z3591,Z698⟩,⟨Z1083,Z2375,Z3961,Z1083⟩,⟨(R Z1494 u89 89),(R u101 Z2736 101),(R Z4116 u43 43),(R Z1494 u89 89)⟩⟩,⟨⟨Z443,Z1834,(R Z3260 u123 123),Z443⟩,⟨Z758,Z2223,Z3689,Z758⟩,⟨Z1184,(R Z2461 u64 64),Z4001,Z1184⟩,⟨Z1514,(R u120 Z2792 120),(R Z4141 u43 43),Z1514⟩⟩,⟨⟨(R u91 Z525 91),(R u101 Z1932 101),Z3322,(R u91 Z525 91)⟩,⟨Z800,(R Z2270 u124 124),Z3854,Z800⟩,⟨(R (R Z1310 u25 25) u58 58),Z2554,(R Z4033 u63 63),(R (R Z1310 u25 25) u58 58)⟩,⟨Z1542,(R u120 Z2906 120),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u91 Z1597 91),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z646 u69 69) u73 73),(R u120 Z2051 120),Z3443,(R (R Z646 u69 69) u73 73)⟩,⟨(R u84 (R Z1021 u83 83) 84),Z2361,Z3925,(R u84 (R Z1021 u83 83) 84)⟩,⟨(R u91 Z1421 91),(R u120 Z2674 120),(R Z4087 u43 43),(R u91 Z1421 91)⟩⟩,⟨⟨(R u71 Z321 71),Z1712,Z3188,(R u71 Z321 71)⟩,⟨Z704,Z2165,Z3614,Z704⟩,⟨Z1123,Z2381,Z3966,Z1123⟩,⟨Z1500,(R u101 Z2746 101),(R Z4123 u51 51),Z1500⟩⟩,⟨⟨Z454,Z1846,(R u120 Z3292 120),Z454⟩,⟨Z774,Z2238,Z3713,Z774⟩,⟨(R u84 Z1213 84),Z2482,Z4010,(R u84 Z1213 84)⟩,⟨Z1518,Z2796,Z4147,Z1518⟩⟩,⟨⟨Z546,(R u101 Z1937 101),Z3333,Z546⟩,⟨Z805,(R u101 Z2304 101),Z3861,Z805⟩,⟨Z1331,(R (R Z2563 u49 49) u58 58),(R Z4057 u43 43),Z1331⟩,⟨Z1546,(R u120 Z2911 120),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z1628 u64 64),(R u121 Z3138 121),(R Z164 u20 20)⟩,⟨Z676,(R u120 Z2057 120),Z3551,Z676⟩,⟨(R (R Z1046 u5 5) u17 17),Z2367,Z3941,(R (R Z1046 u5 5) u17 17)⟩,⟨(R u91 Z1426 91),(R u120 (R u84 Z2680 84) 120),(R Z4101 u63 63),(R u91 Z1426 91)⟩⟩,⟨⟨(R u7 Z344 7),Z1755,Z3208,(R u7 Z344 7)⟩,⟨(R u71 Z739 71),Z2169,Z3619,(R u71 Z739 71)⟩,⟨Z1127,Z2411,Z3971,Z1127⟩,⟨Z1504,Z2771,(R Z4131 u63 63),Z1504⟩⟩,⟨⟨Z478,(R u101 Z1889 101),Z3300,Z478⟩,⟨Z787,(R u60 Z2242 60),Z3760,Z787⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2486,Z4018,(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1532,(R u120 Z2834 120),(R Z4153 u51 51),Z1532⟩⟩,⟨⟨Z571,(R u101 Z1941 101),Z3351,Z571⟩,⟨Z882,Z2325,Z3868,Z882⟩,⟨(R u91 Z1373 91),Z2589,Z4063,(R u91 Z1373 91)⟩,⟨Z1555,(R u121 Z2939 121),Z1555,Z1555⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z1632 u64 64),(R u121 Z3149 121),(R u84 Z187 84)⟩,⟨Z690,(R u121 Z2102 121),Z3568,Z690⟩,⟨Z1058,Z2371,Z3953,Z1058⟩,⟨(R u84 Z1437 84),(R u120 (R u84 Z2692 84) 120),(R Z4109 u51 51),(R u84 Z1437 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1799,Z3252,(R u71 Z368 71)⟩,⟨(R u71 Z746 71),(R Z2219 u123 123),Z3661,(R u71 Z746 71)⟩,⟨(R u71 Z1163 71),Z2427,(R Z3975 u51 51),(R u71 Z1163 71)⟩,⟨Z1510,(R u120 Z2783 120),(R Z4135 u51 51),Z1510⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u101 Z1901 101),(R u120 Z3310 120),(R (R Z487 u66 66) u73 73)⟩,⟨Z796,Z2253,Z3780,Z796⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u121 Z2525 121),(R Z4026 u43 43),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1536,Z2858,(R (R Z4161 u51 51) u63 63),Z1536⟩⟩,⟨⟨Z588,(R u37 (R u7 Z1973 7) 37),Z3386,Z588⟩,⟨(R u81 Z895 81),Z2341,Z3876,(R u81 Z895 81)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2626,Z4070,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨(R u91 Z1584 91),(R u121 Z2977 121),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u91 Z1590 91),(R u121 Z2982 121),(R u1 Z39 1)⟩,⟨(R Z621 u5 5),(R Z2035 u56 56),Z3434,(R Z621 u5 5)⟩,⟨(R u84 (R Z1018 u83 83) 84),Z2356,Z3903,(R u84 (R Z1018 u83 83) 84)⟩,⟨(R u60 Z1407 60),(R (R Z2646 u83 83) u123 123),Z4077,(R u60 Z1407 60)⟩⟩,⟨⟨(R u7 Z304 7),Z1657,(R (R Z3184 u58 58) u64 64),(R u7 Z304 7)⟩,⟨Z699,Z2150,Z3610,Z699⟩,⟨Z1108,Z2376,Z3962,Z1108⟩,⟨(R Z1495 u89 89),(R u101 Z2738 101),Z4118,(R Z1495 u89 89)⟩⟩,⟨⟨Z444,Z1837,Z3261,Z444⟩,⟨Z764,(R u60 Z2235 60),Z3708,Z764⟩,⟨Z1196,Z2463,Z4002,Z1196⟩,⟨Z1515,(R u120 Z2793 120),(R (R Z4142 u43 43) u51 51),Z1515⟩⟩,⟨⟨(R u91 Z529 91),(R u101 Z1933 101),Z3323,(R u91 Z529 91)⟩,⟨Z802,(R Z2274 u124 124),Z3858,Z802⟩,⟨(R (R Z1311 u25 25) u58 58),Z2557,Z4050,(R (R Z1311 u25 25) u58 58)⟩,⟨Z1543,(R u120 Z2907 120),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1598 91),(R u121 Z3132 121),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z647 u69 69) u73 73),(R u120 Z2053 120),Z3458,(R (R Z647 u69 69) u73 73)⟩,⟨Z1023,Z2362,(R Z3929 u51 51),Z1023⟩,⟨(R u91 (R u84 Z1422 84) 91),Z2676,Z4089,(R u91 (R u84 Z1422 84) 91)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1726,Z3205,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z716 7),Z2166,Z3615,(R u7 Z716 7)⟩,⟨Z1124,Z2382,Z3968,Z1124⟩,⟨Z1501,Z2753,Z4128,Z1501⟩⟩,⟨⟨Z455,Z1865,Z3293,Z455⟩,⟨Z775,(R u60 Z2239 60),Z3754,Z775⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2483,(R Z4012 u51 51),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1519,Z2798,(R Z4148 u51 51),Z1519⟩⟩,⟨⟨Z567,(R u101 Z1938 101),Z3335,Z567⟩,⟨(R u81 (R u65 Z843 65) 81),(R u101 Z2310 101),Z3863,(R u81 (R u65 Z843 65) 81)⟩,⟨(R Z1335 u89 89),(R (R Z2565 u49 49) u58 58),Z4058,(R Z1335 u89 89)⟩,⟨Z1547,(R u121 Z2931 121),Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z1629 u64 64),(R u121 Z3142 121),(R u84 Z184 84)⟩,⟨Z680,Z2059,Z3563,Z680⟩,⟨Z1051,Z2368,Z3945,Z1051⟩,⟨(R u91 (R u84 Z1428 84) 91),(R u84 Z2683 84),Z4105,(R u91 (R u84 Z1428 84) 91)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1761 u66 66) u97 97),Z3209,(R u71 Z365 71)⟩,⟨(R u71 Z740 71),Z2205,Z3620,(R u71 Z740 71)⟩,⟨Z1128,Z2414,(R Z3972 u43 43),Z1128⟩,⟨Z1505,Z2773,(R Z4132 u43 43),Z1505⟩⟩,⟨⟨Z479,(R u101 Z1891 101),(R u120 Z3304 120),Z479⟩,⟨Z788,(R u60 Z2243 60),Z3762,Z788⟩,⟨(R u120 Z1223 120),Z2487,Z4019,(R u120 Z1223 120)⟩,⟨Z1533,(R u120 Z2837 120),Z4156,Z1533⟩⟩,⟨⟨Z572,Z1957,Z3382,Z572⟩,⟨(R u84 (R u81 Z891 81) 84),Z2329,Z3873,(R u84 (R u81 Z891 81) 84)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2590,(R Z4064 u63 63),(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨Z1556,(R u121 Z2940 121),Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1653,(R u121 Z3150 121),(R (R Z189 u66 66) u67 67)⟩,⟨Z691,Z2117,Z3569,Z691⟩,⟨(R Z1073 u69 69),Z2372,Z3954,(R Z1073 u69 69)⟩,⟨(R (R Z1469 u25 25) u61 61),(R u37 Z2710 37),Z4112,(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨Z386,(R (R Z1813 u67 67) u97 97),Z3257,Z386⟩,⟨(R u71 Z748 71),(R Z2220 u123 123),Z3663,(R u71 Z748 71)⟩,⟨(R u71 Z1169 71),Z2435,Z3978,(R u71 Z1169 71)⟩,⟨Z1511,Z2788,Z4138,Z1511⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3318,(R (R Z490 u66 66) u73 73)⟩,⟨Z797,Z2254,Z3810,Z797⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u121 (R u81 Z2529 81) 121),Z4027,(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1539,(R u120 Z2888 120),(R Z4167 u63 63),Z1539⟩⟩,⟨⟨Z593,(R u101 (R u71 Z1988 71) 101),Z3388,Z593⟩,⟨(R u81 Z899 81),Z2342,Z3878,(R u81 Z899 81)⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),(R Z2641 u123 123),(R Z4071 u43 43),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,⟨(R u91 Z1585 91),(R u121 Z2978 121),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u91 Z1591 91),(R Z2998 u124 124),(R u1 Z45 1)⟩,⟨Z628,Z2048,Z3437,Z628⟩,⟨(R u84 (R Z1019 u83 83) 84),Z2358,Z3921,(R u84 (R Z1019 u83 83) 84)⟩,⟨(R u60 Z1410 60),Z2647,(R Z4078 u63 63),(R u60 Z1410 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1658,Z3186,(R u7 (R Z317 u5 5) 7)⟩,⟨Z702,Z2158,Z3612,Z702⟩,⟨Z1112,Z2378,Z3964,Z1112⟩,⟨(R Z1496 u89 89),(R u101 Z2740 101),Z4120,(R Z1496 u89 89)⟩⟩,⟨⟨Z452,Z1839,(R Z3262 u123 123),Z452⟩,⟨Z770,Z2236,Z3710,Z770⟩,⟨(R (R Z1205 u20 20) u56 56),Z2464,Z4007,(R (R Z1205 u20 20) u56 56)⟩,⟨Z1516,(R u120 Z2794 120),(R Z4145 u43 43),Z1516⟩⟩,⟨⟨(R u91 Z538 91),(R u101 Z1934 101),Z3325,(R u91 Z538 91)⟩,⟨Z803,(R u37 Z2285 37),Z3859,Z803⟩,⟨(R (R Z1312 u25 25) u58 58),Z2560,Z4053,(R (R Z1312 u25 25) u58 58)⟩,⟨Z1544,(R u120 Z2909 120),Z1544,Z1544⟩⟩⟩,⟨⟨⟨Z141,Z1603,(R u121 Z3136 121),Z141⟩,⟨(R (R Z651 u69 69) u73 73),(R u120 Z2054 120),Z3525,(R (R Z651 u69 69) u73 73)⟩,⟨Z1025,Z2365,(R Z3937 u63 63),Z1025⟩,⟨(R u91 Z1423 91),(R u84 Z2677 84),Z4091,(R u91 Z1423 91)⟩⟩,⟨⟨Z334,Z1749,Z3206,Z334⟩,⟨(R u7 Z722 7),Z2167,Z3616,(R u7 Z722 7)⟩,⟨Z1125,(R (R Z2408 u43 43) u63 63),Z3969,Z1125⟩,⟨Z1502,Z2758,Z4129,Z1502⟩⟩,⟨⟨Z456,Z1870,(R u120 Z3298 120),Z456⟩,⟨Z777,(R u60 Z2240 60),Z3756,Z777⟩,⟨(R u84 Z1219 84),Z2484,Z4015,(R u84 Z1219 84)⟩,⟨Z1528,Z2799,Z4151,Z1528⟩⟩,⟨⟨Z569,(R u101 Z1939 101),Z3337,Z569⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),(R u101 Z2311 101),Z3864,(R (R (R u81 Z859 81) u83 83) u89 89)⟩,⟨(R Z1336 u89 89),(R (R Z2566 u49 49) u58 58),Z4059,(R Z1336 u89 89)⟩,⟨Z1550,(R u121 Z2932 121),Z1550,Z1550⟩⟩⟩,⟨⟨⟨Z185,(R Z1630 u64 64),(R u121 Z3143 121),Z185⟩,⟨Z682,(R u121 Z2093 121),Z3564,Z682⟩,⟨Z1053,Z2369,Z3948,Z1053⟩,⟨(R u84 Z1431 84),(R u120 Z2685 120),(R Z4106 u43 43),(R u84 Z1431 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1765,Z3210,(R u71 Z366 71)⟩,⟨(R u71 Z742 71),Z2214,Z3645,(R u71 Z742 71)⟩,⟨(R u7 Z1132 7),Z2418,Z3973,(R u7 Z1132 7)⟩,⟨Z1506,(R Z2776 u56 56),Z4133,Z1506⟩⟩,⟨⟨Z482,(R u101 Z1892 101),(R u120 Z3305 120),Z482⟩,⟨Z794,Z2250,Z3763,Z794⟩,⟨(R u120 Z1224 120),(R u121 Z2516 121),Z4023,(R u120 Z1224 120)⟩,⟨Z1534,(R u120 Z2841 120),(R Z4157 u63 63),Z1534⟩⟩,⟨⟨Z576,(R u37 (R u7 Z1962 7) 37),Z3384,Z576⟩,⟨(R u84 (R u81 Z892 81) 84),Z2332,Z3874,(R u84 (R u81 Z892 81) 84)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2591,Z4067,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨(R (R Z1579 u27 27) u63 63),(R u121 Z2942 121),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩⟩⟩,⟨⟨⟨Z287,Z1654,Z3158,Z287⟩,⟨Z694,(R (R Z2138 u41 41) u58 58),Z3570,Z694⟩,⟨Z1076,Z2373,(R Z3955 u51 51),Z1076⟩,⟨(R (R Z1470 u25 25) u61 61),(R u101 Z2729 101),(R Z4113 u63 63),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1814 u67 67) u97 97),(R Z3258 u123 123),(R u1 Z398 1)⟩,⟨(R u71 Z751 71),(R Z2221 u123 123),Z3665,(R u71 Z751 71)⟩,⟨(R u71 Z1171 71),(R Z2458 u64 64),(R Z3979 u63 63),(R u71 Z1171 71)⟩,⟨Z1512,(R u120 Z2790 120),(R Z4139 u63 63),Z1512⟩⟩,⟨⟨Z493,(R u37 Z1910 37),Z3319,Z493⟩,⟨Z798,Z2262,Z3823,Z798⟩,⟨(R u120 Z1228 120),Z2541,(R Z4029 u51 51),(R u120 Z1228 120)⟩,⟨Z1540,(R u120 Z2894 120),Z1540,Z1540⟩⟩,⟨⟨Z597,(R u101 (R u71 Z1997 71) 101),Z3424,Z597⟩,⟨(R u84 Z901 84),Z2345,Z3879,(R u84 Z901 84)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R Z2642 u83 83) u123 123),Z4072,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R u91 Z1586 91),(R u121 Z2979 121),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2034938 ok2034938)
