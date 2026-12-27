import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2197784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (lf 10920940888539839889416) (lf 122610110881991) (lf 3522821)) (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 170428463505430) (lf 15101305051) (lf 3178821)) (node (lf 7895918115861830975622) (lf 35738356211743) (lf 66527500754985) (lf 3539327)) (node (lf 35736342732825) (lf 114912455614661) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 11068316686594672508964) (lf 53332287332425) (lf 3408153)) (node (node (lf 11879456905) (lf 16643981412) (lf 11879456905) (lf 11879456905)) (lf 16711688373) (lf 123710025195735) (lf 3375445)) (node (lf 32437539397651) (lf 140200551866543) (lf 199018987479082) (lf 12885426183)) (node (lf 7084274890716363292816) (lf 1794243) (lf 70927023726687) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 136903762043081) (lf 3375401)) (node (lf 46732801155093) (lf 11584834534455803985946) (lf 106390194929469984315408416) (lf 3490145)) (node (lf 33537319477269) (lf 11806492703664571285536) (lf 16040927441) (lf 85772107743256)) (node (lf 24741763391493) (lf 53331750395921) (lf 70926620958785) (lf 15033172012))) (node (node (node (lf 24740957921293) (lf 13422592072) (lf 24740957921293) (lf 24740957921293)) (lf 12550856883) (lf 1794139) (lf 3473719)) (node (lf 7822122132367603810436) (lf 35738221912093) (lf 1612349146718330950) (lf 3482023)) (node (lf 6375596059) (lf 109964384813188) (lf 991333) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 12544200349672429617172) (lf 17249018081) (lf 12080414772)))) (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 9076770979996205891734) (lf 3326217)) (node (node (lf 2214731789) (lf 136353669906516) (lf 2214731789) (lf 2214731789)) (lf 12282388631) (lf 15101305045) (lf 3342663)) (node (lf 13745439023113) (lf 34638576148527) (lf 66527500509225) (lf 10469212167)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 17249018073) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 66526426865689) (lf 3522841)) (node (node (lf 1812127763) (lf 139654620758136) (lf 1812127763) (lf 1812127763)) (lf 16711688361) (lf 140202699612319) (lf 3359063)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 69826438291503) (lf 1105999)) (node (lf 1335331) (lf 5436448781) (lf 1720445434923434046) (lf 136350717116456))) (node (node (node (lf 22541666230281) (lf 819267) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 136904298930389) (lf 3506473)) (node (lf 99516339626131) (lf 9224227824150620029098) (lf 9445746397716005191888) (lf 3539301)) (node (lf 85837127663781805736230924) (lf 1614019) (lf 1153052362061512880) (lf 100065759117336)) (node (lf 88255274414894044026257412) (lf 15101206729) (lf 17249067233) (lf 17046683692))) (node (node (node (lf 10470137988) (lf 14227767375) (lf 10470137988) (lf 10470137988)) (lf 6863008549520194945170) (lf 16846135515) (lf 3391803)) (node (lf 30238650343447) (lf 12685107381) (lf 128108608643271) (lf 3449251)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 827445) (lf 10469343260)) (node (lf 6715398561535624495238) (lf 121510330671253) (lf 3195139) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 116560715481146) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 53332287348821) (lf 3260687)) (node (node (lf 5435957257) (lf 126458199326806) (lf 5435957257) (lf 5435957257)) (lf 12953510069) (lf 1008927827197329564) (lf 3490121)) (node (lf 10330573011789929414664) (lf 96114251522628260181950494) (lf 136904835915977) (lf 360455)) (node (lf 53330676293649) (lf 647245) (lf 2056411) (lf 102265856147496))) (node (node (node (lf 73735) (lf 126456722931776) (lf 73735) (lf 73735)) (lf 12819243183) (lf 66526426767385) (lf 3326235)) (node (lf 1220629) (lf 1116998272919437480) (lf 9371954918370892693662) (lf 3539287)) (node (lf 120409073868947) (lf 70922862583857) (lf 16040911023) (lf 15033171975)) (node (lf 11476983971) (lf 778319) (lf 9445881521099734106302) (lf 12482723884))) (node (node (node (lf 110511187370117) (lf 16643981379) (lf 110511187370117) (lf 110511187370117)) (lf 12953460911) (lf 136903762026649) (lf 3375405)) (node (lf 117108525703317) (lf 1548349) (lf 9445746397715736690848) (lf 3539303)) (node (lf 8117288054694580748428) (lf 1613893) (lf 2023603) (lf 13087473688)) (node (lf 1368103) (lf 14430150867) (lf 17249067233) (lf 12080144436))) (node (node (node (lf 647215) (lf 819279) (lf 647215) (lf 647215)) (lf 103915996995733) (lf 9224371956933029675162) (lf 3277119)) (node (lf 47832447049751) (lf 12685058205) (lf 8781695141208057757862) (lf 3219847)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 16712130775) (lf 105563585773596)) (node (lf 22542605918217) (lf 990909030104334484) (lf 3326211) (lf 109963377180726)))) (node (node (node (node (lf 873787397950718084) (lf 126456320278586) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 53332287348761) (lf 3195157)) (node (node (lf 82209907429036952849055752) (lf 126458870415456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711688375) (lf 69825498701911) (lf 3342667)) (node (lf 14563942553) (lf 140200686117039) (lf 16712016041) (lf 12214255623)) (node (lf 123705863938193) (lf 876611) (lf 16846119099) (lf 109962437656616))) (node (node (node (lf 1122439) (lf 13423370312) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 119311441764505) (lf 3522847)) (node (lf 29139004497941) (lf 1531963) (lf 106390194929471084095537232) (lf 3375457)) (node (lf 1286173) (lf 11806492703664705601584) (lf 1958121) (lf 15436144742)) (node (lf 8338730055520019054755) (lf 1827023) (lf 2105473) (lf 13422362668))) (node (node (node (lf 6198790635083801870468) (lf 13893173320) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282405043) (lf 136903761928345) (lf 3391797)) (node (lf 117108525670533) (lf 33539064504365) (lf 1603338648727093284) (lf 3260783)) (node (lf 8117414157133615890572) (lf 55530236715013) (lf 1859795) (lf 116558433779736)) (node (lf 56628003282983) (lf 14430134419) (lf 17249018049) (lf 13893009460))) (node (node (node (lf 1433745) (lf 16643981391) (lf 1433745) (lf 1433745)) (lf 846776247694688404) (lf 53332555767885) (lf 3440961)) (node (lf 118208171548823) (lf 35738356244527) (lf 66527500755045) (lf 3408255)) (node (lf 14966841503) (lf 44535120437257) (lf 17114783927) (lf 10469629980)) (node (lf 57727112241161) (lf 1540282755513507862) (lf 3416479) (lf 117659958689846))))) (node (node (node (node (node (lf 548899) (lf 139650191573046) (lf 548899) (lf 548899)) (lf 10920940892388331929608) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 170427993604118) (lf 14832853205) (lf 3195205)) (node (lf 7896026205551489900678) (lf 69823350956087) (lf 57731273269289) (lf 3244417)) (node (lf 53328528777241) (lf 119310502125765) (lf 1693423836756508760) (lf 10469802012))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (lf 11068316686594672508940) (lf 66526963769429) (lf 3424537)) (node (node (lf 14027071633) (lf 17046683748) (lf 14027071633) (lf 14027071633)) (lf 12148088985) (lf 140202833862875) (lf 3391829)) (node (lf 50031738724379) (lf 140200551866527) (lf 1957999) (lf 12886007872)) (node (lf 8265006124671624773784) (lf 14631420098) (lf 70927023595583) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605737) (lf 119311441666201) (lf 3408169)) (node (lf 46731190509573) (lf 1414163272302936090) (lf 123709890961617) (lf 3514795)) (node (lf 51131384569877) (lf 12953575601) (lf 2105577) (lf 92369177608216)) (node (lf 55528357437477) (lf 53331750363153) (lf 1729453183866962016) (lf 819244))) (node (node (node (lf 24740957888517) (lf 126457259802696) (lf 24740957888517) (lf 24740957888517)) (lf 12282388643) (lf 6376087579) (lf 3506487)) (node (lf 1237015) (lf 33538661785629) (lf 1612349146718330918) (lf 3252619)) (node (lf 6375596055) (lf 116561454579844) (lf 991317) (lf 136349643374616)) (node (lf 127004935774371) (lf 121510599237843) (lf 17249018049) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 9076798002144061472918) (lf 3162383)) (node (node (lf 5435957261) (lf 139652204838996) (lf 5435957261) (lf 5435957261)) (lf 12819292327) (lf 123709890928797) (lf 3375433)) (node (lf 18143619768329) (lf 34638576148511) (lf 13282196222757368004680) (lf 10470088732)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 16712016089) (lf 11274649640))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 66526963769417) (lf 3195163)) (node (lf 10134659219) (lf 16711688345) (lf 140202699579551) (lf 3424599)) (node (lf 102814874558611) (lf 9371810785588751483038) (lf 13503516619794991923246) (lf 1695879)) (node (lf 2617548835) (lf 6241755205) (lf 1720445434923302974) (lf 139649252048936))) (node (node (node (lf 40133852274697) (lf 1597540) (lf 40133852274697) (lf 40133852274697)) (lf 11215841098488869093392) (lf 123709622493337) (lf 3522857)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 8302034753247350751392) (lf 3359079)) (node (lf 103914654638235) (lf 1630403) (lf 2056439) (lf 102264782405656)) (node (lf 99517145063587) (lf 14027399313) (lf 17249067201) (lf 100067638165556))) (node (node (node (lf 139271) (lf 14228774996) (lf 139271) (lf 139271)) (lf 1482805) (lf 14832853147) (lf 3440955)) (node (lf 47830836387863) (lf 12685107357) (lf 127008828350631) (lf 3506553)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 696373) (lf 98966515908636)) (node (lf 8486285992611741450374) (lf 990910679573217476) (lf 3227907) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 32438747488291) (lf 48934106603545) (lf 3293455)) (node (node (lf 3288604689) (lf 136353804124246) (lf 3288604689) (lf 3288604689)) (lf 12282405033) (lf 1826911) (lf 3539273)) (node (lf 10330573015638421454856) (lf 106115691405495) (lf 136904835915945) (lf 1105964)) (node (lf 123705863954589) (lf 630851) (lf 2056379) (lf 105564391079976))) (node (node (node (lf 188423) (lf 136352327729216) (lf 188423) (lf 188423)) (lf 11745452199) (lf 123709622509781) (lf 3391773)) (node (lf 15944596496403) (lf 1116998272919437464) (lf 9371950412022486253726) (lf 3195229)) (node (lf 837756402579759250) (lf 70922862583841) (lf 17114718383) (lf 15033491552)) (node (lf 12013854883) (lf 909391) (lf 9445881521099733975230) (lf 12885426220))) (node (node (node (lf 92919001391241) (lf 16644595832) (lf 92919001391241) (lf 92919001391241)) (lf 11879653521) (lf 136904298930377) (lf 3391789)) (node (lf 117108257235077) (lf 35738222026805) (lf 9445746396616225063072) (lf 3211625)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 2056419) (lf 109961363914776)) (node (lf 30239321546787) (lf 14698586323) (lf 17249067201) (lf 13087703092))) (node (node (node (lf 9961593105864873607174) (lf 1695844) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685058213) (lf 1810525) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 864795044787683484) (lf 9076843046387410583718) (lf 3416479)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 16712130743) (lf 10469531676)) (node (lf 57727112241189) (lf 990910679573102740) (lf 3350935) (lf 12214460470)))) (node (node (node (node (lf 1089541) (lf 136351925076026) (lf 1089541) (lf 1089541)) (lf 11678343330) (lf 66526426882121) (lf 3211543)) (node (node (lf 9731940489) (lf 136354475212896) (lf 9731940489) (lf 9731940489)) (lf 16711606441) (lf 53332690001951) (lf 3178833)) (node (lf 7969714099905612644488) (lf 140200686117023) (lf 15638012073) (lf 12214919222)) (node (lf 123705863905425) (lf 876635) (lf 17248788669) (lf 11274936360))) (node (node (node (lf 1237127) (lf 1597519) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 123709622509769) (lf 3195173)) (node (lf 46731190542357) (lf 11584834534455803985946) (lf 106389051217826615441096736) (lf 3408225)) (node (lf 51129505521691) (lf 11806492703664705601568) (lf 2105583) (lf 16643981319)) (node (lf 1351717) (lf 1958095) (lf 70927023808609) (lf 1695788))) (node (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 8265118743802991411352) (lf 3359031)) (node (lf 117110136348821) (lf 33539064438813) (lf 1892455) (lf 3285391)) (node (lf 1302559) (lf 97926681115943860034904130) (lf 1859763) (lf 117657945423896)) (node (lf 56628540153895) (lf 8043744303020015894674) (lf 2105569) (lf 116560312827956))) (node (node (node (lf 1695889) (lf 16644694136) (lf 1695889) (lf 1695889)) (lf 1499191) (lf 53332555767837) (lf 3506497)) (node (lf 118209782145171) (lf 35738356244511) (lf 57731273498697) (lf 3441023)) (node (lf 1318945) (lf 99135754527527676485877828) (lf 16577781975) (lf 13892812828)) (node (lf 26940786647049) (lf 1540279456911376406) (lf 3449251) (lf 123157516910646))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565599039546) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 8191327264458147414166) (lf 3383707)) (node (node (lf 1695919) (lf 14227898452) (lf 1695919) (lf 1695919)) (lf 1396149973036613654) (lf 121510733455517) (lf 3211591)) (node (lf 1253401) (lf 69823350956079) (lf 66527500738601) (lf 10200743943)) (node (lf 35736342732817) (lf 119311039013063) (lf 16712130793) (lf 126454307012636))) (node (node (node (lf 78582687194285503361908741) (lf 12885549120) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11068316684945203691532) (lf 53332287332377) (lf 3473689)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711590057) (lf 140202833862871) (lf 3424597)) (node (lf 10404368998033204142098) (lf 140200551833775) (lf 69826438324327) (lf 1597575)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 69826438225983) (lf 11275108392))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 26941055115281) (lf 136903762043033) (lf 3424553)) (node (lf 83418980840616371656237074) (lf 1414164371814563866) (lf 123709890961569) (lf 3539297)) (node (lf 85835946946058649289785356) (lf 565315) (lf 1908945) (lf 10200907800)) (node (lf 55528894308389) (lf 12396576851988690042896) (lf 17249067257) (lf 15435874348))) (node (node (node (lf 42334217805837) (lf 136352864600136) (lf 42334217805837) (lf 42334217805837)) (lf 12550824099) (lf 14967087323) (lf 3522871)) (node (lf 30238247673875) (lf 11658617006051033448476) (lf 1612345848116068390) (lf 3375481)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 991285) (lf 139648178307096)) (node (lf 127005338443943) (lf 121510599237829) (lf 141303956119745) (lf 136351522422836)))) (node (node (node (node (lf 1597573) (lf 12482895930) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 9076798001593970114710) (lf 3211535)) (node (node (lf 2214731785) (lf 123159664394326) (lf 2214731785) (lf 2214731785)) (lf 12819292311) (lf 15101304989) (lf 3424585)) (node (lf 48929945346057) (lf 69823216705591) (lf 16712016103) (lf 11274616839)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 1153058410315186392) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 7449468971) (lf 53332287234073) (lf 3244315)) (node (lf 10403111059) (lf 16711491737) (lf 8265145767599913156766) (lf 3473751)) (node (lf 120409073885339) (lf 1581121) (lf 13503584176538449985582) (lf 14228185172)) (node (lf 2886000675) (lf 663631) (lf 14093889002892771967038) (lf 12080021548))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 11215908654132681342992) (lf 136903762026697) (lf 3195179)) (node (lf 117110136283283) (lf 9224218816401005428890) (lf 9445746397716005191840) (lf 3457383)) (node (lf 103914386186389) (lf 1728707) (lf 2023651) (lf 105563317338136)) (node (lf 99517145063557) (lf 15101206673) (lf 17249067257) (lf 102266661453876))) (node (node (node (lf 647185) (lf 14362001487) (lf 647185) (lf 647185)) (lf 1387141674136010772) (lf 14967070931) (lf 3522875)) (node (lf 47832447000599) (lf 12953559221) (lf 9076870068535266394310) (lf 3539321)) (node (lf 14966595743) (lf 127008023060679) (lf 17114800375) (lf 100066027552796)) (node (lf 1384489) (lf 990910679573217428) (lf 3252619) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 53332287348809) (lf 3326223)) (node (node (lf 5436088337) (lf 139652339056726) (lf 5436088337) (lf 5436088337)) (lf 12282405017) (lf 53332690034775) (lf 3195211)) (node (lf 10330573015638421438472) (lf 140200686117051) (lf 128108608430249) (lf 12080021511)) (node (lf 123705863954585) (lf 745551) (lf 17114816731) (lf 11274838056))) (node (node (node (lf 319495) (lf 139650862661696) (lf 319495) (lf 319495)) (lf 12819226795) (lf 119311441764553) (lf 3440925)) (node (lf 46730922074131) (lf 1116998272919339160) (lf 1843297) (lf 3244383)) (node (lf 981871590655615122) (lf 70922862469153) (lf 140203773452463) (lf 819207)) (node (lf 15235080355) (lf 1712335) (lf 9445881521099197104318) (lf 548908))) (node (node (node (lf 110512261177481) (lf 17047249022) (lf 110512261177481) (lf 110512261177481)) (lf 12953460881) (lf 123709622395033) (lf 3522861)) (node (lf 117110136316053) (lf 35738222026797) (lf 15504007331) (lf 3457387)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 2056403) (lf 10201194520)) (node (lf 56627600613411) (lf 14295916691) (lf 2105593) (lf 109963242962996))) (node (node (node (lf 1187975) (lf 15435874383) (lf 1187975) (lf 1187975)) (lf 12685058197) (lf 53332555817045) (lf 3375425)) (node (lf 84023517546408279781031942) (lf 1564735) (lf 9076870068535266164902) (lf 3359103)) (node (lf 12819095703) (lf 1646665) (lf 17114783975) (lf 13087506460)) (node (lf 26940786663433) (lf 1761367) (lf 3375365) (lf 13893025846)))) (node (node (node (node (lf 1409359877) (lf 139650460008506) (lf 1409359877) (lf 1409359877)) (lf 26941055131661) (lf 48934106505241) (lf 3326231)) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (lf 16711606425) (lf 69825498701855) (lf 3211601)) (node (lf 1269787) (lf 105015911309471) (lf 136904835670185) (lf 12482723847)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 140754267373756) (lf 13892911144))) (node (node (node (lf 1368199) (lf 14227767363) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 136904298930391) (lf 3211559)) (node (lf 29138736029701) (lf 1414164371881812010) (lf 106390194929471084095537184) (lf 3440993)) (node (lf 15944730714125) (lf 96718788228421268288176160) (lf 1958097) (lf 16644104312)) (node (lf 24741763391523) (lf 1712209) (lf 70927023808577) (lf 14227767340))) (node (node (node (lf 15944059559941) (lf 117661166649416) (lf 15944059559941) (lf 15944059559941)) (lf 12148170915) (lf 9150562459341049888920) (lf 3408183)) (node (lf 117110136283269) (lf 35738221977645) (lf 61029942616103) (lf 3309935)) (node (lf 2214846491) (lf 97926681079912863791333380) (lf 1728691) (lf 123155503644696)) (node (lf 56628540137507) (lf 1744981) (lf 2105537) (lf 117659824472116))) (node (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 34638307581975) (lf 12839352759550854397980) (lf 3522881)) (node (lf 118209782210711) (lf 69823350956091) (lf 57731273498665) (lf 3473791)) (node (lf 53330676293663) (lf 99135754527523827993837576) (lf 16577781943) (lf 116558702215196)) (node (lf 10920688686960707141640) (lf 12617996333166656798742) (lf 3457285) (lf 12214632502))))) (node (node (node (node (node (lf 1106053) (lf 12482797626) (lf 1106053) (lf 1106053)) (lf 11879653513) (lf 9076798002144061571222) (lf 3178761)) (node (node (lf 927837191354318982) (lf 126458065109076) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819292339) (lf 14832853149) (lf 3227975)) (node (lf 18143619768341) (lf 69823350956063) (lf 57731139051561) (lf 10201653272)) (node (lf 53328528777233) (lf 8560262142083443769540) (lf 16712130777) (lf 136349911810076))) (node (node (node (lf 13221568645) (lf 13893107776) (lf 13221568645) (lf 13221568645)) (lf 11068316686594672459788) (lf 48933972287513) (lf 3490073)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (lf 16711590041) (lf 140202699612375) (lf 3539285)) (node (lf 102815008792731) (lf 140200551833759) (lf 69826438324271) (lf 13422878792)) (node (lf 8265006124671490523280) (lf 6241787981) (lf 1720445434923434078) (lf 126455112319016))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605713) (lf 123709622493385) (lf 3457321)) (node (lf 117108257235091) (lf 105016045559963) (lf 123709622460577) (lf 3391845)) (node (lf 85837127663781805736280084) (lf 581699) (lf 2105521) (lf 98966247473176)) (node (lf 55528894341157) (lf 12396644407632502292496) (lf 2105599) (lf 16643981356))) (node (node (node (lf 9664831620) (lf 139651399532616) (lf 9664831620) (lf 9664831620)) (lf 12550824083) (lf 14832853203) (lf 3359035)) (node (lf 47830433718291) (lf 12953559227) (lf 13208364209916567142438) (lf 3424633)) (node (lf 10805829787) (lf 56630687899719) (lf 827477) (lf 92369446043676)) (node (lf 127005875298467) (lf 121510599237781) (lf 3162371) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 13893058618) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 1777753) (lf 3244303)) (node (node (lf 3288473609) (lf 14362116182) (lf 3288473609) (lf 3288473609)) (lf 9076653868811560468630) (lf 14832803997) (lf 3457353)) (node (lf 10330573015638421454868) (lf 69823216705567) (lf 15638257865) (lf 11275395112)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 2089211) (lf 100066832859176))) (node (node (node (lf 13221798021) (lf 12885721152) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 66526963769369) (lf 3277083)) (node (lf 7748434236364146507923) (lf 864791196094234776) (lf 9371954918371161129118) (lf 3490135)) (node (lf 120407194820755) (lf 70922862583869) (lf 17114718439) (lf 14362402902)) (node (lf 11476967587) (lf 647239) (lf 9445881521099734106334) (lf 12214255660))) (node (node (node (lf 79791760605864921497911300) (lf 15436636262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702697) (lf 119311307448473) (lf 3309867)) (node (lf 99516339658901) (lf 9224227823600260169882) (lf 9445746397716005126304) (lf 3506535)) (node (lf 103914654638229) (lf 1859779) (lf 2023635) (lf 10201096216)) (node (lf 92370051022980) (lf 1008921229322158224) (lf 141304358969569) (lf 105565196386356))) (node (node (node (lf 647199) (lf 15033172047) (lf 647199) (lf 647199)) (lf 12685058227) (lf 14967070875) (lf 3277117)) (node (lf 47832446984211) (lf 12953559197) (lf 9076870068535266394278) (lf 3187075)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 16712130791) (lf 102265050841116)) (node (lf 26940786663461) (lf 972894631594852500) (lf 3260675) (lf 13087719478)))) (node (node (node (node (lf 1597603) (lf 12483067962) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 66526963769431) (lf 3490065)) (node (node (lf 5436219409) (lf 15033204832) (lf 5436219409) (lf 5436219409)) (lf 16711606453) (lf 69825498701915) (lf 3244363)) (node (lf 88520954929301) (lf 140200686117047) (lf 16712016073) (lf 12080701492)) (node (lf 123708011454623) (lf 876623) (lf 17114816699) (lf 13087604776))) (node (node (node (lf 581639) (lf 13422362691) (lf 581639) (lf 581639)) (lf 12819226791) (lf 136903762043093) (lf 3490079)) (node (lf 15944596496389) (lf 1116998272785121432) (lf 53332690051161) (lf 3318163)) (node (lf 981886983952621714) (lf 11806208975238779502624) (lf 1144045712428351662) (lf 1106020)) (node (lf 15235113123) (lf 1695943) (lf 9445881518900173848766) (lf 1597484))) (node (node (node (lf 110512261243017) (lf 13422420040) (lf 110512261243017) (lf 110512261243017)) (lf 864788446912512144) (lf 136904298930329) (lf 3309873)) (node (lf 99516339626117) (lf 35738222026781) (lf 126459072495778) (lf 3211631)) (node (lf 8117414155484147122316) (lf 46734143692805) (lf 2056371) (lf 13892780056)) (node (lf 30239724216359) (lf 14698602707) (lf 17249018081) (lf 12080242740))) (node (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 103915996881045) (lf 53332555816989) (lf 3408193)) (node (lf 118207768879251) (lf 35738356244535) (lf 1908841) (lf 3383707)) (node (lf 14966579351) (lf 57729796874309) (lf 17114783959) (lf 109961632350236)) (node (lf 57727649128487) (lf 1540282755513507910) (lf 3391749) (lf 116560447045686)))) (node (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (lf 33538393350181) (lf 66526426882073) (lf 3375385)) (node (node (lf 10805715081) (lf 15435874404) (lf 10805715081) (lf 10805715081)) (lf 12953493657) (lf 105785658223678075989245982) (lf 3342673)) (node (lf 32437673631771) (lf 140200551866551) (lf 7449960491) (lf 12483354682)) (node (lf 123708011454609) (lf 1794255) (lf 2089087) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 14228676692) (lf 1630343) (lf 1630343)) (lf 35737416622125) (lf 123709622509721) (lf 3326247)) (node (lf 46730922074117) (lf 1414164371881811994) (lf 106390194929471083827036192) (lf 3473761)) (node (lf 51129237069845) (lf 11806492703664705503264) (lf 1958065) (lf 17046757502)) (node (lf 29140078370853) (lf 53331750395977) (lf 70927023611969) (lf 14362001452))) (node (node (node (lf 42332338626565) (lf 123158724870216) (lf 42332338626565) (lf 42332338626565)) (lf 12148170899) (lf 9150593986187843141784) (lf 3424567)) (node (lf 6641530511650192507012) (lf 35738221977629) (lf 61029808136231) (lf 3342703)) (node (lf 2080595991) (lf 117111478853765) (lf 1126035161941164210) (lf 10201366552)) (node (lf 56628540203047) (lf 6241820693) (lf 17248821441) (lf 123157382692916))) (node (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 170428463505446) (lf 123709890978005) (lf 3547567)) (node (lf 6715326495144419672198) (lf 35738356211759) (lf 66527500755017) (lf 3506559)) (node (lf 18143888220177) (lf 99135754527527676485877768) (lf 16577650871) (lf 117658213859356)) (node (lf 10920940892388331929636) (lf 1540282755446259734) (lf 3482023) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p2197784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3a205c80f14491016202854f081518ee378863a946b074413f46118db618424d4c52f1352287a519c1c50f8528c6234846b059516de2db83a286c70d241b14a2f8a1e14bc2a44a2d80820e32515c46708ca100a0e3c1c7037e1e922dbc34906960e1a192c325064e021a029c053014916d62db854b0b6928a61dd83b50a91289e29785ae944b1c7c0434a2381c6124c2034a218afe157a2f3c6ef0bce001250fc5750a5e13b2355c3f70ce21a2a2fdc0ed03060fe425e85fb0d5528762b488a2942b28543f34a1b93da244408946a98c3e1bdc35483fa943327d44454a178d961902509ca130f11285616e87c894270b843e446998d320e72508c9ed141f235419d4a0d84360b3a323c56f0ae6191a505c56f114d282630f865b83b6196a503c61f0cb71bdc32d8282940b17542c64a03891e0fb2500c3d1086a0fb24ffc48308e127f61e1837e93f7158445149f98486233a4fbc6bd098127d62b388a293e70bdc19b89f191aa27b24f7c0e901ca23224f6c0ed050127561b384e48c5310b44ea46238dd2188a301c6030c511836306807293d709b4472811493d319e432f89be93cf14442c6464793ce200a2ffc5ff0c8d279e46c88a6919f233c2c149e5919a0812322c6e90c89278e05d89d491870bdc0ed89bf1186080a4f0c5d71139277e102833f119b233432249dd85ae277234bc697073927760c0833a93b7191c370862493b31b1c32149d7884a063c087435588420d541f049d5830627424e9c42713a3013408a491b8b1e215443f891a939f0b5419c49cd83ae0c2413f49cb8b06043c37586278d86189a4e4c337138f233431149c58856160a4e1c4310b0527062b78511034d26fe0ed827e937b00cc01a8282937713f40ed81fe936b120c4da49b9891211241f946718dee1aa2188c0730622184436d8670936f15843c149b587a60fc24d9c2ed0b3926c625083d7080526be1e983ea89bb09fc26e85a8935b034c1f749ab80a20d7c1c549a98aa616c24a7c58f129d1dee3bd87750745094612a8251010d269e1e58086934b05c409941a786da25142ac84f28347068c03b81a6811b023c046833e82e705cc23784ae93470df4048837a9343176c44146a58dd21a9218ec30d0501049e093831d0595267e2b3875e933b25643b1499b8d2a0e724ccc5c50b39265e4b88746932b0c841918086932717244c8c4a50aee16ca4c7c30d10692636068898b891e0f441f6498985d60b2a4b6c56512d9261e24c85aa930b0b743b4496185960b340b5896093070b843d6496d854625b24c0c2eb0b3925fe28b858c92fb15a43d2497b8ab20fb24bcc48f05de16724bbc56512eb15843f049438aca250a4b9c3190636021a4b8c5690ebd25be2b487e492db0ab44b5c94d0fc925a616e87c692cf1f942b5888892cb252c3ed89638ace1f824b0c235010d257e2b187a892bb15843d246338de618ca4adc56d0b9a16324acc5610ebd255e26484d302da06824aac2a50e8d254e493834092a315ac3ac494f8a5e16c24a6c5691141252e2b4856b1109252617b8336928f165c167494586da15ec20448cf919e0d024a1c5630fb525062b18884927f15bc2b88372927b0c5c2bc85b09277006449cc34906960e2a49bc7cf126b15a4417424f849e021a499c5630f8d1b1e37986c692630f4c1f6492f86c60e2a2fdc5fb0d7924b6252892b8aee101a494c61b0c571bc431546538de6194a493c26d116219da326c6f10c99237e46f8632907f20fc00c492587920e32491c3c909a52026404871f0031248641a85c91059247e3e785d90fc923de2ce882b05da1f7219ec6f50679236617b88d690b3216446c48db91f61ae2461c8d30c81216641c88591186236c47b491d82e604d247bc8f710b220e42ce891b8b220e8a48cc2430f7118161fc86a90c0a187c0874917861a16aa48ac0ed12270a0408789118cb61bdc30f490f85fa16fc24c85ab0e0219f447048ff80e60e7430686f10d29236e47f88db120f0a5c3f848db920e0a9c3a9818111b5241e3dc82d1054a1e641218907121e0bdc174880a921f23dc46b8863121b15bc485c50d0b1924261a883ee920f0a9c3a982d1086e217407682e910160bdc19b88d5050124162b6858c8917122c1f64903889223f2480c48f0b3923fe176882291fb12241f646c18d861b02476c3d108111bd647686f48ccb180c33248fb8dee1bd247cc5930abd23de43085610baa2192373c6e90dcd23d60b780ad01fd196624c84bc8bf317e432c826c91e70f4420348f18df6197e374865e91df076c27148ed8dee19d2475c41f10b923a61e8840291cf14f426748e58cb21bcc31048e3818e0f541f6460780e6013c30586ef0c0d185606d82788be701cc2f9861491c3063c19d48df8de619da46ec5650fa9236e178877691b3216c2b388608d971bdc36548d78486076c19b827f11ab19d4469c6f70cb523460048013039d233e37388cd8dd219e2465c149028e018c090811f1193001403985e90de218322f6c0050bd717b42f548c78faa23162b488608cfb180c33e48c389060e8a460c0e3050122fe18b831f05e51a8e37986a2917b13e443048bb80ee01e419448b9800a0e742f586e30d2d22de43288b58ac22182459c3cd04a61522458c6f30cb122be076841907f522b6078849b07f1125623b8495097922ae20b842f0eb5) (ReplayFast.packedGroup 6 0x434449889b114a0db451484cd080a1724071831d115128a624984a50b5622a2086c413084a0a044f780e3021a27fc2c685d7111a226451a81a693ff13dc28882050386227a485c8651096218a43ac90b0ed20b543b7479b8f3621d43b4876f0f0e1d043b3824305ee0ce433a88d313da26fc3bf878513de14442c685c5108e1e2243ac87511d7159c3d2487591d621d43e387b105ee277433a88d3137e212c3e24875830202ec12183410cea19e43338623022a043c021804901c603b4429885110f2206c44982f711b2251c45281a9128a0f6437448538176060412183410cf2188c08780ed022a0124021864510a60bdc18182ff04fa201c4068813103a278c2b885c5037a163427b81fe90a702ec0c08243068219e4311810f0e6203b440985710302235c40c851114091cc60c080bb04860d0433c8623022a0124021810f0cf61b0433b86a30cea234c46c882110a603b44f780e901ca270439885d70b1a144443a884d13c527be2b785711121270605d847b09820f841d6834513c51e6e3cd87690ede1e1c3b3824305aa0bdc19c867511a626fc4d0c84b0f091e6e3cd890b85ae0b843d8479b92161e2c3c8879b0f2a1e643a182f713ba02ec0c086750cf2199c311810f022a0114025899b928e083c15e494793c6083415e490b90de23ae427876290df02ec0c0885790ae0bdc3d8880b048601341a089c70229215e19d86750cf2234c311810f022a010c0268049106e215c42ac82113c6214e0e9827e909f1d143a5824305ee0ce433a88d3137e1d84425c56f0baa242a421c56f0bae242a41cc8110fb61d643cf88890fee1df43de8839108620f620782db10d220f417b89dd0302090c33a86790cf627cc46986230c8a22044108441087a216c441804d0c52044c05b80991076278a04cc0610786026241cc7bd0efa1e7c3ac88391086211616d82f713ba060412186750cf2235c4f988d30c8a221c440856f108a216c288858d0b8a222c423c31d04fe038c0e889aa908b15bc026842d1106175c2c684f7110a20fe0e1820490731ef43be879f0eb220e441f8843854220a241fc2db05ee27740c082430cea19e433d88d713e6234c3118645110e2204410856f07b220fc42d8511128a163407185c5063a222a41fc04d0fde20ee0e981bd03f920e63be82db0eb21bc40d482a110520bdc4ee8181048619d433c867b11ae27cc4698623110e22042b784d510421fbc42d851106da28d427947ef90d220f4026811502261fbc05b89e29043075c13f47ef80c202641de83c31106268426947d38f361e544644731908a21bc39888c88f6f006421786ee8f2f166423847758eea23ac3a94775883610c43ad4751880a101c2bd83708e73098418f89468e53166439482ca8e5b165c164472b8aba0fc2278c4f10a9a13d2394c13107411c9600a86f08de70d241f8464785aa191a00cc73300311bbe38386ee8dd31cf437446e38e361b8a370c7230dc11b6e38b86da8de31cb441f46d98e5e1b6236ac7390da91b3638586cc8d871cdc36146b78e7e1ada359c70f0d651abe38986ae8d231c9c34846738b2227021d1c72b07450ede3948672869700fc1a54059876e01621b9c3b706e50dbe1db836e86e30edc1b8436b875e0daa1b4c3af06d10dae1a3836a86d30d1c1b443a38e4a0e8a00bc0170745003600683a2802b00541d14019908e0062377c75100311ba642980188dc71fbc00c46e19042006236dc7d300311b6642180188dab213c00c46cd8eea0062361c84b00311ade42a80188d671e5c00c46af8f6e0062348c839003119ce41d801887430e8400c434b869600621a6c34d00310d261a48018869f0d3c00c45f18ce617c231fc6730c7d18c633986308c3b19cc30e46098ce61822039c6b700e5001636d80048d1f1b6c36c46878dc61a1a346c6f1133517a637885e88d071bc4359467f8de21a0a30cc6f10c311806377860082cb19fc0b240258cfe0092325c67f0c95195633f86548cd31ba434645f58de617d231cc6f30cd1182e361860a81331b0c04c46378d861aba30bc6c30d21148637085208bef1b842fb46138dc21b32307c6e10d1d148636a852082cb18e40b2460b8c6e059204cc617013101ce30980728c03182c03945fd8c1e01ca012c601004917de2fe80248beb17dc01245ef8bea0092002c5ef000917c62f8800491970b6c46545b7945216da323c56d0c8d278e01989ee873b0ecc1ce49398842278a46cc2d511b124be49c892e8c0f00c430346f788261bda0d3c57b034d27061e989fe935711044e0493f889e26aa0f0c03503c114b61d9852c878b0eb41e2435b868a0d6a1aec34506b914ae1d9852a893f0ec424f404f8062013a1b5c03706d50da601b8368878f0eb41e340f5806603d2079c03301e501661a5893e807300e402c43cf876a0f3a080c03b020103fe01d80fe820700ec08141eb807a07aa0f4c03d03d112be1dc84ae87b70d341ed436186920d8226bc34f09ad12ce1dc84b2895b0ee425644b1877212c21b9c34b06e50dbe1a5836e8a6f0eec29b437186960dc20b9c3b902e523d601d88f4946f15ec1b684ec8def03b41fc46118c2201ca36bc0ed102517a62f480048d2b076c100466d8cfe19b2333c6f70ccd17ae09280050bd618b21cec39d0a561a5437886d688d311a423285b2944b00ec01e873f0af2)) (q (ReplayFast.packedGroup 6 0x18cc35186230d8204540878043009a01243f8845308821fec3fc847b0cb2039c07584c1097a05241f0849309320ea42b386471236200c1ae85b30d020bd430085e704260af2061c121107205fc3a587470e821d8c02382a10e99011e2ea82f705b6090c19c867511a626fc3b0856f0cf61b04207804708a611043ae875b08f6062425e849309321892023c2f705b6090c19c867511a626fc3b0856f0cce208433d86c10cee194c47d87550e0a1d3c20787530bf61d7421e875b050209fc07880ef03a6011c2f686290bf9011e061806306ae011c0e085f48c53018411381c30ebd17ee3b082f705b61d3c23d8189098212f41df84930bf618963b2891b144d17ee15e85a9092e08441ce417f881e20e441d813b1066214439d887910361e1c3f280bb05b60bb40bf85cb0bbe22a444d830d08f6060c0ae8115021e010c024837704fe197431c899a86ef075c4a3417f8b3a1644520413b941604ec505840f02fe176447b85c50ee211ec3148835088217ec415417f9416103c51a817f08a611044f183770c4a152c2b6859d05da1f7c3f3847b0bf712642fd462581da02ec485847b030617ec08784930932187c48d88d30b3a27b417682f50b661f9a1bbc0ed01761c8440f8825105a11ec0c185fb021e124c24c815d123620d417a856d0b6505fe2ea80bb081e0ddc07688cb0c4a152c2b6859d05da1f543f3804d02fd189646589c101da05fc088891b0c3e1674469867105da27b437b86250fcd232e0768823009a05fc088891b106a187c2b688d30ce227b437b862585ea124c2d94377881e278c21e890b0c5227040c1847b0176045430f86210c4a188c46986330d4617fc35e814907c212f42608061068a0ec415087d50e2a0dda314c18308f602ec390881f104a208c02686290c3e1884312862311a618cc35185ff0d7a05241f084c100c20dde1bb81bd139a232a4f1c82b05421f7241dc40f10ea090c35a885110f2206c3c382f70176060419c86750cf2188c08a89ff021d1ad61218875081e1ad4229844110761dbc3c0877f031e27ca41dc243017606041a086750cf2188c08a810f01da204c420886d05ee27fa35ac24310ea103c437876f0e121de43b9877705ee013419c86750cf219ec469866711f6188c32286c113da20843bf843d0f02063c42b8113016a02fc0748a3b1076127e07489e30bda0f0c35a84c1097e11d424f4a3b857a0afc2d5820f08c617aa090c83901ea28ec51e8a3f02421f2c400879b85421faa090c121084e104c212879b1066224c44d85df099a1284520c017002a1ba23cdc79b11ef17642eb882c8f371e6c4bf88f6947f1e343c982a10f5128f63e387ad06130a843d941218612048251dc7470e9a0a843b143098612206c16d87868613282c09dc2db1469048609d83091066206c3c387e505da02ec2ee812082bb187c31088d30c6609fc410814903a60184465412190f21cec428859d0aaa152c48d830d147605fc18e80430092197433186390c4e0afc15e810f02ba0484107820d119128ee07180ed1126101c4a28493114a16ac47889be8613282c2ea8308871f0c34020838f11a627fc18e438f8d421ae41f084c106a20ef41c749ff8092010c4698854928f074c4f1430986121dac3b882ed128e25fa184c0bb12fe01643cd80ed0612187c08880410b0a24ba37cc4f70406076c4ff413b947220cc40d87870fca0bb42ee80bb10ca013443c88510b3a155448d817f01da04ec449417f8222244418e413b861a02ec02680e30ea2124c2d587010df2199433686030d4609fc41082bf022a074c09d817f13c60d5c1f04a399416048c51ac76b05421dc2505c80505421f324fbc6630c6e0fea091c0bb0baa048c07683090c3e04444e0c04d11ed251e2a5859c861303b4469867113da0c7414186f705ea246c0ed8493061215b450543098b661f9c150883482c3188c4fb41238f36163409181831452242a091c79b11ee01342c684f70176045430f86210c4a188c46986670c661a8c2ff86bd1452242c23d84c1097a0d541f08147078605841a283570242048c0de8309063a127c35a87350bd90c2605d847b07c20d1426083ad13820c244a341bd83a606f41004a298a8a134a485c7df054220b247bc82305421f523cdc54b0ae223da07ac83910ea1e6c3d788010f1e1d243f4876d01ea109c20984250fe21fe448587fa81eb090c0c083410cf61b0433c86230cee18cc33a88fb0176043c08a8043009a1fc407a865912fe186c17e86468cb3175c2e287fb100611ec32c461b92fe191c2d58493093213343fd40f581c61c643f687f90ae225fc2eb85c50ff6200c23d84bd028e124c24e80a9080e03d41ec834d0c3606a42f4479b90ea1e6c51487690ede1e1c3a0876704860bdc2138413084a0ce43bb877f0f0219d42b885d711a616344df85110f0928a621087430f52109c20984250f321e843d1890b8ae2175c4bf442188421f1c3d8874505ee27742138413084a19d43dc87bf0f82234c2b885d7137e211e2c685110f891086121890b0e961d8c17b83390cea234c4df87610ade210c3ae842108221d4c3ad85110b1a171442387649217090c0c08427082610941a086790c8a043440d880b102620542b885d70b1a144440b8819038626ea086c24303020d0433c86450cea23ec46984250826109c17b88d91216) (q (ReplayFast.packedGroup 6 0x21ae2b08884824321ac09047578b3a0c262c88757001a0c2251ec59102fd28ee2c8815d90e6005c006815c947327643d64a358b22179a519c2f50b6128a6024818b02290c263ab85910611289e16b8a0b83120cea4ffc1ff003e080a4f1c563008d276617e80f493af11d425e49cf806600c408949c185da0bc43b842b584f2096415a499b8b96177c44e49678b8e176c44e4947874e0e941f0493985e21da2494c34d069e157a1d6c3ad076212fa485c9bf00b523de2ee85c71069215e1d983b10b4d0c3e24e830e808f011c42b484f8f3a213a465c52309dd21be18e891113ad215e475879e90ab0b543c5485385fa16aa427c00d002e00543594047808e211a187c30f0b55211e44488458ace2282111c11d092611c20a4c20b0445011e02381490fee0a5c4b24121801a048241ec2fd13b920ee178859c829315ac0a4483983a2038c147417f904e05fa410c56d0ae6200a40fc1bf14651c1638284088fdf06fc4a9474f860a0c1c2fe4149808e17540a4896486ab02ec23d8355127105260a482970e9d05264cf82970291191e2b3878286ab188435183548c37203c10941498fd21fbc16882f10f5e1db41218149030202ec1a086750cf223ec31189d30fe225fc2b886470ff20bf430d47ef8b3a1e6e2c887208e9f1e6c3e5473185fa261a2f3c7d90bcd1c960c781810f011c863fa8017001a0054371471f87f21c4e338861e8e171a8c1f0470581fa12bc20146f9930e1fe234cc47508f21a6235ac3c3077e1892349c1c30e89048e2fe868706d5011e0238123103620442b58a0a8427003410946298a2213ba091c047024620cc314868f05da259a347c87b0c9e1a062c8859c8cb305c40bc84708c9f003452046298bba20ca10bc0730c22193c3178217058b04941624625892e127447f415f8092063408a4123808e057c4a58122848b09140308226871f1eec006865882bb0054361413b8ad620a2091c15d061a189448d859d05a2048c15082ef0fb61eb43f3876b027615b41c741238c4a246c2ce82d110521ecc3e7883505e215b451a813b12fe048c41146258bb2171441a415d8baa127c15087db0f5a05743f3891b0ada167416882ef0ed604ec1c7c97f071d057615087ad0fb617540ae87df0bf60b44177876b0276134c1e4838f8faa048e213812282bb0a843d687db0fae1f4438a85d5084a17ec16882ef0ed604ec51c80bb030611ec28b815d071e04522fdc7d90b3a16442f3c017002a003436d449f905210862b3882e82ff005c00a800d0dc1058e325869282bf1d3415089510e8d011e023827b065a0ad20aac0d701921ba2023c94b008d04de21e884a821b11042c640838aa616ba02dc5a9058a08b428f80730dba14aa023c05b008e020c08687cc8107189404187ad021b0bc406b8159005209e42ab80c38baa1672041c5d5065a09ec34082f701ea19d447d866711a616742fd891a808f21d4023876f0f6220443a58181107602ec210885310ad011e2ea887500b6006c04187450eb21d04023884e815315bc4f3408385ee21d404187690f7a06044ee817f0176108433a885711a627b44df89ef108d020e04186b5107a1df2041c0c305ee03d433a88d3137e27b44f788750b1a28a40418511110e1e1444c84250e61020e041818f05ee03d433a88d3104227b433d86c10cf2188c4de827f0502074c072810d01521de43b98777084a127a061c2f701ea19d447d866711a621d415e831d137a16a42d5820f01ca03a41d98493018604dc35a883c826f0bdc07a867511a626fc4f689ef0cf2191412184cd0b1a043428886f9109a27fa086c18105ee03d433a887511a6208433c86230cf6020c054842510dd030e3b98a3a8153090c3be885b108a1fba041c87511061e04086886e80b7030c02d807b01060e7c3ec806705e205640aa80c9026d016e02d87cd0baa0bc42ce85910425016e09c82f70c521d143a3874f0e0a03d4178867511a623ec02d85d70b8a058c3ae405b85ee03d433a88fb0cce234c16a81390b3a246c2f3831d00b602a40af81c1147518a6196827b0c521a0617882ae8c53175431445fb85ee20844df831d0b5216ac07280e90bf518a617b859d0aa6152c2c8891b0c52234c33a80f50cb3005400b86ae8c530bdc4df831d04fe039407481d103ae18a43e2850d09e6005400b834a8c5303d433a866711f616a42fd85aa8c4b1d143a5874705ee0bc431241638eca0c742d585e702c6126424b80a9024a24a407946258ebe070c02d45fb82720b542f382bd08c60844092862f0d1e14aa2fac9d90409016e12182d50bce0ce408e867702aa194c02d82268bcf090c16a8339057e18e433b435d91a626fa07ac243139d030e13d883906ba030c07a87570d6a1eea1aec8750e261c7c385870705ee20ec086873110dd0d5e186885506390c2600b80150ddd084e00b80151011048600b8724818720e409080c30f1a1e443c787670f52084c150879284271d0c05d840f05ee06044ee86750cee19e433d88d30d46188c36089ed022a1e84220843d0f321e8c23d84c106f20f82061c1211072030c3e387ad0e8a1ebc184817f8ed202ec3d8840f10ea0bdc43789dd08a6110433c87c10f7e188c07689d68187048441c80c30f9620043a487e90eda1e6c0a4c2db01761fcc38c87ed081e090c0c083410cea19dc33c867b0cce) (ReplayFast.packedGroup 6 0x2bba11bc575046d253e2e3894e8fa707b402347058afe1c1204cc18701311c3638687d2935315d44d44a9f8b9a2ac204fc517013d29ae01f8a6a826316640984a8f8ba62b7253ec5771581293e2f08a7c943315bc54f499b8a1a256a398c5bf0e6124864cd89209407096c5564821807e2a3a02cc03f00b10dce01f837286e300fc1b8458790fe0034527416382c60dfa2c2c56d143215b44518af10b0a15b42b888950ade229c410854f01ba0a942c382a70f560fbc3b2835f1592219a484c0b1121116162b6858511462bdc50183750a9e161c05e4a038ada161450188a315ef036c5784a038ada219c22685850a9e280a53ac0ed083229d22c2c56d0b0a2bce50e87e6941f283c13f45858ada1e242c2889d0ade229c4108af305420a9441a87ab03120ba43e488d91039271e4e3810e95e717542b6854b0b3a120c52745858ada2bcc3f3856d0e7e01642b888950ade229c4108585054a0a9c3d587651592027c4334af585d21672579c56d14392bc62b487e68d530d9c20e86a9021d293e43f8017002a1ada394c679067d099e44483d1112508d624c8a4e826304c4133801300121ca411a82cc86df00fc1b74aef87d60fb401680ab069d2bb61b083f095d70f0c0c884c095d313ec4ea435986a60d6445c43cf8a92028c1e745378a6e1522540c52315012b9e1b380ed115e1382572c4010b5d02f61b083ee815b02b405e4529860a14a42d44ae383121d02165c59304b60ba41654ae18ace1ff256fc3ed07d603341a44235846a086a56ec3190a6616c2208c41115b6220c20c888095b71094209888c88231d643ae84110eb52b66568838695af16fc4c3481b85d20bb440d82fd10652b560c78acc817b05bc0804045817a011408a48fd886623f2569c4a30b2a16ca568c02706c51a061b3841509321a02567c3d108662a52327c87b0c9d2b36026842d022928fe2ca8577147d10fe1d18015002e0d341a586d9094a15dc2068403087e03fa491c01712452b2e00a800d01bd2b260ed8a509247005400683a304d224a2407c4471245084e4078212958f11dc24b84bc8a6b15d429a494f8b1e05e42ba894f04a20c644d345358a6a0c642d84ac592361672561c5c70aea253a4d3ca2f02f2269a560c4a5157f17442d741798a5e15d42d781790b6104a60948470957b0f4421b83ec957715b42e7858c95731bd44704ab786ce0ff2464c1d703a6232255ac17701fd2946076841d14a12ace358866505052ac62b6850d046d2abe2528403080a15541ec80ff02ea16ca556c25d04be2022555c67d0d61027e22985e107920e1c1c680270072027c0508a5309a211942db44f5831e261c08986030e0108de29789a9143e13d426a823703d1084e253821291b716ac46d84bc95530f4421b857114de23b4549817707da1194257448b81b6122a553c0b5017e17a213ec6030c9609f40894aa5816617b2551c0d107e525fe226897e82c3058408a4aa18676271c0894a9f8a2613d254ec0db07d929f628b8a7c9537098c2be81e7051d2a662a1859c915f22bc1fe4a978ade163254ac48914c52a4e204840302ee02ac07f4a918cc618dc1fc4a8f86e611041b84a8d87a20faa545c191067d2a2624183ec935b0d7c4d64a878a2e0432542c41911c219d4541c67107f12a0624985ae94ff1644241859c93cf15bc22689e694f7063c19f4a798a7216ba4edc5230b5d1a0627086cf0c6e0fda086c5710219183e1218a5a82db05b425943e593b629ec30783e5019a0374404460f94f217541f288170ad2159c3e6881104ea203c3078681002d29f6229858c94f71f342b4881694ab175c52a4a7994e6206a307c80f0c1d29de2b6858f0abd29d60c1810e87cb0f944edc8110ace205a4d1c8fb130d22be31b86ce901b17142d8480b8cf20cda403c4890bae16721f2c3e507a6186a38ec507009a1afe10289db02250f9640783e5136a084a1f2ca731036203c1f2844d07da183e241821287cb29cc40d871d07ca212a2fac60f0d7d0f96539881b10160d4440b85690f9a11441f2874b100e186c2c889b3100a1ec415287910386141c121804d0bea1362403ca730baa206a38ec8190c36202c40b84fb06a229cc40d8903102a15a43e6871d100e2034241859106c20fb400d840f08a210dc14b874b10261fa41b380ed115e175435886ad0b3a26cc30186650c1e184c178880513461394270876f031e08bc0ee810f13da02cc18088c894a30d9c52848cd919a080a4f2c9e5068129ce2b0881694e315741f64a6f8ae210dc4744239846e08e42d84a6d846629b2527c9ed149e1bda536c1b10435093e129824e94d717842c6850d0a2e0dc2470c5bf11c129a602288c894cf0c0c1404a6582d203fa531c3eb14c30fb40168360836706cc0f44a5f808602dc08a4a5d81d6039c4644a5b838626ec1ae864094b312944744a3383b6138c2918a3304fd295e31186bc94ab15c421e858c94a717841e4845309a5274e05d818113a529464fb8282949f18dc3314a4d81f60f644a24a4b84be09743744a49861a261c47889ec858b147c16249e381d2278a13ec27d0405291e287857d09aa079c2774a458a4e16a2521c43110b526f612f86e28e3326f438c4a4190e2212439a88fe90ab19f442a833a947f0f5c2af437784fe0ddc1404839822620e410149e386160a02023c04713c6)))) (q (q (ReplayFast.packedGroup 6 0x22043ec8be297cb06242df847b0ace236c24c888e97c706245ce833e97c316043238b8897bf126446d42b197a625d41584bbf977e1f825eec56512990ac624780d1089e114408c82b105e205645ed89b507e2005400b83a3001a0d325edc02b06c12f66597883a97af16fc2dd883290e721cc1b54bd584b623e25e9c941054e25925d7c13b0f9d2e065c0859c8127024c5d74bd18b7e268c37247e986060bf43f44bcf92be1e7a5e6c8010ac61fda5e5c801179315843fe40af87b202ba4a0c9410ace15844444bc78ac21b0a5e2c8bd114925064a088a097870bac5af859c9783146c5dd40d381a61ba2494c01712512ef65de8569177f15843f24bbd914222be2b287e081372ba420a8367115d019e04d806697770f2c1c64bb98aca226a5dbc48302fd2ed617e83e48f9b1f3439887dc976714144474495874e125447f43b985ba0ee25d8c2e117092ebe04b84be975b282c3be41b184c206c24ebc49713ad27ee4fd88a89757226c5d4c561112d2e9e5c68832974b158c43548bd8ac2227a27fc4ff11792e8e2b288328de70d343794ba18b7e16a429485250c492e7e59e8882973b090c3de4b9b8ac621125ccc45112c92e263c384510ef908ce1a38b89108106c60d88232972b00cc01b83fc83630a3c0d882c896ff2dfc5ca8b978f5a0b843b54b95971e2e4e16f87689723159436d4b8f85ba090c19c4233851e0b2411981ea92eb0a544ba4b8d8ac220ba56bc8fb15ae223a5c2c24306812dfe19c833b048606243b4497596fe2e144ba4b8b8aca1f3a5c4c49907ed048e1d78122970f23ec56b88408e9f17f43a78241067d0f8e24183e30abe0e8c0068017002a0d3a4c2c2df13091ec63df87310f612e162b28b7e970704b41c7480990121b6a0bec17d09792e06243884e8f231e443c64b7f852a2dfa19ec2d10b7e206c17487c707ca090c19e873096ff0a744b546f5944e1bd439847ef84861fba5bec1cb039a1ba24c5c0db13152dee06680dd12512de612187c4815f04ac0574b6d801a005c5b64b77894e2d5a4e2c50913892dd61e58a2e895712ac2da44ed8b5e10042764b738b2a129c2d74b7185ea0cea5b7c43913192db600a86ee887f003421f4b6b8a2e256a406c58f10192da61e9864e9547123c5514b67890e161a5b2c5130a3a0dc25b1c3d70c9d16de23f85b6957f163c55f4a438852290a5b0c2dd0f812026169880896b7171c5ad4b5f890e193a5adcb5b0b650e0e1f6838307e12d7618f8261051d2d6e253864e834b054c0ab8169013a069221dc43b09a12d660068015002e1b625abc015001a005c00c4b558a1214144304b5387462d4600a801706912d3e00a8017001a1b525a6c5d306da14bc28781e896972c942ce4a7d8a5e29f2495c5c90b1e12941e88433091223f44958b270b3a1334055814f01bd2d26240864e968f163c2e3859c968b165c5a04b43802e1a425a0c2610abd1e461698790966710f45994b3f9236240259ec567112d27862e289e0967714bc2774b398b2a213a59bcb370f3213ec3d34b378a0e13f44314b358a2e2bba599c4a508052cc61e9884e962f26a4297828b09e102f61e880bd08112ad655a840280f701ec58b4acb80f62b2a21fc07b087d248e03d8922934f01ec4d3494f80f6253a127c07b049d003603d800c802b01ec00a401780f6005a192c07b0649265603d899492e701ec4b9425180f609424b0c07b12c1021e03d8086965f121c0bf4b2d80f628c400a800d074624a2595c59d162a1dee240877a96530bac5844b2787d600b41f64b258906193a591c36d11d211943274b21886e17642c64b1b87ae1e5a557c8810ace223a555c5910c9d296e444848f0f0d0e9e25e83a7097d282e24784830ef527c617e82d3067521fe24c8a9090f70bdc19c4877805e0d82439c5f10d11050e1b383f68283050c0a084bc904f27c453d47f591a627b23ecc6f515ad1eee07183fc8f3b268c33a43bb804e00e21dcc1bf04d90ed616f8a0a873f076c14242578aee2aba03dc87b00f621ca042caab07ed01ee1cf807b010a0a5c3ec40858a1a21dc3ec87bb010a090c1508826810b1fd42ea87bb07720eec58d882714b60bd4181887e80f717540f6808500f60ed41dd85491636095a1cfc39f0f392c762b0815c90f721ec2b0887290ff16d443f439f873e2c740ae4b1f830227ca58ec56110f60a943ecc5690fb12c6e2b482a10fb12c660728282962f121c00b4b158bae12342ce4b1388922bba588c453087a0dba587c511146d2c3644280c10ebd2c2e3cf88850a0a2222314c56f0c51272e07189ca9447234c47d8a67144616aa584c59312011be637c87fa92a702e40c08952960f111422c836e960b054c0ab809d00cd2c0e186827e9603120c39048e591ca09b2396c3150e592b162468ac4937b09744de4aff831a012408946dd80e61b7257ec721090e167249ec8a306061ff20f4c57509e213b42a984d5127a14d40f44afb92220a02405c64510152be617a82f715ce16ca41fc507107d03fe0898911050902f61e888e9152605dc05e800901fd232e0e888ca95ef04b40ab4797825a1e5a577c5850b1929ae02c8a6a8263003c09848fd87a223f2573c5970b2a186a56ec03d007e13c2542c49915090d661a283589583107457346b587621ad2464c035119129760198a5c8c4b0ec43124aad8ab2) (ReplayFast.packedGroup 6 0x1844317883d092e10943d7886f01ca049402d8043022a187c469866711f6242a001c3e50b7e063c019883d084a236c24e8497076202fc05a82a501221ae4469866711f6000c2d44091884a063c2df84c1052e02d405f83e50066236c02dc78b0f6a16fc0c7833f0f5e20f424e8497076209043a786110c5e04943438499093a0ec42df8a3711921974330865f0c72184c37d805b17420efc1b484e509fa1f0a019c42511b6127424b83b10cea19e433d88d30cce23ec31186c10b52273c0be80bb017e02d41528003852e1ebc581822f146e000c1cc8216804b063c21285bf012200cc3698711004a025c047816085cb295c08a4025812200cc15c8297031e10942df82a5004a1ae436286bb11a623ec30186a3022a1ed41f0802116350096152818f084a16fc1d684c102fa23843c58425048217cc308869f0cde0b943e18355078a0e4c4a383a507521a84353802511a628da0bec4250982275c33a86770cf223ec351862306f100ce0c78425052e0a943d78a45006205f4124878a806300cc018803501fd29160c786d38b7e127446d417d854a0ae40c785bf0da61ae447d815102f91b4e15282b9031e10942df83ad02fb1e2c1528297017e02ec12086110cde0b9419d867511a62912048c581031e10942df833f0cea19dc33c867b11a623ec35186230c8a1b044e7817d09822a245758091022a0a5c3da87af054a1e2c285c20503fa076c0e98aa70da6159c2854a89884a13044eb815115120de258dc151146d0de621289cf02a204541f08947068a0de2544c0bf052e0a94522c7b5146f1ebc1bb878a8213075c0fe81090509237e170834111be051a1bcc379148918962c8838e815f096c0578b7d04f10b06544864e845b219442885bf0b56124c24c889316c628dc32787c7151211c41f2811d05aa0b042d48211045a189251bc499112621442df85530b522e842918a37114929161e2869d0d361a3452286009613090c41f4a378a1e28da56bc5630e752a8e14d87ca809f00840274a89890e2c6a51aca35171d299e135899e94c3164c1f248ad85e20c2445641a591ea0692304c26b0ac61d8a012c0430049013e21283e109820454048894706f20f1402786090d3d26062c98980947319d433c88d30c4609fc08a81d100820822511c043022926862c982eb17a126360768be092eb164c57e859304c22e0c4c4496d94621242456c5d50b3a1f362438b6c8f3b234c47d827f0b5214940f0426b84d61e743f382a704d627ea3cec26b143917fe0bf854387a62a22135c027055a09ac2a145ad936e1e1a2a1cbbf12da009a1daca6115190d7623980c2856321ac444426b8546009a0bec49d02f906460c8833f012e13020a8c3b3076216b208dc18905c20cea013c02702361f7c15380271755046e4ba80270ff620b43d183030562046c4258899137e19842ff87c1048606fc4dd88968237009c5dc40d18dfe019e31b80d0804f019c013811b054e1f3a08dc0271269034620a814280cf2e9c013c97506ba1e3c5e988ad0562150c3d08027054e1e32013c78f060616fc01387670f3a0ed2013c78f04d60c0c2df80d11546123c58483e50f221cc4380867d0cca19b44f88a67057e05ec071811d0236054401380668a870c0c2df83d10ae2263415387670f1a0ed4511867486bb268445682b112ea150c1ae83e50b7e0a9c3e687010cfa28e21aec5bf054e1f2c181835d054e164c1758b8e8a8726845bf83030b7e15a42a1856906062b5a09ac2c9026a0b32584c2eb0baa2c225bfc975116d268645682a717a60ac44c688ad0b7e25d44d087cb06060d765bf867506ba2eda4d0cbd305622634456857107a216fc4ba88b7060615a45e58a230cea0ed44d04a238606288a5e5c3030b7e26fc46985438cea150a132c4d504c922de2b487fc84cb099447c48ad916e2f745e982b1115a2f2c3f246f58b7e1bd25e5c0d515172c945b483ec873b14ac1ce86df078217ca456cbcb06062f942df8561111e1cd424c8417130e1c0437f86fb0cfa199431b86e704fe26fc45683f7138a160c0eb812303ee2a2a5e5c97517952306460894497cb2f4c15883d117ba2f942b087e101aa0fb45f3c48302b92f961e887e501aa2c941f64be38a0a1ff25f0c87f05012f7e2b48884826b05c409a4bd7960623c42d54bd18b3a121c0904bcf90960dc25dbc84b0fc52e8e17887ac971f17542ce84870bcd2bf62ea8afc849701cc32b824a9713158c3c348058ac6211a2a1cb8f0f85111604884c0856325d4158844508a2113c2a187fb0f461e0444d885f0a1220b444d85bd081e160c376867d06062f3a3ecc48316ad150e2228439089e0dbc228840f12ea2f5c3ec87eb0f2620cc41588230a12160c37289a305ea0c344028ba30f9e096c5eb8833081e14242c186e50d9620ac3f5859305d20b244178b8910622edc2ce85430a7629b42784b8983b62ba23ecc44508a21f6445bc95d0f511f664ba844508a210e422782b107ba2f5c5c48bcb116e0c0c5eb8bdf17a22f5c18187d9093e1f1a5efc30317ae224c4e286ed0cfa127c3df4b898eda2e243b3877f0eee0c0c5e8cbd1138911162228b9e979f1f0424fc24305c20ce2222c49f0562103c4ba85bf17c21e3c3cf8767060611ec0c48bcf088a2f7c3d04be1856225d44a08445081e2f845f1830315c21fda5f1c5bf17ca)) (q (ReplayFast.packedGroup 6 0x3400b81cf01c209e206bc2f50fd2164c165859d08d61c82064c06b172d02d62b580b5133d030e2b3889e817f183c3dc40b58ace0a9c3f0409f8b3a12040ae409785a629842eb82d105be2caa035c48d1301016e1e484530a2e0e1c568838c809f114c535809e80672b243fe4031857a06b40f04025860627a2010cb490d1d007e28d892480372df43d4400380062cf2002c8d311f62c0c46585a880070f744b281f5000a00840128563000606ec00f859f065a07d4002802104d609e412d82b5052616fc0c78ad7084a2144525880107ca006c07481610f8e00cc16a86750cf6234c33386c1050209fc15f89d70356008e07285ea803f158c01880b1000607d40028021004616fc0c78ad7084a214443c87a90f0e05540d4829310021f1c01986750cf2013c47d862308ea11e4087811501ca007c2f485ed0c7a1a5c2d485270f39013e212818f0b7e02d2019c18f0b7e238410f833e8063158c01081f5000a013c3e34023804200140fa8023004b0bc42b187c7009e2e22011c00303ea0014010832d0b3e09ac0dd81ed056a02c4012847908f611cc2df842500d6063c56b80230cea19e433388fb0c462b342b1822d0f0d008e2df8022804b16fc212806b0212008e4708a7b043e24ca010c0050b3e0cb43044005854a07f4002802105d20bc41f280e90ecd008600282a503fa000c0dd802107ca03a401182790aae025a011c005054a07f401083e501d21d9c06480d70d66025c2c88016804307f40fa82a5000a164c04b804f0f1500160fe800505d20092002c1fd084a063c14b81f5000606ec2df80c307ca03a401182790ab60234018823502c2008433a86790cf6234c33388fb0c4619a4360831d139a2c0c4df88570b5202fc4eb80e503a607cc0f88523022a00cc00283df098100ce1a38345108221341be8b0f10b10016002839d0c5e0b12010c1fd084a063c0fa82a5052e030c1f280e90006023401885bf14f603d40fd81ef04921ed45818bd701fe05f433180e50c4e02fc010805b0981008e0fe80c307ca03a4212818f052e0a940fa80030b7e0cb42cf826b07ba02c4046802308e611e43e980330cea19e44698623160607c408a40338b7e01ac07a8032818707f40fa80030376096c2c982790162030c1ae8023884a063c0c88023022a0d143858620818707f42df842503ea000c0dd825b04f202c403582970186042423d808c818716fc4708a7b043e1eba011c5bf084a01ac0c781910212045453d861f0c42234c47d86a30186008c1f041fd865a167c13582a50e8607f400141f5800607d418183dd042e257c1498bcc842f000c0fa85630f8e070c45041fd8d261d7a0fac3030b3e0a9414b878f0f5e070c49e4191884a16fc03581fb021229ea001c59f065a0f74001417d831e10942df86b90d8a234c47d867d0c0629ec05f80c282c3278c478830e818716fc12480c2817f02fc511415f87b203ec2034151809a1424102400380062cf2048c9c7067d000e4b28a6700060ba4048802587ca0094074c47b01760bf40c784250b7e02d44ee402585e21c243b9877912720ba41f282fd05a2063c21285bf067619d433d88d30cce23ec360830f0b52275c14b876d063a2c0c07282bd057e08bc0d68211024a18b431786310bda184434c80bf004902464b2800314ce0bc41748b8912662ed4027c47b0176063c21285bf01d1000e4028a67031e10942df89650006024417a830305fa0f94165811d02a202ec23d82e111be051c12186350c66188c35286bb022a013c1f04151852e0232048c18f084a16fc04880bb08f603a608d80b5804a0422048c0e907ca0a5c0c785bf084a0b5419d867b0d82275c33c8623139e19d447d85a9061e054433388d3011a0c7458182bd057e08bc108809101ca049431786310c220094035815f0d3102460c785bf05aa0cec33a8667011a0af44698b03035a23ec15f84250cf61b044eb86790c46273c18780bf016a04941ef862d012217b40afc2a50f2902363cd808c821319ec360818f084a16fc369817c81d3164c0c784250b7e0a5c152810902be025c121806b067e19e433d86230d82043c074835d02f9057e2c9808c82130a9414b8593011a025c1ae8090818705441bb4091831e16fc2128243067e19ec36086790c8a188c01885810122012457f81fd15d6038c07681d103b6142c42088371356213204bc7670baa2e02048c425148a063c05f85bf04860cfc33a86790cf6234c47d86450d82054408489d706ee0e4c1cc85671481023657e876c800720144b2800306060a5c3d7406b831e057c12480438c461ca2019c78b0572063c2df833f047a0a5c3d7803100661c043018665022a07d458140338b7e16a429185ab0f6a1ec45d085d50f8a2a1c28683ce8007252c5338965100a000c010c4730c4a030a001c18f084a16fc0018021004a02341728190804b19e433d86230d82111408a40218b7e10940c7806b0b020a5c152878b0092092419f86790cf619143608aeb0f5e1ed428540038e2200941f285bf031e00cc19f842511b612741d8800300861ae436286bb11a623ec30186a30b5204541f0822b00420d1414b824b06ae1eba021c2a5084a063c2df84c1004a000c1f28033067e236c24e83b1052e010c3c7824b045608a42d488f11605010e2df818f0066109446d849d076216fc0c7833f0482) (q (ReplayFast.packedGroup 6 0x10c19985d507ba08ac39280d301fe16fc3d187df112e1e045b0804d038a0d7605c89ea81ff092c02183330baa0f74115872501fe25f42ea83dd0456164c1ae859d103e0f54505435d809a0b4419d881f0cf211e4322878316120d7207fc59301fe167424185e687ab0b7c23c40ff85a2130407f4333820a175c224848900d62a541ea83d307462b2c00680170de5010e12583dd0b260ba440380d3052e0ccc2ea822b0b3a1c9424181a9002a0034427801716b20e3c2df8691009a03b4121804286671ff43c787f10ff6141c026818f0b7e02343d782e106a5092e125833180060cbe4a587da8497041414b80030f3e22043fb885b1592221c125845b1095092e08285d701c1032601282fd01920f9211ac371155108b605c823481930c0c06482a515460a6c45b41e1952a153c06bc5190b190326082859f065a035c24a80c9000608b442d40c9820a035c24a859f065a03242dc85bf065e0cc40f080030fb622143cf8883038a141c026806b040a1df432180b90bf1032608280d7092a0c0c17a859f065a0324116c5d503c310dc1e88a950ae216341578261068a23e427483708193062c4a582d10f9609842ea8a350bf603244b6418b929612743d640d7860604142cf832d03c208b42dc85bf0006035c42d87f110be2ca42b9844909121634531854507a6255c26480770965035e0f0822d0b72035c19985bf06060bd4222818b0f16092c02687bf0ed2107405c881f13d5062e0f0822d0b7e16e406b84450666168c18181c712ca2ca428d804d0a1610744f580b90eda09840c5451b8f4611ee22484891662298a0c5c573009a142c20e847b13d602e43c187790f02062c1d487848a1715a4447444580060c0c3e5878d0fc21f5c38a87dd0fb61f7c2b9826103160ea43f140d786060a5c17480d683c30c0c17a82d1088a04140f0850b04962e4a285c1050f5a078616e82e10f9607843b5444586060a5c222422d892a08b427ac7ad0ad21f0a0f0c57303c108b624a8303045a13b63fe85690f9508b624a82f5020a15cc27687990faa090c40f81e1045a1dda276c573092a0bd408281e109da127624e818f098113b62b481c70f4a1e0c121822c89831e343f08507009a0d4a0f0c2610b260bac0f082c9015a29b4147449d8f1a1f843ef8507009a175c1a9806b03021daa24ac303052e0ba4222c5d501ad0f1e20688f508e10df601288e10676226c0c087870866122a1a9c1c30889062e182830705ea0d9c20e804d0a0e125430f86410d160df41bf8353078e09240c58838878f180434d83c6892b0bd41b386710d962ba427081d10b4a1eec14740d381a6217c069841910b902460768181012111ee4e78713172911e60c080b9124e0cea23ac42d009a188c3348ad512120df2021c0430225111612189e4884b2c9c56f43e18eda1ddc3c0804d018d0f7e25f85f506fd0f3e3ee87cb0fbe0efe18180ed15090ea62248842873b10dc2b880bc868b10dc1e88a6f0e0a11941da40d3885a107444640c7860603b41a24097818e034a012c02512d60e741df809706f30ab43d24097877e0e742cf832d074a025c425889e812f00941ce837907520efc2cf832d04d60a743fe893d012e0e944df865d1162207c0ae826d0162150a1dfc025073a15a41d4c7e1055a167c19683a507522eda1d6c2d10bf50ea614e878d0f960c0c30787ac86f30de40018bde86f300941bc87da874b115c135439d804a265a013c3d111fa15c452a8b65152500961968379004a22243b180d50546009c5454025854e1d64153839d0eba16fc14b874906060a943a183a9074a212c0128760875322b43a0811b0e890e9633a843713461d6a1cec2a7054a1d0c14b87490892175c244875704ea240c3a2854f0b1a1d7c181860f0a1a1d82013c44b004d0e6606e80cd0ddd08be27085a107ed00c6469866711f62c0c15e85a9045e147c018852b0c7e1b7a1c9c9e913b10de6001884486ef0ba40104185836e135a074cafb01d105260068928806300c4581406185d2096c0c28061029202c413c81bb048905262c98145023a0524166435d85d61da21a2c5bf06890b1621a82c486af0eb424a4345883213d219fc59317850b962bd84ec858b15ec591424b85d625d2120c30d17ad08d616e87ee845b0b7c4a940218bb60082115cb29134108a617e86f4842f13f447741fd85ae2c7a091c0370245049e130812683eb113c4d641f180aa2f020f7c5c1138907862c98988835b15e45a241ab80762ab20afc57f02bd06a624487d8832315dc5b9417d8ada20320b0c57916b905565888a6a826f09644de40ff85d21eb2074c1810176043a001c56700060a942b587e0803f146422983c915b2007a05ac2f11629027e15689548007000c475405b820a013a001c003013e114c1ee8a6b00b5027e2b580b5020a000c2eb83dd013e1f5407083e505fa03a416a87b881d30f742eb810501c20f9407f80e90eee2c542c8810881d3175c3dc810501c20f940748906821300540068b4281d3060412188d9163e03a207fc2f10eee1ee40c08243066e19d446982970fe22c7c4df80e990ba04dc431409f80060f744b281050bae0f7407083e5013e0b5416888750c4a2c5204fc3dd0bae041407083e505fa159c0748a3b013d03a617887830f8606044e98243139103862c982e904b601ac2ce8481002a) (ReplayFast.packedGroup 6 0x3fc3df87f90cea0e4c44889ef0a22279c002859b04ea25ea05ec0d10f4502be3df822d0efd016e0118043089a15cc50285170045010e198801f07aa009416882e907ca243c0018880803f008c22985d7015200c428e8a550b1a0dcc2a7801f0912240c021814f14a5010e0118025020a0cb41e481f112ad007e22985d70152147452a8373003d00c6011805b0049009e152804e8047008c4b580231142008c3e380af07ca008c064802705262004181804307a207b405e889b0b7e219443c873b10a2009416a837d0cea19e447d86690b56125c01840af804e032407280bd0086008c0128105065a02bc08a87c6815f0a4c1ee878714b6036c0d280ae822b008c06480270526200418180bd113616fc08d8b2504b6164c01180c901ca0a4c400830303da009443280bd113610b40c7868f1532193c2a38131003609e40588a388193010c0118865004a1ea402680bd113616fc0c7859f1142141c3e3835301920b5417082f507ca1e1c16581730581039601182f10f0e1f1c17483e510360b440128865017a226c21685bf031e21e439d88511142046c02286750cf219ec3d486690d822b1c1498801006323ec2df85a90b56234c216803116060c7427d852909be14940ee80e5046902f60218acf004d011602683e08087008c450896f008a008c432802511261074021889b004a0a4c40083031319029e43f89ec808701140118865004a224c20e88790e76214402183e505fa008416882f10f8e1e1c0c08293100203b44f989ed047e091c32f86630cd6189c15e82bf0226043c107811f014e29a2022c0231142219401287a9009a141c022889b031e16fc05e87e50f8e0b741a940bd804a008c022889b031e21943d4804d114202f41f282fd07c21f1a05ec0230f52011444d8025031e219401385bf020a117c4508507009a02f43e380c98486070c4ef40bd84b6164c011802511261cf408282f506060c1c18282cb100202b405e857d15362dec54540bd8b26008c3d48025031e0cf424c85bf07ba2194026841d0e76214445281b106ce1a042a7847507be149435e83c306ae1e1c52d8a9c808b008c43280250f52228402283e505fa00844b782d1009a0bc43e387870302092a022c023114225bc021c02306ed009e4238023804a04142cf80430316008c21b802705362f3c5544027886e0a6c0134023817a062c02181ed019200940f0835907ca0a6c11780d3068a0dec1698115027205ec0c788e10cea19e4469866711f62e1c3118719057e1be418785ab008a118c5078031063a0774011437b8fba1f7c52487ca86b3034c1ee85d5053608ac1ac811589da031c076898d022a1e021acc76b13060f3a1a2c7f101a621744c6885e83c3062c02184490bae0782199c56f0a26163211ac6b506b20dea0c5c0bd066104560c080b9122502f6152804380860094082859f065a045411a80bd0f1a062c4a540bd822a00940218571020a000c3cf843710960dc414b80bc846b2b3c0b1c0030f3d04560218025020a167c1968163046a04540c5c43710960abc1b88344822b08d40b180c9004a0ccc5cf818f0b7e062c1f2832f0ad604520c5c333173e16fc1bf82d103150dfe2c985d506fd08d60b18043004a04142cf83ad086e212c14b8234875b058c064802506660eb41f28333009a000c4428883031e1ef41f0c2d504950eb62ea859305d20dfe2ce8003009a2214441822b0f7a2eb40c782e10495058e021816300062b3c19743358ad21f6a16bc5670fb5058e0218a5509ee10f442585d5004a041456782970006216c07088870fee1ef402683e50486230a068c88d0f021f043fd824303f902360df89ea80870324012804307ca0234463808d0006010c06887a10f3e1e4423d87a315721cc2068c08d01a2058c117c5bf045d058e0b1818f045f1f7c0bdc569112d058e08a89f10cea23ec2b4888f0e62225a08ac7ad05aa1302068c04d0baa0234001804301a20cbc22484890752031c20e811502f60cd426984cd077a124c0b18569113e140c1b386ab06fd058e3f08bb70f5a141c1b38163107d0456001832f0752031c20e804d0baa0b5c2b4889f0a060d9c1d680b1022a187c33886cb045d0eb6224854302b90b5e244832d0fc20eb42fd824b17460bca068c04d0baa02344b284490912031c20e80d102f6133424985ab0e0219f44ec84f481a312242ea847913e20eb419d40c7911e15a43ee408d81a202343cc885d018e217c2df8a49120d031e48c8297016a1fc40fe8776811b034424e808d0f421e8c0c785bf0e622154380408d809a023439283e10b7e225c3c082d704961f02046c5d502720bc448082970b2202345ab80c716b10f8602680d30e4a0a5c24a83e105ae08a455080ed0ff512563bf82d70929127606884b5052e02d41d4851b009a122c0c082d7092a12745648b7913e512763fe824b0f5d1256447824b0f7d122e3bf876d15921e1223cc4490cf2188c08a80b11372150c222c00d06c103fe3d087670f1e20f4076867511a60c7205ac449016a155424540d1820a0ccc07f845b01a10f56001888281a3212c00188811106221c24c80d10e610cce001885a81ff000c3cf8885009a1ef416a824b030203fc3be424b8486202c41f40ff816a1644090404384960f7402183330baa08ac07f87990faa218442f8777038a16fc1ea40ff8496))))) (q (q (q (ReplayFast.packedGroup 6 0x1294125c8e7157d084e2bc85b1051618a20b1c1630361062e1eb84a7078d058e0b1818b136e1e1c2e289b70f0e0a5c2d6876d0e4a006c48d807b07ba1614152876704960ba449c876f048623644f9878504261dfa125c2a50ece16743c184910ed2119430785af0a5e1e120c5c563046a171c12c85790036246c0c542358036246c03d8234848f05ac194423585e2171c0d28afd168e0a94243884f001a057400a8017071e183c36a834b1561058e00d85c902c6191a117c4a90b6503fe2bc843d094a2ccc2028555051a03fa116c5d10792129421d40838b9a2434286852f09e213bc2008082829f173c0aa8a9f0a3214bc0a78add13522864459855303ca26540bc83288453114c55d851d055d086e466833684271734486850d0a5e2b9411b420b8b02173415281150f4605540a341f185261c3a0f0c1e1113907ae5b3883a80f701ec00d89f483c312042c3407b8ad601ea047c08f0486181a0dcc5b313262dda086c51d021906d640a82f70ff500c601887868043008444d41a58b8e2d7c34740c98b8a069203dc07b019206c61ee8964834b1674234815e831720ec243815e82e706dc10d40c98ac603220afc3a302e5032600d891b07ea0bd41ee80c902be038c12c801b144a15e448d84130b8e0a5c0c585b30f0e124c0d2415f84b215e414782930b8e2b0c2d9823903d6004c0da855f08da0f6a064c2f507ba057c06485510ada200417b85c707ca0ba419f802112da2d1a064c0c903621c9400d891b08260bd42e38ac30b66124c1fc86050d6202ec332876d0f0e1e14152876703b60a0a0d8c2f1168e121c2b3815c81930bd400d891b082617242d98163092603240d2c18101761812064c76d05ee0f9417480c882c70bc4562415f81da2b8203dc07b05ee057c3ee87f9052e158c449415f80f6057c17a801b123615dc0b1415f85ea0bdc2b1815e83170bc42e38b4708d205ce00a814882bf006c48d857702be0a5c5ad415f8036246c2bb88010b9a16cc253872080f70bd403d815e82c7171c2d984a70bcd057e3ee881305d2096c5a38a3116b101ee17a815f0b1e15dc03d85c7042616ca03dc96305ea096c2bb83dd0b8e0ba42d98b47094e2cb403d849082bf163c2e489910fba204c1748b4709022d620a7c50d143d051e21e8256824f11bc48e411591260a943d040ff8b9e2642064c5db0b261674035877a814f0e3c16a861a80c315840014025801e001c3774023800621ac00dc5630007000c4508003014e2c94001896f014e03240018023004a01844008303022a226c2df80bd112610d4555859d0a8e2a6432787c707ba099c1f680b1031e262c066878705c2046c33a88d301fe229430787a9003619dc319867511f616ac51c8493096e19cc08e8146822b0324001802081ff224c13388c08193000c4b78003014e2c94001806110020ba41f282d10606009405383dd0e7a008c064889b0b7e0efc470889304ce19d421a83ed084a234c33388fb04ee09c418e8b03057a16ac07181d10416124c0dc854d080d032600180a70046111c13a8a8a80c3000c3e38003114225bc00188a100c21e1c06480ff1136029c1ee8a5b004600942cf811507ca0b544878893086a262a08ac0db0b26049c32783d30a861e5c21a84b081ff000c178896e81cb047424986728193000c05383dd00c2296c3c380210046029c22380031516176c0a7880e80c3000c45080c912de000c3e38003113616fc01281810272029c01182e100c2039414987a90486070c1a086770d8e2c9414987a90d1e1cf4327853b07a610941f58a4706a2229427e84d881cb000c44d85bf014e0f74012881b05d20cec1f28675121e23ec44982670afe16ac249815f080e03f409986730c9d018617085bf004a0604053800310f221440118375081e10d4449849904520f9414987a90486070c1a086750cee19ec47d86330ca61b0403084bf158e0e9c1e2869d0d1a088428f85a68193000c45080a70046111c545802104ea25ba053c003108d00c617087c6803f0b1445240038046000c00f8571008d007e01882a50661000e05380250006007c18180c7017b10644c6401f814e02f42764003803e000c064854b0baa03460d4859c8193011c01140a7854a00c2001c0bd0006009408287f711020c0c07680c907aa104405340c98006008c018851d003e114c2eb858d0a9616742408120817b0a6c018c023015e0094082832d017a0abc01180310ae6011a05ec031003e008c05e85d5008e152c2ce848314160b841c740bd852e0094018801f00461754023854b0b3a120c0d48b01077e2d62018c023006202be2ea8a86806300940b1803107aa0cc42df8297000622043fb8303173a209a02dcb2716a60faa021c55909aa109200fc0230086007c28e85d50219007e01180430ae2007c0018047065d007e01180430ae2007c023c5d512fd007e02d85bf065a007c012810505e2068c17480430046011c2cd8a8680b70cb400f8025020a0bc40d182e90046010c3d18517021a16e42cd8275157a1f4a021c01f05a2009402d8043079e05ec28583bf116d010e152801f05a2009402d8043079e02f405787a1077e1e3a057c02505a202bc1f2890f0a1502be2df818f05a20bac05783bf0f5e08b43b640bd803e05ea021c0230086113400f82d1004a0ba417883e50fd202f42df890f11c2) (ReplayFast.packedGroup 6 0x167c2c280310f3e011c3cc836f083a2a7c3d383670136187c33a86b9021e044c05880b70166012c06b84490f4603843d28b3714a203a40ef81dd066e1c3411e849b15820ff429186b10a9205941de813f097503862c587a881af167c2c280470f321e842e2858f12b6150c27b851b14a212d40ef81dd0e1a056c24d84ad13b62b02063c5c50b3e00c43cf8105011d026e07686710fea0ff42498af8811f16144bf807b886e2434020c3710739008601085c50b3e1614017803100f60a9402087ad0f7a1ebc06b840f086e047c3df4041854a13b42e2808f025e03842e282e10a32256c226836f081e06042cf85850b1e031c076811f0e2a1f5c3e887d50fc2045430f86510cea29d408980b701660104025809b066e08f411f813d0fc614bc27885af03a2124c5488284827b02cc05b80ed09f60d9c52881d103ba08242f885ed03761b7c2fe849b07fa2b04358852d02ca147c09e822481371f443eb871505ea0bfc1808af91586183424987e30bd2077404d41158faa03b4338811505ea2be45618493156e1f8a08fc0b901da060408f40e18b8a04bc2cf803101c21464589817a825f06042cf858500621f6c44080d7017203b4207811f922a043c57c861f09262a0a047c5c5020a04344b2843712b62d941ce407b854a1dac035c5690f05008601787c712d6163c01888890b8e2d2c3c38021096a200443c832d020a0ba403d83e5112601ac1ba841901da06040fe82f7047e0a04331862714ea044c05b808f01a7126c08f860a80d72c945b4806a80f7171c2c78b25025d00862e381810062222440088510e76163c2cf832d1136008403d848902ea193c44983d3094611c408e80d307ca0ba416387e5158616d405c88a50a7a1aa4264844710c9034e0c082e103fa0bdc140865d11a618cc31c867505760cec107821d0b86051438180b7154900be018802f01a6163c2e2814f0536051e4be878c81a700bc064c7a9052625aa035c45f14c500be018858f028e17140a784f50062163c0a385c5029e167c035802f09d901ae16882dd167e1f6a017c0310b1e051c2e2814f02ae2ca41f2816312fa0bdc035818f096a163c2e2848f02e62ca42cf8585065a14644bf80d312460f4c064850b01da27b44f989150cc608f40588627136a044c1b08041005d01ae2e2859f0b0a163c196806b02f5058e018858f0b8a053c2478b2905ee167c2c2832d0f1a058c3ef818f02e61f74076841913da27cc331823d0c4e043c089851912fe02c40208923136a0f4c1b080c9005f0024005802f04d2082453b823909ae0ca45614173886e0f440868a6282c717140828449045224ac19987d50fba1f8c07689ed083a0d9c4fb41578062163c0a385c5065e053e41d848f054a1e7a0a3c96b006204e452d81298b1e171c41d41158fea1f7206bc59f0b0a173406b40ff88662962074c2f515f216c42498523158103863ed87df0892146455d407b9112038c076889304ce10cc4964031803600c403d8a15006201ec00d8a130ac6006c01888a9123617540f540c9895204a2018c5630061029e11f808e813b055c04e8152806301ec05380c9130a00c2064c0a710ea01ea018c0a700f62e5c053801b123601ec16880310b8a16742c283dd020a096c064832101c2009c248846708d604545ea40e180f60b4400d891b0062161412d80c9014e17142ce83dd020a03fc070849108b6119453c895a81c304141ee80e90062171407040ff863e0c8412d85c50b3a03fc248846b147e04560b982cc81ff171413b40a78062006c48d807b05a217142ce8487022a00c400d891b00f60b442e2859d090e029c018801b123601ec16885c50b3a121c2c285e704b6057a018c07b006201ec16881a481d301ec07480ff05be0b743b485c50036246c03d82d10b3a121c08ac2dd071d03fe07480ff00f60a945cb40ff80f60b4407482a5146903a603d89690fca0a4c03d8031046a1f9203dc01b13ea01ec5cd8297036101ee07f801b173616140b1813907ba0cb4082807b01d2045448d85c50a1a24342978ac302f2116c56e85af055e12b4127846516ea16744ca82f2822b03fc074807b00362e6c2c283dd065a04142e6890d0a5e0a9422d8a9f070a28bc48d8ac302f216bc11884ad0652119457a40e980f6006c5cd8585123602fe2e2850d121a14bc0c882e50ab6057a03dc1b101fe02fc56d816300f6224407487fe80f72e6c07f8adb02c62b842c0807b01d204543df860f111d02fe0a38b9b0b9a2a1c07f816300f6053c43187f110c202fc3cc414f829e1e9c44f83551131053e0c0807b0ace1ff43d287c3009a140c0ed82430435051e2b58b9b054a258a07fcb9b003616140a78413084e051c0aa8a4f01fe21720a3cb9b003616140a78413084e04142e78155149e051c42e414f83622e6c14b8b9b02c606c4196814f0b9e006c48d81750b0a293c25a820b15c203a603d80e884170414105807b0ff2224442e89d3122226fa097c5770b3a193c0c883d7094e14cc23885b3058e2694097832882eb264c2528577157e08ec53e8277048e0ca4116817506e210342ae83d702bd09de252899307ea0c8c21f848107ae11c4163859c81d303b4074424b86c6002c26b406b80d6092c4918193094609dc56942578aee264c252825702d609de55f823b0651092e246806b1246128c12542578aee)) (q (ReplayFast.packedGroup 6 0x79e0f3804084cf0db402042578a620102127c4d50081091e2ba8040847f15ec020423d8ade010211cc515008108d62be804083e31444020418b8a1e01020bac4f10081058e279804082c314bc020414d89d601020a3c4db09ad045626d837281ff136c1b840c38a1a010203fc21d0022001c007807f01861b84001873e804b0dd410e873d007609ec01f8011004a0e74564872e8187087439e8011000e003c0f6807f0dc20084156870680ff0874154873c80fb013434a40758aee062a01ec5cb136500ee38d823902c201d415c871b00fe01f401e8011000e00ec00786e10186167c195828f04b2058c38b40c3847e0044003800f048e1c6c11a814d047e00fc0088007001e1adc0ba873301fe1cbc0a3872708361b8406185090b061bb433e81ed0b0201d438d803d0076009415b8137022a0a3c36682f513b9030e061871a82eb08fc0088007001e091c11f871b02ea030e0f880c282eb1cdc0f6823f0e36141411e84b5047e16040088007001e1adc370814d00ea1c6c01e803b056e1edc09b81150b060a3c36686ed05ea05d211fc71b000e004411f4235852a08d20a6c14d0475091e2b186f084770044007800704761bc20a6c0110e360534003823f801e043411a416182c208d20a6c011000e003c0a680190b8208fc391414d8b7201d415c8011000e003c244823f0dc216f435b891b028e16741b083a3136a128c56983d301d205344d2423f82c2030a11dc5670e6d0586148871a80eb1c6c03f807d00ea102c11d8011001e001c130803b007a0a3c18986e102c21cfc10e8002847b0a54061423b8e3608e62b98224846b1c5c2b48736844b1cf410ec5610e6d082e00d86f08187159438b40b787a210e41f640b5885a01341ae404180821f8c2b4889e808302d45e24029808204b40148b04816b087441880b5110e00c41538760816b087441885810006229c05b80c3043a20c445e8003114e229440c82250ffe17142c787c5054e1d841058243046a226424480b504ae1e140fe8890846b1f1410e8831117a000c45388a501860a9c10582430ec2206416a82250ffe063c4f980c7112108b606d80c0843b227c10e8567110d08a62bb85b0843b08a42ee821d136508a62c88b4e844b0a5c5e2421d89062d3a061c0c3110d086e22c8b6a84171604010876084130fe41fb80e710e5081e013883283d70f5c20189b1094e09aa0f4c02b06c503de1ec80f70811077e592868e83bb178c286852f03d1019e0338662822f163c4cc40ab822e02ac53241b78ada25fa0d2c35f16a1055e2ac805a828f12242238155028e150a0aac3a3002e003400a8349069a0faa0a3c4470912176c1e484c90946228c57884890bb6246c13a859c82771584454402f80620414010888b112a22a401787aa81830bbc24789010aaa164422283f0809f0bbc51d8900804f175409d8793126a1f3c15382970e9a1fac0138823084220a403d882b009e2b2441a8831075220b43c987eb01821264076841d009a060c38f811282770a9449b4127817229d205dc50315d2285c100404f90461fac3c9882b06de2b2410440278fd607b42ea8517004e013c2078441089a114c418882b105220b409386b10c0602ec2b580c10f9d049e3f580ed07f61bdc1b28499046e20d2027c0270baa24d43e782970fd60a9c3a6804f10462b24415843d105a051c41480c106aa20ba060c77113822cbc093404f8baa24d43e782970fd6076c153874d004e11342298441105220b44158a3d00722f643b8403981da281c05d4027905e07ac2ea80390e9a009c411804f105a10b4486858d15de20c42a785710ae620ac3f580ed06ce2b240d287930d620a9430187cf12960fb424780c114ea1dc2027c5d5007229542c6882b0a9e15cc3f581b7054a1f3c481813a804f175401c81570792009c4bf8155009e153c1c683ed040e16da013c157004e2eba0abc74d0baa20b449a87cf052e0a944868a8715de1fac3c98831105612640ed80ed02ae20a455986f682af17fc01cc5d503be055c411851703ba24d43e782a7054a09d44868a870b1a0dcc2b6820b007202860508079079614da105c38b125e0fa409341dd905e055c411844d03b9082654f883082af20bc0ab82970ad21f3c104882b0ace20a410582a50f25082e153874d0fd617545648831121a0f9c13a8126841315a43e782a706ea175403d81dc83d70a9c0ab41df905e24dc06e81dd8ace20a20dbc7930e9a1784027890d10462b2441841b18af60f442af825d0849069624c83fc82eb19f4513417392b2000a0b2c35109b1058e2b28002805f0a6c017415b83120b841a041578ad21f3a05dc0bb14e9053e001888b00621d92060c0c1017220a42478770828f114421b874d159220aa0a2c8f7167d04f62ba8b3a825f10dc1b741298b261672093ca3d0b39048e1fc83f701e2048a08fc2f7137d04562478128821b0a5c37440e98b2a11c2070c3b30dba14b206bc013036e049c16740c78b3e1734047409b8d620fda020c48515ed00be21b810d06660102010c02f0042026c14b8146813700bc14d8020805f008401787a90b8e00c4444832d0526163c2bc8b4b117e0bcc2d98ac30c9e0f4c23781ad030a1ce2010c02f00421ea43b3878b05c2031c04d40b78b8a163c2cf858505d2096c2ce848302bd026e3c787a101da1ea42e2858f0302) (q (ReplayFast.packedGroup 6 0x2072053c3df067d01c61238348808708fc1e88070807b163c01e40078086001a036c06d014d0f6603688b8876b01b452e43b180da23fa1d7c06d0d190e5e03685f2872b01b4306407380da01ca1c8c06d0c010c46036831086bb2c0c14186d70e950d5e0bf8353802a005c0068024846f1d1401887b284330f0c1bb83df04ce06941c3406f8b2a0f4c1ec83e904e20fb403784710026097406a80db04ea059c09981a1010e086439641f187a20ed2051c3c7021901c6133803e80df0fa405183e680db0d5c43c806d06ba1f5c2ea82a1054e0a5c4128755000600c4047886880db01b41ff887880db0ebc1d881f110da08dc20b83f70d5a184c1a981f1072e0e541c8807100de01b4219423790da08dc41283ff10f21094213443389f22902212c37b06ba1f5c0d4842513650ffe436823706ba10cc3eb423783e20d743eb83b1075e0d5c43c800310fa0a5c15382370fe50fce0d483e7078614f4531854f0b5d08de3aa80ed0042076c55983fe83e307c41ae87d707e621f405f835710f102fe2e282a5048e163c05f80c3052e0dbc11b43f387e615841ae87d710f2000c219c2a110490fce1cb8395072201c4037806d14810dce2a183ed080a06a21acc1a507e507c61ab8373104a21e4001835d03e221f43eb82a712b61d54226835886e70d743eb8373054221e21b9c35d0fae0bb42ee84250b3a0dcc24184278ac621a2212c59106e510861b880d0879f021c06f82570a9106761e7819d07c101f6281807c80531214014433f86ee0cfa025c42d00950d36221834c86e30ddc1b840118ba60042190c5dd0641104625a845e881712d422d41a3896a068a202c4b5095d100625a84ac82f713440bd43fd899605ea1f5c4cf02f50fa6266817a87cf13240bd43e189a605ea0cdc19b02f5067e0cf817a8327064c0bd4195832a05ea0cbc19702f50f7e250817a87b712040bd43d988fe05ea1ebc4c502f506760ce817a87ab10cc0bd43cf88aa05ea1e6c4c302f50f26263817a878f0f340bd43c3879205ea1dfc4a302f50ede252817a833306640bd43b3891a05ea1d6c44b02f50ea622b817a8747176c0bd43a18b9205ea1c9c5e502f50e2e21e817a86ff11240bd437d8bae05ea1bdc5df02f50dde223817a8643171c1904373802e005400683b686e315542c8833e86db08fc133816286630cc40bd436388a605ea1aec56910e10d66018886886af158443843558f8e1ef43dc81b78b9a06da1a9c3af07661382097c2cf025e16321a0c04710cd0c862b282e5926a000c50e4005861a0012117c321046d054e2ca822e813b08fc1338a92811b02740468152856f2a3c0bc826981be09a20dac24702c216c20bdcba9113605ec3ef81b5054e1d720dacba911360b94416800302f61f7c3e088970062220c1a082e9052e2ea444d83e505ca20b400189e102f61f7c153875d06a21c9444e834f0f461fec0da88d9008a0ada1a8c2f1167d0d3e0f6802085cb2e7c0d485dd02f61f7c17682e4869b099c07b434b8a12270a1a4c1610b5d0d1621a8276868322743ec8b46845f04341178086867f06a402d432585ce06a40944263849e08d4131855e8633116405442e58b3a16445ab42b7859e217a05bc0d5016d012e02589fc843f080410f820280830f4411f855e800f001c02041a5800e06920a4c0070291010e003804284e3001c212426b800e1bca134c00705c9094600382b68477001c1a44225800e0d3a10ec0070741082e003893a83fb001c3a841b1800e0c9209bc00713290436003897281bf001c128408d800e2582043c007010d01fe2dc85bd167d00fe21a8402804b001c00c86ef065a0e842cf826b011a082a00cc007074206c400380310de204141a6834f0692160400186b70042009436d803f021a1b8c0d68809003206a4247818f01be0fbc207844d0d22013403f410d804a160400186b7004207b4082832d04f60aba012c0070b02000c35b8021069e0d3453b858500621bc4082834b17aa043450181370032009450586d903fa090c3574025886e00920aac2e90251023625a844b0352055200cc0070b1e0d341a783a1003200f437080310de21bcc04681b1978e193a046ca7704e2045a00cc007069a0d3c1d086db17221ba453b811704d20b4414c86e100620084378803f02aa113420784490d220064026818f00ff0234357403f800e02c405c8a0b0de5009655a8408802314cc18c85b4800f01fc003400f8bc60b3a003c0070022003c10e833f004900ee2b486c2804b0044003800f0d6e08942e6800f000e0044112823b0d6e00940db8690804b0044007800704761acc01d827b044a00fc1a086b7058a1b0c01282a703610d06008800f000e087419fc0030dc2089439b82a1036315a436d418589b60612050c4db014101060d8804083bb0774020413d827a0102125c4db0495020e04180408427084c02040bf817e010219ec4db0915001600280408087010c0204333921a0102198c3a9008102a6054804084cb0994020432b96ea0102191cb4d00810c8658b8040862718a4020430f8a6a0102182c4db10410b964d38040846f08dc02042cf93ce0102166cac3008105e60bc8040858b2a7c02042c19336010215dca9700810ade4a78040851b2934020428b90960102142ca2f0081069e0d3804084ef251402041e583ca01020f1c1e30081) (ReplayFast.packedGroup 6 0x1643ea844d05ad02ee2da81bd0b6100e601c80bb0e8d00e606c87cf0b0200e401040d985521e3415580390e8d012e0d885b2807315b43f0803912c61f6c1bf8047041a179a01cc04b0faa016422684410fb61f7401887cf04a20a643e581db007203aa05dcb9901b1012e05d878d00960b5a075c76b05de28d205dc58105520d3c3e7404b8baa012c3e785e70ada07b40eb8375041a10dc3ee8ac905321f2a025c56d0baa07b40eb8375009a141c216859f0e2a063c2f3820d090610dc2fd87dd05a20504564836704862c240e186410c86192432286bf01761b2c32986170cf203ac0ec84e10442012c19b82b10621036614e85d501b105f62c085e30b9a1f3c00187e681b3064c06c87e715de14e40be41938fc2175406c858515de041404f878d0f96064c0e181408327016417a84f705561f3c082809f0f1a0ccc0c987dd032a26ec0ccc243028106561ba80ff0c82234c1cf856701c623b43ed419383b6050412181c3079d03662c0800305561f3a02cc5810faa01643e780030fce032e2e68b34814314cc2a482310b6101663ea80590a2e0cb4065405985321f2c2f182a90f1a0aac3a385170ae208f42b6858500b21f7405083870785032e2c0891f0b19013e41788850f06177402740c187aa23a201dc193033100ae02d802b05de0bc45c5402b80b600ec01580cb1046177406080db11b9032e02d803b091e032c48080d901b615942fd40d98aaa16440d283f0819717745c6805b8076032c02d883305de065202dc0cb007600ac24780270bb225e42aa8591118a113402d40cb8196009c17782a11469032e01d848f10661f9455585dd107500ae015803b871620a2015c02b05de0bc449b402b86ea00ac01d848f0bba08b42fd403b80560dd401d85dd018100ee015826b0bb225e42c880170196036401d42b58b26205a135c565032903260648800805700ac3e78a3d06422402015c0db005626d40bf402b81b6123c1ba836110ee18542ab8a7104ba097c480826b0b1200ac15a811902b10d861528ba684470c3415f8223122d0c8e1e8832306c10dae1e88361813a0b9e2a182e686b70dec210435586be03741f742e7847e0402126c3d107aa0fb211bc301050108ce1f8887704f107c61ea81f0842b03b414141978a0223ba080c3d1086a078a008c5d30022065c1f540ad87aa2a32040c101015a0204506400b84b215e42af81a9074203440a3800b04ea2bb20f3c1e7049e062c1b641c1892612640d4837707460f0c1f340ef847203ba0a0c1410381078e133827711d205dc20241c1838213d20ebc0c3025e08ba0e0c2150f66000c3e387c9046602fc3e38297038208543d981e30f1608cc3dc8105046e1ef400181d70f8e1ebc564808f0f7d08ce0e082150f66000c3e48105046e0dd41aa4215842a1f1a10fc2d10b39085615084f483a70dfc2c641c183821d140eb87c703a6145c228838f041b120c1e98a6283f7120c4d741d38f8e114415581d315dd075e0eb87c683c7000c1a787c881530d8c05441d78b9a178c3e481d380061eca0e0c7c30ace1ef20dec5950801065619081de830f0efc1ed83ea828315843e1413f88ca100204bc097111104a61ea83d10aee0eea091c19b032a021a077c24f03c60db2062c3eb07d20f0c22e40bd86ee0f0c1f04095875a150a01ac035061a0c0c17a85610aca0f9441787e104b61774173812914620572045c1fb049a07040de85e880bb0a7c4bb40358b7602f402e86e5082e15842b289870e02199413f8583006a1f8402f87a48113084410683b080bf0a8c3af405d8b76268a01ac1d303ae076c0e880350b7602f424c841707ea13dc28481f703e614140fc89870e021bfc37e88fb0cda195431b86c104660fe42b180ef0aca048c1fb836506d605d434285230cfe18642f4805f06b6025402e8477018a17dc044808b097d0176341864d00ba0eba04ac8db012a12e202ec47d00ba17bc0a0813f057e089c10a852080bf0f041d3805f0972061c1d580c50bdd05b6101821f049904ee1bf837506fa04ec2a28aee82770dfc0d48a6307c20f9c1e983d102d9004e45180130baa04ea009cb67123620ec57940098012004c066827107e20ddc1b0442585ee2842201c1a903e10cbe0da832e87ff06d44a141998332021a187c487107503d617b811f11aa03d2134c30f04d10f7e29e85b48563084407041b585620a9c0da43cf83fe285c57441b5836a0a5c3fb41b58b020cd441480030f7a222c152879f0eb206d444283cf10b60134584891b0c821b2c46984fd0b0a28ca1e7c33510520a943cf88850eb206d43de824303862a1c44082970fee26ec076865b0c8106d62c083351052000c44582a50f3e1ef40618333052e08bc3fb833f079e2a1c44083df05ea0bdc0da859710210f7e0c782430fea19d419b82d105c204845a384870ef90f3e2c083351052000c05f888a87770edc201419f847e099c5154197832e067c043438d8b8e08aa1c5c33505610e1e24c80ed0832076c548828286930f0c050c387071a02841dd4335910a0a8419a41b98aee06e219fc36307160dba046c599025a023210cc3db06ad05161ed812080ff0dec0cf8197079d00fe1e8823f04ce00fc0c58218805322a42b287e70ac6222c0f6810505e2036c1a881450bba0e8c15a818f00fe1f2445185870486141401488cf05aa)))) (q (q (ReplayFast.packedGroup 6 0x1ce4ac803d0a02076c37286cb0126036446989bf06160bd413d871905062c0c4e6811f0dd61b04376864b0cce00042918b19085e02542da8493010606340858073072a080c10086570115020e0ed830b0c9612fc1d3808300e60e441ca80e10cae1a6c315839b0a3e0f14092804d02da0b0a04ac1db0dca234c581811f11ed024e1a384e481070124049827c807b1b9446989bf05ea076c1418b03023e0004291803d0e9a0254076858f105623dc114403d8106036437288d3137e0bd40ed82830dd61b0400085230b1e172c11485b51156124c4ac80ed0aca060c3ee84bd08e600f2041c6e511a6076c581811f0aca1f9c47b82ed12361674041858681b31b9446989bf05ea076c1418b03023e000429180d901e603dc2b2837b12361f9c0f089b281ef2c0c49085b5077e0edc141805101da2d62079c2f50e9a025407689210b1e06e441540d98aca1b9446989bf03b62c0c06c8095053e1f9a06cc1db0dca234c4df82f51606047c0008523124216d41df817f053e179a053c2d50281025617b898e800300041d180a70aca158c2b08977017a057406a8094817b06d43ed40018002029c01bc56112ee0a7c4174001806e26fc05e842303b6140418182f70002139c368867d0ac20f940cc80d90b8e228a06cc5c1045605040ad89b6800300dc0ed850111de0a0c368864b000100de28086610c2623ba000c0bd0856105c1b486890c3a0c04053810501e6000401b82ff072e14040ed824913fe07fc342863b0b82108c0cb86d10cfa15842b281c902b622144478b6f0f0502f607b850101f1029e06c86e512b204442b180bd081e10c420f8561110a218444783a3014d03663658196817b076c28085630b0616e42b0897711de221436880bd035219944478155137e0f541f2830d03e2036445141118a0210bc07b80f98ac615842c18977110a17042dd882f11462f9c01e40f783b6140437286cb09c502f63688665042902e61cb869e812305cc3a6408592b21d8c4b882970e8d01461d1807f0eca05cc3a68051132e0c244d9407f80a20e8c3af8b6d077e01fc1f389590ec60dfc2b3875880ff2db41df858f0b3e0e8c29e85af0b0a2672028c3db16d9013e3e68b46801f076c0f684f703f2003c282805116aa0214451803507860244417807f009e0f6c0ae404f806a0dec1e18581027e02f41f5875f1616124c07686f70d62180c332804f063a2c3440b81550fc1024600780510a0a0214451803516aa16040f680f701720dc404840b9806a06a2048c00f00a2141404288a3006a2d540f6858101ee0ddc13d893d03ee02e44bb809106b102e601a83d3074602e2048c0b10b7a035406d875f136e107c04840f780362c2a05cc5bd065a08642ce82d102ba0ce433a866711f6088c40b82e912ed02160078b5500a214140fb84f703b6074409e81610aa605d41b280b9105e171c166807105ea05742498465077e167420b85c105a2021419c40b9848e174c15b4051801e076c0e880b90a0a13dc5aa875f111e0444221823f06da05d407b81a7049e095c36180f900a22eec04340b983a2076c007827b0172041428281950b0207b45aa882f111e00c4585803f086a0daa05cc00f0172141445741118a0a2d54133888e817307440ed800f0a0a13dc5aa888f047e0db42a9855b0bba26cc0af80838906158c0da400f825e020c00782a100b1003e007894a809f03b42098110801f020c0ed812f047a13dc1508059001e0e4c0e9400f825e020c0ed823d09ee2c84007812f07ba020c196819d03b608f40f984f703a20dbc0b185530ab6178c2c681d90ad2013c1f1821f0171076642e8507111d003e041812f03b6003a041c19d020a076c097823d0106009c001814f037a141c1a041bd9146000c417419d83b604bc041819d004e000c3b283a50515067609782a103b604bc2f182ab00b206ac167819c835715ac19a419d8ea6141c3af413f87860672097c94d0fca020c45480031066025e17685dd03be211a00fc24f0ab210d41a2801f0355020e0ed824703f213dc0e8812f0a0e020c432813d02c2154c0ba82671126025c3b185c70b6216bc0bc82f5037a04fc0768419031e286a04bc08303b604bc283886503a213dc0b08175027a093c2ac81d91112025c592838283b3159c09741bd84d220ca09fc3bf0c9d020e0f6827b03a2076c27b80830153091c2cf813d058a17340b08a870196154c18c80a90b6216bc1c28179027e15241a18231055e05541944083848e020c162412f89ee076c0e8827b03da22842e281bd045a07640978026845b221418c875f006220bc112c2a112c9076612381ed03ba020e041836e837b091c0f681d6825f091c16285cd025e0aec4428b07034b00c43af41958a1213dc430888f04ce05840ba4193849e089205cc127017223920bec0210e8503ae02c87e5085e0e8c20780590fca10bc20f87dd08521f6c21887d5014f06a41e883c3014e0f9a06cc1a9151a15dc1db83a111d20e041f340598fc2159c02c858100721f9c00187cf02fa0364154878d05561d1c02682990f960ccc20787db06fe10dc3ee849901da1c7c089818300561daa06cc0390fce160400187cf01b20aac3a340d9820a05f42c080390fce000c3e782990fc201641ba80d90fba01ec16b40d98b0200e43f380030f9e0a643e5805915920aa43c640598fc2) (ReplayFast.packedGroup 6 0xa8402c88c507ea0a64037803900662b242b3833506fe0834390408d86620892042c37d0072005c2c085190552009c001814f0b0a074a033c37d0072005c033406f80720142033c363069101560df818305c602d2027c0f1046d00e615580170b0206f415380218ad2016200bc01700420a9c01c40218ad6005c02a809b004e15b42e6802108a20a742c6833309ee03fc02780df0ffa218403383e5023e0214330861303b62752033c0210b9a005c22883330ada163402780df053a1ff40ed805510c203fc27b806f0136165c04689bf00ce0216042888e80cf1984309836700ce2a04273408d8042173400b8451066615b42c6804f01be0a743fe81db00aa218407f84f700de026c01382f515f216c42498523010a223c20a836709ce1b3c31b8142810b11440f5815c809f005c15380f2804317341974017802e0f9404782e9007225c404d8027002e0f9402780850b9a015404c820d086e0f4c04782e900720b440a0858f00de15b42c0818f069e075c0e38021011a0c7c13081ad01ae16ca046c08d016a231204cc09b002a009a047c09b004e021408b84830029013e175838d0062013a042c09b012a173407080f2802f026c01385cd011e021400b8031009b032c05e4017811e013414b8016809b01542e6829b0ada075c07f858f07a210dc204820d051203ec0a44017811e0a6c04d80270b0202140be803900aa01bc462842d0136009c0a082430b9a15b40eb8055118a140c0df804d040a192c2b4888f06ce163c04c82f5002e16ca04cc141118a15a4281804d111e0d9c083408f8572163c02a809b004e15b42e6859f0b02027c047836f013200e4050816101860b340bc81d702ea079419440a1814200844b840a18ad200cc43040998b3e173404f808f00aa01bc04d80270b020a940a080bf06a205f4121808d031223643f887490ffa1fb43fc8503085a01340e18b090e3a01141e7864905f20754313809914be0ed204fc06f0136009c2e6858101b20bdc050809f054a05040da82d5006205f445680a48143163c02a806f0136009c2e6828b00e2102c2538014813f00e404d80ca80ab026c013856d0b9a16040db80550796086c2c7809f0362028401c82af069e2542050c0a1036e086c04d8055079617342b680270b1e027c0d880d900de005417a851712b60e142c082a5028206d4187817d058a0b5401880a595c6235a050c21b00aa0f2c04d80270ada17341f28ae7026e027e2d885b3002a14cc254808680ab050402a85cd0ada145c2c780a1010e256c22c81b70b9a163c0bc809b004e15b42c08095002a12a42d982f5064e0364307802102fa1d642b5809e80ab145c0db806f0136009c2e68b6b08b201542c7801501520a14182838903d202940d1830f12c902a604d80270b9a01bc2b68b6b0882116400a851700ee05042c781b7012a015403c858104a614fc0be80bb0b5e11b4075822f01ea053406380a881eb163c53b8313042606ca075c2f508b20c14307838901b2092c1438a7680ab2dac02a8459036e026c04a80c70136173415780e18ace06d2063c29701e501be063809b004e01bc01c80e103da03ac15780f701fe03d417a831f07ca03e427b8109012a1d7c4308129009a223c1b3841d0282041e16981bf0486081432086430c8a19c4458867907720cdc08383fa821301bc07940f98b9a2414037809b01d600e41bf80ca81ef03840f685cd01860b0419f822e81eb163c2e6856d01d6026c01385b3077e005206bc0d7028d03ae2c783a90b9a15b407583bf0b5e14cc09183db07d103ae03780390ad20572070c09b004e1604010856d0b9a167c07080eb055a0ea45778b3901ee03d42d7817b0a66048a07bc5410b5e03d61df884e81d717342cf87590e860dfc28c8aee81c30f7404d856706f2025206fc5190f49032e2b4809480df17342b682a70136009c2c78051006206d41bf80d100de09bc0af409b8b1e026a063c59f06c6032a04dc0c70136173412a856d151e054c07081088137038404d80c705521e6204dc09b018f06dc19a82a10ad600e204dc0df02c2038414c87f103b6148c04d80c7042e21743688665055608543a940df8ada17342d8831b01be0a8407a4033911e00cc3af40e181d615a404d82a905560a642b483750686037c07b80e10f4903de2e681dd02c212ac1b740c78556031a07ac0390ad2026a063c0c7013503ce2b48038818f09ec06380ef8ace0cd204dc09b01d70a8401c409b85521e9404d82ab059a0a640708861036e06aa070c7fd0ebe2b2444780c71295026e04d82a90f49026e08682ab0b9a07b40708161013606440ae40e1862e1ff40f6831507ca0bd44df865d11620a8401c80e10282071c16c826c81c307b413d856d0b9a167c586875f011e223c0eb8ac912fe218204dc1dd06560dba00bc4930135005600b801481b31fac3fb80310e91025604188848127120c0064015802a0034045408d8eee0cf43a0408b80321bba037c3bf00dd020e0d2882e80e7121c046405d88720f4454688e3164e08ea02bc23f069a099c02b823901de24fc10540298052158441780f5028100a628080290ac2158c2b2858300ba01cc3af8885085e0d2c176835b10c101ce0758746807b0bb44bb403786aa1b0a014c6e50052234c08f8036805303640ed86e511a62c0c0398765085e00f43c485810051)) (q (ReplayFast.packedGroup 6 0x91c010408d8b2a0082044c5770041021e2bc8020810b10d4479405185b60142041cb95041101fe03b852880fb10c44e8402f800600ba03dc01303bd01e6009864e80ef16f40014049809220a203ac013114101ce2b28013129901c6009886480df004c39d4069911e1ff440b83d10afe2d0202ec0130ec5015e00988508093012401180210b8e0ffa029c5c1000101260098888807f10bc02481bb04f202c456a8a29007d01260a88205009200fa016c43507a2062c021826704ee124c07184bf02260ef4516402b876e0082014c44f00ad003e014800f000100a619682d105c20b5416e8033102e1f84015825b0106033c029400f8486003c40b82b5005200b4280824712ee05842e385af02aa11940ae40298486003c40b85c104f615943f080290dda19f419c815b127a01740194029902e096c17482b50b8207b40f785630b062184442840f082e10bc447875f07a2262c05b80d503ea120c13c81cf11a206bc09a400f8b8200a443d82f70cea19e446986e7050209fc0f7856301c6003c43088850b06105c01c888e80bb167c17585810b8e2cfc4a0402b910a036c168802b05aa205c12d805380e60572025c159006500fe05c83c4805b00fc0168013108d007e00f8040805b00b401f8013106622842ee81df05da012a028c22704420194044403f800200b4282882f0a12218428081ed12ee158c442829100421ff401f8035089e0354173888e806f079c1e88435051a00da01fc7fd006a223c21a83228077121c019402d8042000c28485010a0a00b401d886112ee008400ac259065a005400181ed000207041a983d30b22120c13182710032113c4da895906be063c3e181cf04f20b441748052807700b401080030a0a1ff401a8000805b008400185050a0214242de832d005a00ec0078051047e005443083d1086a010c01f81e30926067c120881706d6099402e40519766000a016c021000614144478021000614042828509065a08d4010801510c20f440008435068a010c0f38101051a03f41b981fb005a087201dc02117c6000a005c1050eea290c217840f08050006000800b0b220e8c1ed89b3002600ec4b5404b8ad2016201dc3a300160f6c2c88001136625da000c0130002008403789770002004c010806f0076012c1d1800b07b616442ce830f00660554000805080a716f45c2867511f6214c1f2405185a20084009806f00a620bc40b85bd05fa20f433a866711f60afc07288528097002c1ed800100960142029c02100261584037404b8042004c037804b00a603544984053807601ba025c3ad0077158400a401b82d202ac1268102802b20bc00d8884802313e428087a48017004c00540018746004c2c78001002a26cc00883bf12ee193a008c01500020e8c00880a307bd005600981a907b602140a24001802a00042c783a30026193c1df83f3108d00562b080010b1e0e8c0ae83bf07e601f44424001802600041df800b963a193a000c58f0746004c00083c7002a002c1d6807d00f500562bc804a801b00540bf400b80262e9c2c783a300e200041e180ff079a005403a8001002a0e8c2c783cd0792004c062867307a614f42da817105660026068883b001100062c783a3001616cc2da854f0a6601340008087001a0f5c091816708e20052006c3a300260fac0c381a90c9e158c09040018b1e002c1d185b30b6a0134291857900e2004c01d83eb030e0ecc327800d0e420054000884f04a601a4029403b80ee163c00583a30b6616d402685330af2153c00983d70076048c5a3807f002a00c4074807b0566002617480090265002e005804d80262e9a005c08d0746004c005803100a2066c0c38084801702341d1800b075a066c0a283ea8017023403c858f074601c40098015030e00ec005804d01a20b1c339400b8b1e22ec03d80d106ee0f4c00582f2811b163c1d1801300fa01ec06881a9075a0fac0b581a1029600ac3398014810b158c327407d80262e6a03dc3ff1111016602c87e480df000c419406b81b600ca033c95d00a9016e178803280ab004c3d4404785c2050200cc0d5019a037400c839880730f441a24033802616b2013c0e70166043a010c01313f5005e33e8655066e0914113822105f60be41ca806504220eba009c5810042009c001801700261eac15282e500b1004e00b85810042009c00180130f1200cc01c8765031e015402c82df008e219c05a81c50379011e01c8021002e160401380030b0a011c0a74055802e16040108027000600cc01c8765031e053c2c28141052e090c40185d5008e01bc0de8867112a070c21680ed0e39004e0108027002e160400180128043089401083dd065a160402d40218542016401c806b12e2019c11285e300420b3c02a82a100b200e414c806f0066142c0768a09024d015614c82a1116e0162010c03900ce0a8402c803300421d7c4308055028101ae150806b00b10086150802080df2a1c03d40678552023a019c14106fa00e400b85810066009c001814f0b0a04ec4bf88668067021404680330a2e019c057811480670a8402c88c500660a641be803900de1ff43fc807b01dd01be04c8033011a02141508059038e01bc1be8039002e076c03e864111a6026c5578895064a0d7204dc2a101fe0a6401c839d12c90266042808f854225f402c4033810a0a8402c897d011a) (q (ReplayFast.packedGroup 6 0x5040008005001a0b840c481ed0026026402e80b90192012403d802f05d20fd420c80ed07ca27cc17b89ed0cc6189c0898a75003a02c4069806d06ea009405a400d814e0a8c00240098ac2001a002c0070ac20154003856100220004003820700e600c40c780590092015c03780990012004c002800709fa01ec17483e502820b840e1824300f2118413a800f0165001648d8207031e01cc018804900b2002404c814100f60ba41f282e10386090c0378057000a003417a8045066e01c433b8679003e194c31180791126089c11084610832018c0328211041e009a008c0070ac2026402e806f00ae0134000800b0312029c00381410386004414a807b05d20f9415382e1048620044a486750cee234c3298b25016e01e4449824508c2013c0284011800e159c024400f802e1b22005c0070ac2029c004c91b0132002c004400d811e008a005c03b00f1002602d859c800f001c4bb8074800f001c01e882e800f01d45d28009111e00a4016875f030200545f3805302820b8400387fd084a205c04c8154800f0a4c0034009802a002404f815c801300540448009005200b43af818117ce014c0a082e10016280448d800d0b061bb433e80990175003648d84ff0019002e00a808907a20024014802d0ebe06040028053028202c400c800b086a246c2af824f01fe13fc4e5840c801702241e8818100a60b8420380e3021e188c33c833b05ea246c04c80a28013001c016875f002a2f9c207800b083e10bc447809d017e00ac05683810526006c1fe4007805200b43af8181002a2f9c029814105c20cb43d28243001e2e1404386790dce0d2c4308021111e0f4421a808d000e02f40088157119e027c339842f010a05bc4b38008804300b43af87a500a600a40c0814105c22e1433c86e70696188c33a86710cce0054196800f010e2f9c424841f0b06297c008891b01360264050815500420bd440b8493057a083c041402d82820cb415180330f49003604c800c80530cb40168029006a016c13c4035865a00d404a8273002a246c50580990b3900d6151832d02821e9400988a100670a54007402d82820cb412c802d0f4a003c03a402d800a017a014c03300d60252013c02707b1003604d8020800b029c002810504ba097c045832d0062024c0244005801a029c0028098804b004c2088000801b0414053825d04be022c196803100920064395835f0aba2c9c12d85570b3a001402d80250aba155c00980010822003404f8659015e19ca012c5570aa2028c00680130002027c20840238136028200ac00312ee0016001832d002a00a40128005001600b2002c02300d6016c505832d000a096c01a8232800b000c00088b5004601ac02d8a0b065a0f9400280a5005b024402d802314160cb4016803587a60d5a016c06b07e20fb45ed811900950016011800300ee19d433c88fb0dce261c2c181ef0ac213dc27f87a5111e08fc14983d10ffa00142ad8232804b00a40128077028200b433a88fb0cce01dc1708023065a0f942d582bf092604743398356804b005401480350282096c2c98023000601dc01686750cf223ec373802501ba035406681730016160c27f8561032600044c38041111d00b608d8000804b000c174825b04f20cb42b087a5005a0734012813106ad00d601480150046000c03b8b550282127c33c86230dce15842c188610856106c01b81a9049a223a014c01500060c0c0148bc9006a01dc001829502e6002c0c0814105c225745aa89f8806f000c06a807d02e500d617e82f50046000c01a8a7300b601ac12c8279052a282c2c982cb059202a40d7823314da153c1e88081051d00d617a832d0fd20b2c055835680530c0c00182931791005600a8293002a000c2b080290002000c01187fd006a223c01c82a30ffa0c0c0018173085e00dc02388e08073282c0358a00806f0c0c00180770cea19e446988fb0dce13742c140298002008c001829300c21ff401a888f086a00a401c402d84ba072c13c40158006158402180c102e6008c3d280370dda1bac33e86030d82000400a802d111e10d41e8835500ce0ad401f406785fa029201fc7a502e601dc501803f033229ea01fc81700460bd418182c9030a01a2016c7a5006e1b9447d8003018205cc37686030dd61b040008015002201fc217818f0c9619f439a802300ee070401a84bf074e1ff412c8141048629ec183803e802b000c217818f004601dc0168015111d00de00087a5018205cc001802300ee10bc2c18011002a223c21a8037007100560018035002a1ff2021c0c102e6000c03b82e90282016c0338181176219d433c88fb0dce158440b800100ee214c24982fd0046000c21789870b06223c00880428183008c22780d50a860d4a01fc18f085e233c168803e80fb02c4035818100f9003e3fe800f105d02fe0158089018102f612c8a2081772dc405140b9802601740188832811b02340ae40a780262ef201ec5dd014e00f453f80a700e62c7405c403d814e01cc01e80b98bba0164176807a816b004c54540b382ca26d2053c0131281029605388e0813b0f441ea8089005602140fe403987a200e4021809d02ee150c05240af827204ca019c0cf006502ae0968032815304ac01940a58b3e1012010c5af0041028e2d98020814316c4010409f894e008204dc161004102662e38020811f) (ReplayFast.packedGroup 1 0x120004001803d040d000600385610002029c00980968003013400480a70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2197784 : (runProg 6 (evenMask 217) (s2197784,get4 s2197784 0) p2197784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h92 h118 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2197784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4047,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z994 u28 28),Z2201,Z3338⟩,⟨⟨(R u71 Z330 71),Z4132,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u126 Z2358 126),Z3632⟩,⟨Z541,Z1559,Z2656,Z3886⟩,⟨Z770,Z1845,Z3052,Z3973⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1098 u54 54),Z2234,Z3433⟩,⟨⟨(R u71 Z366 71),(R Z4155 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1433 92),Z2409,Z3707⟩,⟨Z605,Z1594,(R (R (R Z2722 u49 49) u54 54) u61 61),Z3909⟩,⟨Z805,(R u101 Z1898 101),Z3219,Z3991⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,Z1187,Z2257,Z3508⟩,⟨Z456,(R Z1471 u61 61),Z2461,Z3762⟩,⟨Z664,(R Z1632 u28 28),(R u120 Z2891 120),Z3939⟩,⟨Z876,Z2026,Z3283,(R Z4010 u86 86)⟩⟩,⟨⟨⟨Z261,(R Z4108 u114 114),Z261,Z261⟩,(R u121 Z1274 121),Z2276,Z3577⟩,⟨Z488,Z1514,(R (R Z2615 u49 49) u59 59),Z3830⟩,⟨(R u7 Z720 7),(R (R Z1761 u102 102) u114 114),(R u58 (R u57 Z2948 57) 58),Z3955⟩,⟨Z940,(R Z2139 u41 41),(R u120 Z3307 120),(R Z4028 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,Z2220,Z3359⟩,⟨⟨(R u7 Z336 7),Z4137,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u92 Z1370 92),(R u126 Z2367 126),Z3651⟩,⟨Z548,Z1564,Z2667,Z3897⟩,⟨Z774,Z1867,(R u92 Z3097 92),Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1135 7),Z2239,Z3439⟩,⟨⟨(R u1 Z398 1),Z4166,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1438 92),Z2424,Z3716⟩,⟨Z629,Z1600,Z2824,Z3919⟩,⟨Z811,(R u37 Z1909 37),(R (R Z3233 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z158,(R Z4091 u114 114),Z158,Z158⟩,Z1199,Z2261,Z3514⟩,⟨Z472,Z1495,Z2482,Z3783⟩,⟨Z678,(R u101 (R u65 Z1692 65) 101),(R u120 Z2910 120),Z3943⟩,⟨Z889,(R u120 Z2054 120),(R u126 Z3293 126),(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z4114,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z1282,(R u101 Z2310 101),Z3591⟩,⟨Z499,(R u126 Z1533 126),Z2623,Z3861⟩,⟨(R u71 Z736 71),Z1787,(R u58 (R u57 Z2955 57) 58),(R Z3961 u86 86)⟩,⟨Z964,Z2161,Z3319,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z2224,Z3386⟩,⟨⟨(R u7 Z341 7),Z4142,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1421 92),(R Z2377 u102 102),Z3658⟩,⟨(R Z570 u28 28),Z1579,Z2681,(R Z3901 u86 86)⟩,⟨Z778,(R u37 Z1873 37),(R u126 (R u121 Z3137 121) 126),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),Z2243,Z3449⟩,⟨Z440,(R u92 Z1442 92),Z2433,Z3724⟩,⟨Z644,Z1615,(R u120 Z2839 120),Z3925⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),Z3259,(R Z4001 u86 86)⟩⟩,⟨⟨⟨Z182,Z4097,Z182,Z182⟩,(R u120 Z1217 120),Z2265,Z3527⟩,⟨Z479,Z1500,Z2486,Z3792⟩,⟨Z700,Z1712,(R u121 Z2938 121),Z3947⟩,⟨Z917,(R u121 Z2093 121),(R u120 Z3298 120),Z4020⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4120 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1320,Z2325,Z3610⟩,⟨Z512,(R u126 Z1545 126),Z2643,Z3868⟩,⟨(R u71 Z745 71),Z1814,(R u121 Z3028 121),Z3965⟩,⟨Z973,(R Z2168 u122 122),Z3327,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1060,Z2230,Z3413⟩,⟨⟨Z360,Z4148,Z360,Z360⟩,(R u92 Z1427 92),Z2388,Z3670⟩,⟨(R u92 Z591 92),Z1588,(R u120 Z2691 120),Z3905⟩,⟨Z799,(R u37 Z1883 37),(R u121 Z3150 121),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),Z2253,Z3467⟩,⟨Z452,Z1447,Z2456,Z3758⟩,⟨Z652,(R Z1628 u28 28),(R u120 (R u118 Z2886 118) 120),Z3930⟩,⟨Z859,(R u101 (R u71 Z1999 71) 101),Z3264,(R Z4005 u86 86)⟩⟩,⟨⟨⟨Z188,Z4104,Z188,Z188⟩,(R u121 Z1265 121),Z2269,Z3564⟩,⟨Z484,Z1505,(R (R Z2564 u49 49) u54 54),Z3822⟩,⟨Z704,Z1728,(R u121 Z2942 121),Z3951⟩,⟨Z924,(R u121 Z2106 121),(R u126 Z3303 126),Z4024⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4126,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1339 u122 122),Z2340,Z3616⟩,⟨Z526,Z1555,Z2649,Z3882⟩,⟨(R u71 Z751 71),Z1831,(R u121 Z3038 121),Z3969⟩,⟨Z980,(R (R Z2193 u41 41) u59 59),Z3331,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4049,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z995 u28 28),Z2217,Z3339⟩,⟨⟨(R u71 Z331 71),Z4133,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u126 Z2361 126),Z3633⟩,⟨Z544,Z1560,Z2657,Z3889⟩,⟨Z771,Z1846,(R (R Z3077 u28 28) u59 59),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4067,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1100 u54 54),Z2235,Z3434⟩,⟨⟨(R u71 Z369 71),(R Z4157 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1434 92),Z2411,Z3708⟩,⟨Z609,Z1595,Z2806,Z3910⟩,⟨Z807,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3221,Z3992⟩⟩,⟨⟨⟨Z155,Z4088,Z155,Z155⟩,Z1193,Z2258,Z3509⟩,⟨Z458,(R (R Z1472 u25 25) u61 61),Z2472,Z3763⟩,⟨Z671,(R u92 Z1637 92),(R u120 (R u118 Z2896 118) 120),Z3940⟩,⟨Z877,Z2029,(R (R Z3285 u56 56) u62 62),(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨Z264,Z4109,Z264,Z264⟩,(R u121 Z1276 121),(R u37 Z2291 37),Z3578⟩,⟨Z493,Z1517,(R (R Z2616 u49 49) u59 59),Z3854⟩,⟨(R u7 Z723 7),(R (R Z1763 u102 102) u114 114),(R u58 (R u57 Z2949 57) 58),Z3957⟩,⟨Z947,Z2144,(R u120 Z3308 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2221,Z3382⟩,⟨⟨(R u7 Z338 7),Z4139,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1372 92),Z2368,Z3652⟩,⟨Z551,Z1565,(R Z2668 u56 56),Z3898⟩,⟨Z775,Z1868,(R u92 Z3098 92),(R Z3980 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),Z2240,Z3443⟩,⟨(R u65 Z415 65),(R u92 Z1439 92),Z2427,Z3719⟩,⟨Z631,Z1603,(R Z2829 u56 56),Z3920⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),(R (R Z3234 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨Z159,(R Z4092 u114 114),Z159,Z159⟩,(R Z1205 u56 56),Z2262,Z3515⟩,⟨Z473,Z1496,Z2483,Z3784⟩,⟨Z681,(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),Z3944⟩,⟨Z892,(R u120 Z2056 120),(R u126 Z3294 126),Z4017⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4115,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1288,(R u101 Z2311 101),Z3593⟩,⟨Z500,(R u126 Z1536 126),Z2636,Z3863⟩,⟨(R u71 Z739 71),Z1788,(R u58 (R u57 Z2956 57) 58),Z3962⟩,⟨Z966,(R Z2164 u122 122),Z3321,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,Z2227,Z3388⟩,⟨⟨(R u7 Z342 7),Z4144,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u92 Z1422 92),Z2382,Z3660⟩,⟨(R Z571 u28 28),Z1580,Z2682,(R Z3902 u86 86)⟩,⟨Z788,(R u37 Z1874 37),(R u126 (R u121 Z3138 121) 126),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1167 71),Z2250,Z3452⟩,⟨Z441,(R u92 Z1443 92),Z2434,Z3743⟩,⟨(R Z646 u69 69),Z1616,(R u120 Z2841 120),Z3926⟩,⟨(R u65 Z851 65),(R u37 (R u7 Z1974 7) 37),Z3260,(R Z4002 u86 86)⟩⟩,⟨⟨⟨Z184,Z4098,Z184,Z184⟩,(R u120 Z1227 120),Z2266,Z3528⟩,⟨Z481,Z1501,Z2487,Z3794⟩,⟨Z701,Z1724,(R u121 Z2939 121),Z3948⟩,⟨Z919,(R u121 Z2096 121),(R u120 Z3299 120),Z4021⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4121 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1325 92),Z2329,Z3613⟩,⟨Z515,(R Z1547 u86 86),Z2644,Z3875⟩,⟨(R u71 Z746 71),Z1817,(R u121 Z3029 121),Z3966⟩,⟨Z974,(R Z2169 u122 122),Z3328,Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,Z4062,Z35,Z35⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2231,Z3424⟩,⟨⟨(R u71 Z361 71),Z4150,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u92 Z1429 92),Z2389,Z3689⟩,⟨Z594,Z1589,(R u120 Z2692 120),Z3906⟩,⟨Z802,(R u37 Z1885 37),(R u126 Z3200 126),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),Z2254,Z3489⟩,⟨Z453,(R Z1468 u25 25),Z2457,Z3759⟩,⟨Z656,(R Z1629 u28 28),(R u120 (R u118 Z2887 118) 120),Z3933⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3270,(R Z4007 u86 86)⟩⟩,⟨⟨⟨Z247,Z4105,Z247,Z247⟩,(R u121 Z1268 121),Z2271,Z3572⟩,⟨Z485,Z1508,Z2594,Z3823⟩,⟨Z705,Z1733,(R u121 Z2943 121),Z3952⟩,⟨Z926,Z2112,(R u126 (R u120 Z3304 120) 126),Z4025⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4127,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1341,Z2342,Z3618⟩,⟨Z535,Z1556,Z2650,Z3883⟩,⟨Z758,Z1839,(R u121 Z3039 121),Z3970⟩,⟨Z982,(R (R Z2194 u41 41) u59 59),Z3333,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z996 u28 28),Z2218,Z3341⟩,⟨⟨(R u71 Z332 71),(R Z4134 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1366 u28 28) u59 59),Z2362,Z3644⟩,⟨Z546,Z1562,Z2662,Z3895⟩,⟨Z772,Z1849,(R u92 Z3087 92),Z3975⟩⟩,⟨⟨⟨Z61,Z4068,Z61,Z61⟩,(R Z1101 u54 54),Z2236,Z3436⟩,⟨⟨Z386,Z4159,Z386,Z386⟩,(R u92 Z1435 92),Z2414,Z3710⟩,⟨(R Z621 u5 5),Z1597,Z2817,Z3914⟩,⟨Z809,(R u37 Z1906 37),Z3231,(R Z3993 u114 114)⟩⟩,⟨⟨⟨Z156,Z4089,Z156,Z156⟩,Z1194,Z2259,Z3510⟩,⟨Z463,(R (R Z1473 u25 25) u61 61),Z2474,Z3764⟩,⟨Z673,(R u37 (R u1 Z1666 1) 37),(R u120 (R u118 Z2897 118) 120),(R Z3941 u86 86)⟩,⟨Z879,(R Z2034 u56 56),(R u126 Z3291 126),(R Z4012 u86 86)⟩⟩,⟨⟨⟨Z267,Z4111,Z267,Z267⟩,(R u121 Z1279 121),(R u101 Z2304 101),Z3579⟩,⟨Z496,(R Z1525 u62 62),(R (R Z2618 u49 49) u59 59),Z3858⟩,⟨Z728,Z1765,(R u58 (R u57 Z2950 57) 58),Z3959⟩,⟨Z950,Z2154,Z3309,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,Z2222,Z3384⟩,⟨⟨(R u7 Z339 7),Z4140,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1373 92),(R u126 Z2371 126),Z3654⟩,⟨Z555,Z1566,(R u120 Z2678 120),Z3899⟩,⟨Z776,Z1869,(R Z3099 u122 122),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1145 7),Z2241,Z3445⟩,⟨(R u65 Z424 65),(R u92 Z1440 92),Z2430,Z3721⟩,⟨Z635,Z1606,(R Z2830 u56 56),Z3922⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),(R Z3236 u59 59),(R Z3999 u86 86)⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,(R Z1206 u56 56),Z2263,Z3519⟩,⟨Z476,Z1498,Z2484,Z3789⟩,⟨Z684,(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),Z3945⟩,⟨Z904,(R u120 Z2057 120),(R u120 Z3295 120),Z4018⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z2313 101),Z3596⟩,⟨Z503,(R u126 Z1539 126),Z2641,Z3864⟩,⟨(R u71 Z740 71),Z1799,(R u121 Z3026 121),Z3963⟩,⟨Z970,(R Z2166 u122 122),Z3322,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1044 u5 5),Z2228,Z3390⟩,⟨⟨(R u7 Z343 7),Z4146,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1423 92),Z2383,Z3663⟩,⟨(R Z572 u28 28),Z1583,Z2683,Z3903⟩,⟨Z791,(R u37 Z1879 37),(R u121 Z3143 121),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),Z2251,Z3454⟩,⟨Z444,(R u92 Z1445 92),Z2435,Z3753⟩,⟨(R Z647 u69 69),Z1626,Z2850,(R Z3927 u114 114)⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1988 71) 101),Z3261,(R Z4003 u86 86)⟩⟩,⟨⟨⟨Z186,Z4102,Z186,Z186⟩,(R u120 Z1228 120),Z2267,Z3534⟩,⟨Z482,Z1502,(R u121 Z2529 121),Z3806⟩,⟨Z702,Z1726,(R u121 Z2940 121),Z3949⟩,⟨Z921,(R u121 Z2100 121),(R u126 (R u120 Z3301 120) 126),Z4022⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4122,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 Z1326 92),Z2330,Z3614⟩,⟨Z519,Z1553,Z2645,Z3880⟩,⟨(R u71 Z748 71),Z1818,(R u121 Z3036 121),Z3967⟩,⟨Z976,Z2170,Z3329,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1079,Z2232,Z3430⟩,⟨⟨(R u71 Z362 71),Z4152,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 Z1430 92),Z2392,Z3690⟩,⟨Z599,Z1591,Z2693,Z3907⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),(R u126 (R Z3207 u122 122) 126),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4085,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2255,Z3500⟩,⟨Z454,(R (R Z1469 u25 25) u61 61),Z2458,Z3760⟩,⟨Z657,Z1630,(R u120 (R u118 Z2888 118) 120),Z3934⟩,⟨Z865,Z2011,Z3271,(R Z4008 u86 86)⟩⟩,⟨⟨⟨Z258,Z4106,Z258,Z258⟩,(R u121 Z1270 121),Z2273,Z3574⟩,⟨Z486,Z1511,Z2601,Z3824⟩,⟨(R u7 Z707 7),Z1735,(R u121 Z2944 121),Z3953⟩,⟨Z932,Z2117,(R u126 (R u120 Z3305 120) 126),Z4026⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1358,(R Z2354 u62 62),Z3619⟩,⟨Z538,Z1557,Z2651,Z3884⟩,⟨Z768,Z1842,(R u121 Z3040 121),Z3971⟩,⟨(R Z991 u28 28),(R Z2195 u59 59),Z3334,(R Z4044 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1013 92),Z2219,Z3351⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4135,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1368 92),(R u126 Z2365 126),Z3645⟩,⟨Z547,Z1563,Z2663,Z3896⟩,⟨Z773,Z1865,(R u92 Z3088 92),Z3977⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u54 54),Z2238,Z3437⟩,⟨⟨(R u1 Z392 1),Z4161,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1436 92),Z2420,Z3715⟩,⟨Z628,Z1598,Z2821,Z3916⟩,⟨Z810,(R u37 Z1907 37),(R (R Z3232 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨Z157,Z4090,Z157,Z157⟩,Z1196,Z2260,Z3512⟩,⟨Z470,Z1476,Z2479,Z3776⟩,⟨Z675,(R u37 (R u1 Z1672 1) 37),(R u120 (R u118 Z2900 118) 120),Z3942⟩,⟨Z882,(R Z2035 u56 56),(R u126 (R u120 Z3292 120) 126),(R Z4014 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z4113,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,(R u121 Z1280 121),(R u101 Z2307 101),Z3589⟩,⟨Z497,(R u126 Z1530 126),(R Z2619 u59 59),Z3860⟩,⟨(R u71 Z733 71),Z1773,(R u58 (R u57 Z2954 57) 58),Z3960⟩,⟨Z958,Z2156,Z3317,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z2223,Z3385⟩,⟨⟨(R u7 Z340 7),(R Z4141 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1393,(R u126 Z2374 126),Z3656⟩,⟨(R Z569 u28 28),Z1569,(R u120 Z2679 120),Z3900⟩,⟨Z777,Z1870,(R u126 (R u121 Z3132 121) 126),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4073 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),Z2242,Z3446⟩,⟨Z436,(R u92 Z1441 92),Z2432,Z3722⟩,⟨Z638,Z1610,(R u120 Z2837 120),Z3924⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1971 7) 37),Z3258,(R Z4000 u86 86)⟩⟩,⟨⟨⟨Z164,Z4094,Z164,Z164⟩,(R u120 Z1215 120),Z2264,Z3524⟩,⟨Z478,Z1499,Z2485,Z3791⟩,⟨Z690,(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),Z3946⟩,⟨(R (R Z913 u86 86) u114 114),(R Z2059 u102 102),Z3296,Z4019⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4118,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 Z1315 92),(R u101 Z2317 101),Z3602⟩,⟨Z509,(R u126 Z1542 126),Z2642,Z3866⟩,⟨(R u71 Z742 71),Z1813,(R u121 Z3027 121),Z3964⟩,⟨Z971,(R Z2167 u122 122),Z3323,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4059 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1046 u5 5),Z2229,Z3397⟩,⟨⟨(R u7 Z344 7),(R Z4147 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1424 92),Z2385,Z3665⟩,⟨Z573,Z1586,(R u120 Z2690 120),Z3904⟩,⟨Z794,(R u37 Z1880 37),(R u121 Z3144 121),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),Z2252,Z3465⟩,⟨Z451,(R u92 Z1446 92),Z2436,Z3756⟩,⟨(R Z651 u69 69),(R Z1627 u28 28),(R Z2858 u117 117),(R Z3928 u114 114)⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1997 71) 101),Z3262,(R Z4004 u86 86)⟩⟩,⟨⟨⟨Z187,Z4103,Z187,Z187⟩,(R Z1229 u86 86),Z2268,Z3550⟩,⟨Z483,Z1503,(R (R Z2537 u114 114) u117 117),Z3820⟩,⟨Z703,Z1727,(R u121 Z2941 121),Z3950⟩,⟨Z922,(R u121 Z2102 121),(R u126 Z3302 126),Z4023⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1331,Z2333,Z3615⟩,⟨Z523,Z1554,Z2647,Z3881⟩,⟨(R u71 Z749 71),Z1830,(R u121 Z3037 121),Z3968⟩,⟨Z977,(R (R Z2191 u41 41) u59 59),Z3330,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4065,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1087,Z2233,Z3432⟩,⟨⟨(R u71 Z365 71),(R Z4153 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1432 92),Z2408,Z3696⟩,⟨Z602,Z1592,(R u37 Z2716 37),Z3908⟩,⟨Z804,(R u101 Z1895 101),Z3211,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,Z2256,Z3506⟩,⟨Z455,(R (R Z1470 u25 25) u61 61),Z2460,Z3761⟩,⟨Z659,(R Z1631 u28 28),(R u120 (R u118 Z2889 118) 120),Z3938⟩,⟨Z875,Z2022,Z3274,(R Z4009 u86 86)⟩⟩,⟨⟨⟨Z260,Z4107,Z260,Z260⟩,(R u121 Z1271 121),Z2274,Z3575⟩,⟨Z487,Z1512,Z2613,Z3825⟩,⟨(R u7 Z716 7),Z1753,(R (R u121 Z2945 121) u122 122),(R Z3954 u114 114)⟩,⟨Z935,(R u58 Z2136 58),(R u126 Z3306 126),Z4027⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2356,Z3620⟩,⟨Z540,Z1558,Z2655,Z3885⟩,⟨Z769,Z1843,(R u121 Z3041 121),Z3972⟩,⟨(R Z992 u28 28),(R (R Z2196 u41 41) u59 59),Z3335,Z4045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2197784 ok2197784)
