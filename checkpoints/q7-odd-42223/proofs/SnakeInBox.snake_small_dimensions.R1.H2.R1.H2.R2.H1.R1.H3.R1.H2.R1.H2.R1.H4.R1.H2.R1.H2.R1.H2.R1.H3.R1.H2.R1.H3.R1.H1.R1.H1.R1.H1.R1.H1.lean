import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2478404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2105473) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 1376296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 137451705688218) (lf 14832853149)) (node (node (lf 918828892453707908) (lf 3391773) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100617059377319) (lf 2031736) (lf 100617059377319) (lf 100617059377319)) (lf 141300197695649) (lf 108203214782563847118798918)) (node (node (lf 117108257235077) (lf 3424585) (lf 117108257235077) (lf 117108257235077)) (lf 33538124849165) (lf 1925339) (lf 59930565189677)) (node (node (lf 120409073901723) (lf 3244399) (lf 120409073901723) (lf 120409073901723)) (lf 1343636) (lf 972894631594852500) (lf 17114783975))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 116560447045686) (lf 2886000675) (lf 2886000675)) (lf 35738356211759) (lf 139652943790238)) (node (node (lf 5436088337) (lf 3375401) (lf 5436088337) (lf 5436088337)) (lf 26940786647049) (lf 11953940565911115702276) (lf 9076870067985174806694)) (node (node (lf 10256632915856673923090) (lf 3391829) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1062946280693907596) (lf 15906480325) (lf 1648378493627318318)) (node (node (lf 85837127663781805736230924) (lf 3506553) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1107989974287310998) (lf 9076798002144061571270) (lf 141303956185305))) (node (node (node (lf 40134925950981) (lf 3227913) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528357404677) (lf 109964048269376) (lf 55528357404677) (lf 55528357404677)) (lf 106115691405471) (lf 15504023779)) (node (node (lf 5570207763) (lf 3424567) (lf 5570207763) (lf 5570207763)) (lf 8560118009301034123400) (lf 179227241021511) (lf 128108608659625)) (node (node (lf 18143619768341) (lf 3162463) (lf 18143619768341) (lf 18143619768341)) (lf 12819226795) (lf 6107619411) (lf 1007715)) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (lf 12416639129) (lf 1117012018962530504) (lf 2056379))) (node (node (node (lf 900812294652502148) (lf 3277077) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15369281669) (lf 126458065109076) (lf 15369281669) (lf 15369281669)) (lf 9371806279240076607646) (lf 130307497681061)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (lf 129204227498147) (lf 12101532526851584983048) (lf 7315742763)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751783085) (lf 64327672045589) (lf 7852564565)) (node (node (lf 18144022470681) (lf 116558702215196) (lf 18144022470681) (lf 18144022470681)) (lf 136902151184537) (lf 14967070931) (lf 69827243663423)))) (node (node (node (node (lf 1204357) (lf 8658034753) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 102266124582956) (lf 88521223381137) (lf 88521223381137)) (lf 35738222026781) (lf 995415378645057692)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (lf 127005875298467) (lf 1153027619828400288) (lf 131407277777123)) (node (node (lf 14295474325) (lf 3195211) (lf 14295474325) (lf 14295474325)) (lf 90673421238059478307651620) (lf 6241787981) (lf 1639370194860736556)) (node (node (lf 981886983952621714) (lf 3342703) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638441930775) (lf 47834326425623) (lf 16577781943))) (node (node (node (lf 10000343173) (lf 3375365) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 1490998) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 6241787937)) (node (node (lf 10805715085) (lf 3522857) (lf 10805715085) (lf 10805715085)) (lf 89462576903014139050622984) (lf 125908377215173) (lf 57731273498665)) (node (node (lf 100615582834835) (lf 3539285) (lf 100615582834835) (lf 100615582834835)) (lf 3288719399) (lf 15906480269) (lf 140203773485231)) (node (node (lf 121506840682645) (lf 3416479) (lf 121506840682645) (lf 121506840682645)) (lf 35737953558569) (lf 9076798002144061472918) (lf 1153058410315055288))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342749859) (lf 126456722931776) (lf 11342749859) (lf 11342749859)) (lf 140200686117047) (lf 15504007331)) (node (node (lf 5570256915) (lf 3359035) (lf 5570256915) (lf 5570256915)) (lf 58827026571307) (lf 15436677319) (lf 136904835899593)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16040583343) (lf 14430150867) (lf 811059)) (node (node (lf 86441664369572614550798358) (lf 117657945423896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184567) (lf 6376104027) (lf 16846250171))) (node (node (node (lf 24740957921293) (lf 3326231) (lf 24740957921293) (lf 24740957921293)) (node (lf 56627600613411) (lf 125358687682646) (lf 56627600613411) (lf 56627600613411)) (lf 70922862583869) (lf 1062977070778040516)) (node (node (lf 46731190509573) (lf 3522881) (lf 46731190509573) (lf 46731190509573)) (lf 129205167022243) (lf 8560262142083443769540) (lf 7181459499)) (node (node (lf 17044376608787) (lf 3539303) (lf 17044376608787) (lf 17044376608787)) (lf 106114751733905) (lf 12544308434414017740820) (lf 8121147479)) (node (node (lf 2214846489) (lf 1277980) (lf 2214846489) (lf 2214846489)) (lf 34638710399027) (lf 16846119067) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1089541) (lf 17249018049) (lf 1089541) (lf 1089541)) (node (lf 864779649745649816) (lf 117659287601196) (lf 864779649745649816) (lf 864779649745649816)) (lf 1423172670715281436) (lf 6376087583)) (node (node (lf 1187857) (lf 3457315) (lf 1187857) (lf 1187857)) (lf 1035927981531652258) (lf 46734143692805) (lf 131407143526567)) (node (node (lf 17044108140563) (lf 3342667) (lf 17044108140563) (lf 17044108140563)) (lf 90673421238059478307602444) (lf 7315497029) (lf 15906676941)) (node (node (lf 51129505521677) (lf 3473779) (lf 51129505521677) (lf 51129505521677)) (lf 34638307581975) (lf 12618104419007622332438) (lf 13872528070710259515496))) (node (node (node (lf 13221601413) (lf 3457285) (lf 13221601413) (lf 13221601413)) (node (lf 1017906985415508131) (lf 109963645616186) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 69823216705583) (lf 1585337443753263136)) (node (node (lf 11879456905) (lf 3440941) (lf 11879456905) (lf 11879456905)) (lf 89464347826477860678565896) (lf 125908377182341) (lf 66527500738633)) (node (node (lf 118209782161559) (lf 3473751) (lf 118209782161559) (lf 118209782161559)) (lf 4228243495) (lf 5436416017) (lf 1007733)) (node (node (lf 990879889489084556) (lf 3441023) (lf 990879889489084556) (lf 990879889489084556)) (lf 66524279136297) (lf 119311441764505) (lf 8523833451))) (node (node (node (lf 110510650499205) (lf 3260687) (lf 110510650499205) (lf 110510650499205)) (node (lf 15369281699) (lf 116561655005256) (lf 15369281699) (lf 15369281699)) (lf 105015911309471) (lf 107598678076773038304280644)) (node (node (lf 14161191059) (lf 3178813) (lf 14161191059) (lf 14161191059)) (lf 32438747488291) (lf 40136939708425) (lf 1117020816129425576)) (node (node (lf 101715094462613) (lf 3440993) (lf 101715094462613) (lf 101715094462613)) (lf 35737416622121) (lf 14430134419) (lf 2023651)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 12953526441) (lf 8255168603) (lf 17248919773))) (node (node (node (lf 86321394720901) (lf 3473689) (lf 86321394720901) (lf 86321394720901)) (node (lf 30239724199971) (lf 139652339056726) (lf 30239724199971) (lf 30239724199971)) (lf 96716463925156082222497824) (lf 1062977070777794724)) (node (node (lf 86321931657363) (lf 3227973) (lf 86321931657363) (lf 86321931657363)) (lf 26941055131685) (lf 8560262142083443769480) (lf 16846266603)) (node (node (lf 10404368998033204142098) (lf 3441003) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405347) (lf 119311307530437) (lf 8523800631)) (node (node (lf 2214830105) (lf 100066832859176) (lf 2214830105) (lf 2214830105)) (lf 94902964506261946789871642) (lf 6241869853) (lf 141304358953151)))) (node (node (node (node (lf 4630585349) (lf 3195139) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 12913288357382577635358)) (node (node (lf 2214731785) (lf 3309861) (lf 2214731785) (lf 2214731785)) (lf 26940786663433) (lf 55531042021381) (lf 9076870068535266394278)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (lf 130303739125901) (lf 14027432133) (lf 1957999)) (node (node (lf 85837127537679366701088780) (lf 3408249) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 93696104703966975552176150) (lf 119311441748119) (lf 13872528070710259417144))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357404707) (lf 126456320278586) (lf 55528357404707) (lf 55528357404707)) (lf 96114251527134608856825886) (lf 6778806307)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (lf 128105521160357) (lf 1026937276964839556) (lf 13282196222757368004680)) (node (node (lf 819742003801809042) (lf 3195229) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879702695) (lf 1728595) (lf 1007735)) (node (node (lf 4228128799) (lf 85772107743256) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 136903762026697) (lf 8255135803))) (node (node (node (lf 110512261177481) (lf 3358995) (lf 110512261177481) (lf 110512261177481)) (node (lf 125905424130181) (lf 1638472) (lf 125905424130181) (lf 125905424130181)) (lf 140200551833775) (lf 107598678076771388835266596)) (node (node (lf 945840594210685075) (lf 3326269) (lf 945840594210685075) (lf 945840594210685075)) (lf 10994736881380318609451) (lf 44535120437257) (lf 1925227)) (node (node (lf 119309428007061) (lf 3375461) (lf 119309428007061) (lf 119309428007061)) (lf 35737416572945) (lf 51132995625029) (lf 1859795)) (node (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (lf 16711622825) (lf 14967087323) (lf 16779149532))) (node (node (node (lf 112710479093893) (lf 3195163) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144907794660253730) (lf 139653278580836) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 96718788228421268019740704) (lf 61029942616103)) (node (node (lf 14295408787) (lf 3227975) (lf 14295408787) (lf 14295408787)) (lf 26941055082509) (lf 876635) (lf 16040943787)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 12416491669) (lf 119311307415701) (lf 17114800375)) (node (node (lf 35736342700049) (lf 116559507521576) (lf 35736342700049) (lf 35736342700049)) (lf 94905178115550791936065562) (lf 6241755165) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 286725) (lf 8658083961) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 136350717116456) (lf 88521357631641) (lf 88521357631641)) (lf 137451504222362) (lf 14832804045)) (node (node (lf 385041) (lf 3440925) (lf 385041) (lf 385041)) (node (lf 127005875314855) (lf 2080894) (lf 127005875314855) (lf 127005875314855)) (lf 869299194036617376) (lf 108203214782563847118798886)) (node (node (lf 14295441557) (lf 3457353) (lf 14295441557) (lf 14295441557)) (lf 59927477723173) (lf 15705260236) (lf 59930162339885)) (node (node (lf 120409073868947) (lf 3260783) (lf 120409073868947) (lf 120409073868947)) (lf 12349374612) (lf 990909030104334484) (lf 17114783959))) (node (node (node (lf 4630683653) (lf 3293443) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 117659958689846) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 6376104017)) (node (node (lf 5436219409) (lf 3408169) (lf 5436219409) (lf 5436219409)) (lf 57727112224777) (lf 117111747322053) (lf 1908841)) (node (node (lf 10256777031044749778962) (lf 3424597) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1062944631225090188) (lf 13758931085) (lf 1648386740300103726)) (node (node (lf 88521223397525) (lf 3539321) (lf 88521223397525) (lf 88521223397525)) (lf 1107986675685179542) (lf 8191327264458147414166) (lf 141303956054201))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 22541666230281) (lf 22541666230281)) (node (lf 10773096719422698307588) (lf 116561118134336) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200686117051) (lf 15772459235)) (node (node (lf 1812127763) (lf 3473719) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034107016) (lf 179227241136199) (lf 136904835915977)) (node (node (lf 13745439023113) (lf 3211615) (lf 13745439023113) (lf 13745439023113)) (lf 16040452267) (lf 5839151123) (lf 1007699)) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (lf 16711622839) (lf 977398781112287384) (lf 17114816747))) (node (node (node (lf 1155085) (lf 3211543) (lf 1155085) (lf 1155085)) (node (lf 8412490009117514285188) (lf 1736788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1581121) (lf 130307766132901)) (node (node (lf 15944596496389) (lf 3408193) (lf 15944596496389) (lf 15944596496389)) (lf 129205167038635) (lf 12101532530700077023240) (lf 7449960547)) (node (node (lf 7969822186296669536392) (lf 3424615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106114751783081) (lf 12544308438262509879364) (lf 2023543)) (node (node (lf 35736342749213) (lf 117658213859356) (lf 35736342749213) (lf 35736342749213)) (lf 136901614182553) (lf 16846151899) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 17249067257) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 105564659515436) (lf 106113677893785) (lf 106113677893785)) (lf 33539064438813) (lf 1826911)) (node (node (lf 1433745) (lf 3359011) (lf 1433745) (lf 1433745)) (lf 127005875364007) (lf 1613893) (lf 128108608643271)) (node (node (lf 14295408773) (lf 3244363) (lf 14295408773) (lf 14295408773)) (lf 90673421184014633310388236) (lf 7315529805) (lf 1639370194458083372)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 52232641372183) (lf 16577650871))) (node (node (node (lf 11074084997) (lf 3391749) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 136351656640566) (lf 15235063971) (lf 15235063971)) (lf 34638576148527) (lf 1585337443887579216)) (node (node (lf 11879456909) (lf 3195179) (lf 11879456909) (lf 11879456909)) (lf 89464347826477860678582308) (lf 117111478853765) (lf 66527500755017)) (node (node (lf 118207768879251) (lf 3359063) (lf 118207768879251) (lf 118207768879251)) (lf 4228259887) (lf 1712209) (lf 131407344877742)) (node (node (lf 121506572181645) (lf 3359103) (lf 121506572181645) (lf 121506572181645)) (lf 35737953558553) (lf 9076798001593970114710) (lf 1121531562716496056))) (node (node (node (lf 9740061028098951421956) (lf 3162383) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 125905424130211) (lf 1572928) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117039) (lf 15772442787)) (node (node (lf 82814444134824463330082835) (lf 3391803) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438613270563) (lf 15436792007) (lf 136904835899561)) (node (node (lf 10330428896601853558792) (lf 3342687) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1450033) (lf 14698586323) (lf 679987)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 6241869907) (lf 16846119099))) (node (node (node (lf 24740957888517) (lf 3375385) (lf 24740957888517) (lf 24740957888517)) (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 35738356228145) (lf 1062977070778040484)) (node (node (lf 10182728842672787832836) (lf 3547567) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1053937981860438178) (lf 7969930299079227113608) (lf 109412288176133265261609002)) (node (node (lf 32437673631771) (lf 3178857) (lf 32437673631771) (lf 32437673631771)) (lf 797232803100295312) (lf 102762974726246480931749908) (lf 8121147447)) (node (node (lf 4362346527) (lf 136349911810076) (lf 4362346527) (lf 4362346527)) (lf 34638710399019) (lf 9224371956933029675162) (lf 115457138711704186097745982)))) (node (node (node (node (lf 872488965) (lf 141304291852480) (lf 872488965) (lf 872488965)) (node (lf 864779649745649808) (lf 125355869110316) (lf 864779649745649808) (lf 864779649745649808)) (lf 1423171021246398492) (lf 8523604055)) (node (node (lf 1140957193) (lf 3506467) (lf 1140957193) (lf 1140957193)) (lf 1384489) (lf 55530236715013) (lf 127008828350631)) (node (node (lf 30238247673875) (lf 3178833) (lf 30238247673875) (lf 30238247673875)) (lf 130304007577771) (lf 5167947789) (lf 15906676909)) (node (node (lf 51131384602653) (lf 3539315) (lf 51131384602653) (lf 51131384602653)) (lf 93694038668630720082395158) (lf 12618104422856248573974) (lf 113643749955258445950943288))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 1859683)) (node (node (lf 14026940553) (lf 3522861) (lf 14026940553) (lf 14026940553)) (lf 101716168335525) (lf 1026937276964864197) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 3490135) (lf 100615985488019) (lf 100615985488019)) (lf 7449468967) (lf 1513254010118275088) (lf 958563)) (node (node (lf 990878240020267148) (lf 3473791) (lf 990878240020267148) (lf 990878240020267148)) (lf 66524279136281) (lf 136903762043081) (lf 8523833435))) (node (node (node (lf 92919001325701) (lf 3293455) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611218085) (lf 117661166649416) (lf 11611218085) (lf 11611218085)) (lf 140200551866551) (lf 107598678076773038304280612)) (node (node (lf 10403111059) (lf 3195197) (lf 10403111059) (lf 10403111059)) (lf 58827831861283) (lf 57729796874311) (lf 1049465172316979368)) (node (node (lf 119307280507029) (lf 3490145) (lf 119307280507029) (lf 119307280507029)) (lf 35737416605737) (lf 14698569875) (lf 2023635)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (lf 12953526425) (lf 6376087579) (lf 140754267504860))) (node (node (node (lf 95118293082253) (lf 3490073) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540137507) (lf 126459138850916) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268288241712) (lf 1892455)) (node (node (lf 10268876947) (lf 3342661) (lf 10268876947) (lf 10268876947)) (lf 33538393350187) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 10404369013426501148690) (lf 3457387) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691405331) (lf 121510330785941) (lf 7986798679)) (node (node (lf 35736342732817) (lf 102265856147496) (lf 35736342732817) (lf 35736342732817)) (lf 94905178124558541550665770) (lf 51133398294557) (lf 141304358887615)))) (node (node (node (node (lf 1409392645) (lf 3227907) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (lf 35738356244527) (lf 140202699612375)) (node (node (lf 3288473609) (lf 3211559) (lf 3288473609) (lf 3288473609)) (lf 57727649128487) (lf 11953940565911115726917) (lf 8781695141208057757862)) (node (node (lf 47832447000599) (lf 3195219) (lf 47832447000599) (lf 47832447000599)) (lf 130303739076749) (lf 14832771277) (lf 69826438324327)) (node (node (lf 85837127663781805736280084) (lf 3424633) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93696104730989123407757334) (lf 122610110881943) (lf 13872528070710125199416))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 24741763391493) (lf 1523770) (lf 24741763391493) (lf 24741763391493)) (lf 96114251522628260181950494) (lf 7181492323)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (lf 6789194545579406164104) (lf 1630279) (lf 13282128667113555558440)) (node (node (lf 963857191877664914) (lf 3244381) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819243183) (lf 5839167571) (lf 974947)) (node (node (lf 6375612447) (lf 92369177608216) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 119311307448473) (lf 2089211))) (node (node (node (lf 110512261243017) (lf 3391763) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611185285) (lf 136352864600136) (lf 11611185285) (lf 11611185285)) (lf 140200551833759) (lf 107598678076773038304034852)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 57729796874249) (lf 7449976939)) (node (node (lf 119309428072601) (lf 3391845) (lf 119309428072601) (lf 119309428072601)) (lf 11215841098488869093392) (lf 51132995624981) (lf 137455464104146)) (node (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (lf 16711622809) (lf 14832853203) (lf 17181802716))) (node (node (node (lf 112711552966797) (lf 3244315) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912193109426215) (lf 1884262) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 96718788228420168508112928) (lf 57731273252903)) (node (node (lf 10537345173) (lf 3260743) (lf 10537345173) (lf 10537345173)) (lf 59926672416805) (lf 181426532859980) (lf 15772442795)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 1507492) (lf 121510330671253) (lf 16712130791)) (node (node (lf 2214797329) (lf 117659019165736) (lf 2214797329) (lf 2214797329)) (lf 94905178124557991190806554) (lf 51132995575837) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 286739) (lf 70927023808577) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 139649252048936) (lf 106113677910173) (lf 106113677910173)) (lf 1126004372998013082) (lf 14832803997)) (node (node (lf 385055) (lf 3522845) (lf 385055) (lf 385055)) (node (lf 100617059360931) (lf 139654620758136) (lf 100617059360931) (lf 100617059360931)) (lf 1153027620231119024) (lf 108203214755541699262988326)) (node (node (lf 10537312389) (lf 3490121) (lf 10537312389) (lf 10537312389)) (lf 59926403915789) (lf 1679437) (lf 1639370194860933196)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 990910679573102740) (lf 17114783927))) (node (node (node (lf 4630814725) (lf 3326211) (lf 4630814725) (lf 4630814725)) (node (lf 87650737709102135901454371) (lf 125356540198966) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956087) (lf 6376103969)) (node (node (lf 82209907429036952849055752) (lf 3424553) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 31339370061833) (lf 125907840344261) (lf 66527500755045)) (node (node (lf 10256777044239291965458) (lf 3473749) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1062946280693858444) (lf 15906611405) (lf 1648386740300070958)) (node (node (lf 121506572230805) (lf 3187075) (lf 121506572230805) (lf 121506572230805)) (lf 1107989974220062870) (lf 9076798002144061571222) (lf 1153058410315186392))) (node (node (node (lf 40133852274697) (lf 3178765) (lf 40133852274697) (lf 40133852274697)) (node (lf 10773348923200854310916) (lf 117660629778496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115691372719) (lf 15369789603)) (node (node (lf 3422740499) (lf 3506487) (lf 3422740499) (lf 3422740499)) (lf 1400875) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 31337759301653) (lf 3244383) (lf 31337759301653) (lf 31337759301653)) (lf 12819226791) (lf 6107586579) (lf 1007667)) (node (node (lf 6375596055) (lf 109961363914776) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 1117012018962432152) (lf 17114816731))) (node (node (node (lf 15944059559941) (lf 3227927) (lf 15944059559941) (lf 15944059559941)) (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 35738356260913) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (lf 102816082649251) (lf 12101532530700077006856) (lf 8255299691)) (node (node (lf 7969822190145161576584) (lf 3457383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 97318390276241) (lf 12544200348022960848916) (lf 8523817079)) (node (node (lf 2214846493) (lf 125354795368476) (lf 2214846493) (lf 2214846493)) (lf 9150449853405433495704) (lf 14967070875) (lf 115457138711704186634747998)))) (node (node (node (node (lf 1335443) (lf 17249067201) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 109962706092076) (lf 106113677893777) (lf 106113677893777)) (lf 35738221912093) (lf 6376087639)) (node (node (lf 1433759) (lf 3391779) (lf 1433759) (lf 1433759)) (lf 819750800968704162) (lf 55530505183301) (lf 128108608643239)) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 90673421238059478307651596) (lf 5436448781) (lf 15906726117)) (node (node (lf 51129237069845) (lf 3359091) (lf 51129237069845) (lf 51129237069845)) (lf 34638307680279) (lf 12618104422856248672326) (lf 9372063017957162926262))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 139650191573046) (lf 11476983971) (lf 11476983971)) (lf 34638576148511) (lf 1585337443887579168)) (node (node (lf 14026940557) (lf 3309867) (lf 14026940557) (lf 14026940557)) (lf 89464347826474012186542088) (lf 125907571875973) (lf 66527500754985)) (node (node (lf 100615985504407) (lf 3408215) (lf 100615985504407) (lf 100615985504407)) (lf 7449485359) (lf 5436448841) (lf 139654017663150)) (node (node (lf 720662262378037388) (lf 3383707) (lf 720662262378037388) (lf 720662262378037388)) (lf 66524816023607) (lf 119311441764553) (lf 1153058409375531192))) (node (node (node (lf 9740205143287027277828) (lf 3211535) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11611185315) (lf 136352327729216) (lf 11611185315) (lf 11611185315)) (lf 140200686117023) (lf 1053968771944571042)) (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (lf 58826892337187) (lf 1646665) (lf 128108474212521)) (node (node (lf 10330428900450345598984) (lf 3375457) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 26941189365801) (lf 14295916691) (lf 111830139851395718072385586)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 8255152219) (lf 17249034461))) (node (node (node (lf 9887797112474236461060) (lf 3408153) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 56628003282983) (lf 1753174) (lf 56628003282983) (lf 56628003282983)) (lf 35738356162593) (lf 1044961022799544484)) (node (node (lf 10182981046451145187346) (lf 3178821) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 32437539397651) (lf 3211625) (lf 32437539397651) (lf 32437539397651)) (lf 864788446912512144) (lf 12544308438262509764628) (lf 8523800679)) (node (node (lf 18143888220177) (lf 139648446742556) (lf 18143888220177) (lf 18143888220177)) (lf 67624193466427) (lf 1810525) (lf 115457138711701987074490430)))) (node (node (node (node (lf 1409359877) (lf 3162371) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 126455380754476) (lf 864779649745617040) (lf 864779649745617040)) (lf 1423172670715166748) (lf 6376054815)) (node (node (lf 2214731789) (lf 3522851) (lf 2214731789) (lf 2214731789)) (lf 22542605918217) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 47830433718291) (lf 3211601) (lf 47830433718291) (lf 47830433718291)) (lf 95119232770189) (lf 7315628109) (lf 15906480301)) (node (node (lf 51131384569877) (lf 3252619) (lf 51131384569877) (lf 51131384569877)) (lf 93696104730989123407855654) (lf 122610110882003) (lf 13872528070710259515448))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 24741763391523) (lf 117660227125306) (lf 24741763391523) (lf 24741763391523)) (lf 69823216672815) (lf 6913040483)) (node (node (lf 11879587985) (lf 3359023) (lf 11879587985) (lf 11879587985)) (lf 92919941079177) (lf 954875284611965060) (lf 57731139051561)) (node (node (lf 118209782145171) (lf 3539287) (lf 118209782145171) (lf 118209782145171)) (lf 7449600047) (lf 114912724066449) (lf 958547)) (node (node (lf 990879889489035404) (lf 3506559) (lf 990879889489035404) (lf 990879889489035404)) (lf 35737953443865) (lf 119311441666201) (lf 8523833403))) (node (node (node (lf 92919001391241) (lf 3326223) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749829) (lf 125357748158536) (lf 11342749829) (lf 11342749829)) (lf 140200551866543) (lf 107598382910851810972958756)) (node (node (lf 14161207443) (lf 3244349) (lf 14161207443) (lf 14161207443)) (lf 10994520702001000833058) (lf 44535120453641) (lf 1117020816129196200)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (lf 26941055115281) (lf 981902380739747986) (lf 2056419)) (node (node (lf 12819095707) (lf 92369446043676) (lf 12819095707) (lf 12819095707)) (lf 16711688377) (lf 8255135771) (lf 17181917420))) (node (node (node (lf 112711552868493) (lf 3522841) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540203047) (lf 1867876) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268288241696) (lf 57731273482311)) (node (node (lf 117108257235091) (lf 3162439) (lf 117108257235091) (lf 117108257235091)) (lf 33538124898341) (lf 745549) (lf 16040943843)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (lf 3959840803) (lf 117112149942421) (lf 7986798647)) (node (node (lf 2214830097) (lf 105564391079976) (lf 2214830097) (lf 2214830097)) (lf 94905178124558541550665754) (lf 6241820749) (lf 9445881521099734106334)))) (node (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (lf 35738356244511) (lf 140202699579551)) (node (node (lf 5435957257) (lf 3227943) (lf 5435957257) (lf 5435957257)) (lf 57727112241161) (lf 11953868503918762827780) (lf 9076843046387410583718)) (node (node (lf 47832446984211) (lf 3293523) (lf 47832446984211) (lf 47832446984211)) (lf 792728653582860428) (lf 15906513101) (lf 69826438324271)) (node (node (lf 85837127663781805736280076) (lf 3449251) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 855785096552431766) (lf 119311441649815) (lf 141303956299993))) (node (node (node (lf 22541666164741) (lf 3178761) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405495) (lf 6913024035)) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (lf 8560118009301034123428) (lf 56630687899719) (lf 136904835916005)) (node (node (lf 963870386419851410) (lf 3277149) (lf 963870386419851410) (lf 963870386419851410)) (lf 16040468655) (lf 6107603027) (lf 974931)) (node (node (lf 2080595991) (lf 94568200896536) (lf 2080595991) (lf 2080595991)) (lf 12953526455) (lf 136903762026649) (lf 2056427))) (node (node (node (lf 756688309946753156) (lf 3195157) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 15369347237) (lf 117661971955796) (lf 15369347237) (lf 15369347237)) (lf 9371810785588751483038) (lf 130307766132963)) (node (node (lf 15944596496403) (lf 3277119) (lf 15944596496403) (lf 15944596496403)) (lf 102816082665643) (lf 12101532530700077023300) (lf 7315742819)) (node (node (lf 119309428007049) (lf 3457381) (lf 119309428007049) (lf 119309428007049)) (lf 11215908654132681342992) (lf 46734814781461) (lf 8121131109)) (node (node (lf 14966841503) (lf 105563585773596) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 16846135515) (lf 2089087))) (node (node (node (lf 918820095555379332) (lf 3277083) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 100616656707747) (lf 136354877866086) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744825) (lf 61029808365639)) (node (node (lf 117108525703317) (lf 3342663) (lf 117108525703317) (lf 117108525703317)) (lf 59927477755949) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 120409073885339) (lf 3162479) (lf 120409073885339) (lf 120409073885339)) (lf 1507476) (lf 990910679573217476) (lf 16712130775)) (node (node (lf 4362346521) (lf 125355600674856) (lf 4362346521) (lf 4362346521)) (lf 105015911211163) (lf 12839352759550854397980) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 141839281831940) (lf 8658083905) (lf 141839281831940) (lf 141839281831940)) (node (lf 106113677910169) (lf 100067101294636) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026797) (lf 14832738461)) (node (node (lf 148437157003280) (lf 3522847) (lf 148437157003280) (lf 148437157003280)) (lf 127005338427555) (lf 1153027620231119008) (lf 108203214782563847118569510)) (node (node (lf 117108525670533) (lf 3162443) (lf 117108525670533) (lf 117108525670533)) (lf 90671650296583557193433100) (lf 5436448837) (lf 1639370194860933164)) (node (node (lf 981886983952629915) (lf 3309935) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772796951) (lf 1761367) (lf 16577781975))) (node (node (node (lf 78582687194285503361908741) (lf 3350935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 6376005665)) (node (node (lf 9731940489) (lf 3457321) (lf 9731940489) (lf 9731940489)) (lf 57727649128457) (lf 112713432342661) (lf 57731273498697)) (node (node (lf 87421443301523) (lf 3490133) (lf 87421443301523) (lf 87421443301523)) (lf 1433647) (lf 14832738445) (lf 140203773485287)) (node (node (lf 121506572230797) (lf 3219847) (lf 121506572230797) (lf 121506572230797)) (lf 1515577) (lf 9076770979996205891734) (lf 1153058410315186360))) (node (node (node (lf 40134926016521) (lf 3195149) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119098552483) (lf 125357211287616) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 15772475619)) (node (node (lf 5570224147) (lf 3522871) (lf 5570224147) (lf 5570224147)) (lf 32438747504683) (lf 14362935495) (lf 128108608430249)) (node (node (lf 18143619768329) (lf 3277151) (lf 18143619768329) (lf 18143619768329)) (lf 16040452263) (lf 12470404365078758055954) (lf 811091)) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 1117012018828214424) (lf 17114816699))) (node (node (node (lf 42332338626565) (lf 3277079) (lf 42332338626565) (lf 42332338626565)) (node (lf 30239321546787) (lf 139652204838996) (lf 30239321546787) (lf 30239321546787)) (lf 35738356260897) (lf 130307497435301)) (node (node (lf 46730922074117) (lf 3506497) (lf 46730922074117) (lf 46730922074117)) (lf 129205167055019) (lf 128106595147913) (lf 7449960491)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (lf 106114751766673) (lf 12544308438262509879316) (lf 8121147495)) (node (node (lf 35736342749209) (lf 126454307012636) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 14698569883) (lf 115457138711704186634747966)))) (node (node (node (node (lf 10872832132) (lf 141304358969537) (lf 10872832132) (lf 10872832132)) (node (lf 106113677861009) (lf 116559775957036) (lf 106113677861009) (lf 106113677861009)) (lf 1423172670715281452) (lf 8523604059)) (node (node (lf 11678236816) (lf 3424547) (lf 11678236816) (lf 11678236816)) (lf 1035923583082487970) (lf 55531042054213) (lf 131407277777063)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (lf 90673421238057828838834188) (lf 6241755205) (lf 15906726061)) (node (node (lf 33537319477269) (lf 3391859) (lf 33537319477269) (lf 33537319477269)) (lf 30239992635415) (lf 12618104422856248672278) (lf 2039929))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 105565599039546) (lf 15235113123) (lf 15235113123)) (lf 69823216705591) (lf 1585337443887480864)) (node (node (lf 10805715081) (lf 3391789) (lf 10805715081) (lf 10805715081)) (lf 89464347826477860678582280) (lf 125908377247941) (lf 57731273269289)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (lf 7449468971) (lf 5436448785) (lf 974965)) (node (node (lf 990879889489084564) (lf 3408255) (lf 990879889489084564) (lf 990879889489084564)) (lf 31339772715033) (lf 136903762043093) (lf 2056315))) (node (node (node (lf 9740205152083120300036) (lf 3244303) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 125905692565667) (lf 139650862661696) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 1876069)) (node (node (lf 10403094675) (lf 3522875) (lf 10403094675) (lf 10403094675)) (lf 58827831877675) (lf 44535120453701) (lf 136904835670185)) (node (node (lf 10330428900450345582600) (lf 3408225) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737416622125) (lf 14698602707) (lf 2056439)) (node (node (lf 12819112095) (lf 1245208) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 6376087635) (lf 16846266589))) (node (node (node (lf 9887797121270329483268) (lf 3424537) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (lf 35737953509409) (lf 1062975421309026468)) (node (node (lf 10182981044251920580612) (lf 3195205) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1417261) (lf 8560262138234951729288) (lf 15906726115)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 121510599237843) (lf 8523800663)) (node (node (lf 35736342732825) (lf 94569274638376) (lf 35736342732825) (lf 35736342732825)) (lf 33539064422427) (lf 6241869909) (lf 115457101795695841518534718)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 864779649611399312) (lf 1409068) (lf 864779649611399312) (lf 864779649611399312)) (lf 1564735) (lf 8523603999)) (node (node (lf 5435957261) (lf 3195173) (lf 5435957261) (lf 5435957261)) (lf 57727112241189) (lf 46734412128261) (lf 9076870068535266394310)) (node (node (lf 30238650343447) (lf 3244369) (lf 30238650343447) (lf 30238650343447)) (lf 130303739125925) (lf 6241755149) (lf 1067481769849749676)) (node (node (lf 85835946946058649289785356) (lf 3375481) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 93696104730989123407855638) (lf 119311441748167) (lf 13872496543863466164280))) (node (node (node (lf 13221798021) (lf 3522821) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969251) (lf 125356808634426) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 7181475939)) (node (node (lf 7674638256168252833928) (lf 3178801) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104447402149) (lf 1026932878649892996) (lf 66527500509225)) (node (node (lf 118209782210711) (lf 3359067) (lf 118209782210711) (lf 118209782210711)) (lf 91277957943850287122169894) (lf 14027423944) (lf 958515)) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (lf 66524816023593) (lf 136903762043033) (lf 8255266875))) (node (node (node (lf 110511187435657) (lf 3490065) (lf 110511187435657) (lf 110511187435657)) (node (lf 15369314469) (lf 126457259802696) (lf 15369314469) (lf 15369314469)) (lf 140200551866527) (lf 107598678058756990325784612)) (node (node (lf 14161240211) (lf 3277117) (lf 14161240211) (lf 14161240211)) (lf 10994736874783114616866) (lf 57729796874309) (lf 1117020815994978472)) (node (node (lf 119309428007063) (lf 3539297) (lf 119309428007063) (lf 119309428007063)) (lf 35737416605713) (lf 1744981) (lf 2056403)) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (lf 12416524441) (lf 104576584825608357357961242) (lf 17181917404))) (node (node (node (lf 95118293049477) (lf 3162395) (lf 95118293049477) (lf 95118293049477)) (node (lf 10846928735012546469922) (lf 136354743648356) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 96718788228421268288176160) (lf 61029942616135)) (node (node (lf 10537312403) (lf 3211591) (lf 10537312403) (lf 10537312403)) (lf 33538393350181) (lf 876621) (lf 16846282987)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (lf 3959840787) (lf 121510599237781) (lf 7986667575)) (node (node (lf 4362346525) (lf 109962437656616) (lf 4362346525) (lf 4362346525)) (lf 94905178124558541550600218) (lf 6241820701) (lf 9445881521099734106302)))) (node (node (node (node (lf 4630618117) (lf 3260675) (lf 4630618117) (lf 4630618117)) (node (lf 6644080675) (lf 109963377180726) (lf 6644080675) (lf 6644080675)) (lf 69823350956091) (lf 122610177982622)) (node (node (lf 3288604689) (lf 3309863) (lf 3288604689) (lf 3288604689)) (lf 31339370061861) (lf 11953940561512800755716) (lf 9076870068535266164902)) (node (node (lf 47832447049751) (lf 3375445) (lf 47832447049751) (lf 47832447049751)) (lf 1062946280693907620) (lf 14832738501) (lf 69826438291503)) (node (node (lf 85837127663780156267462668) (lf 3473785) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1107989974287311014) (lf 122609976631495) (lf 141303956299961))) (node (node (node (lf 40133852209157) (lf 3211529) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528088969221) (lf 139650460008506) (lf 55528088969221) (lf 55528088969221)) (lf 106115691405487) (lf 7181459491)) (node (node (lf 3422724115) (lf 3408183) (lf 3422724115) (lf 3422724115)) (lf 8560118005452542083208) (lf 179226167279687) (lf 128108608659657)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (lf 11745452199) (lf 5704933395) (lf 974899)) (node (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (lf 12416639145) (lf 136903761928345) (lf 2056411))) (node (node (node (lf 900812294115631236) (lf 3227925) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 125905692565637) (lf 125358553464916) (lf 125905692565637) (lf 125905692565637)) (lf 9371810785588483047582) (lf 128108474425509)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (lf 102815948431523) (lf 12101424440460528091144) (lf 8255283307)) (node (node (lf 6789122479188201341064) (lf 3539301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97318524526761) (lf 51132995510293) (lf 8121131093)) (node (node (lf 1318945) (lf 109961632350236) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 14832853147) (lf 69827243663455))) (node (node (node (lf 918828891648401540) (lf 3326235) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127004935774371) (lf 139653412798566) (lf 127004935774371) (lf 127004935774371)) (lf 141300197695665) (lf 61029808136231)) (node (node (lf 10268876933) (lf 3408201) (lf 10268876933) (lf 10268876933)) (lf 59926672416781) (lf 1925325) (lf 1941613)) (node (node (lf 102815008776339) (lf 3211631) (lf 102815008776339) (lf 102815008776339)) (lf 12349374612) (lf 990910679573217428) (lf 16712130743)) (node (node (lf 4362346513) (lf 126455112319016) (lf 4362346513) (lf 4362346513)) (lf 137451705688234) (lf 14832853205) (lf 9408965512754617893054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3fc543c249001d 0x2a261bd837d01e6 0x29d4545c6a514f5 0x2a3e254857c951b) (w 0x2a462f8860d0c59 0x2a4e2c7874b072d 0x2a5608f86150846 0x2a5e30086070a05)) (q (w 0x15962b287350ad9 0x3a54cc0f3001d 0x9540074a9b8452 0xe5a54fc249153b) (w 0x26a44cc4aa1917a 0x2a960be84029547 0x13ec40d89951215 0x36c1c04aa7800e))) (q (q (w 0x2aae4d489209553 0x2ab62ff86030a05 0x16aa557c83911d1 0x262c4ae4ab18a9e) (w 0x206e40e881a9567 0x269c426481d800e 0x2ad600380871032 0x66c035816d02d6)) (q (w 0x26744724ab78342 0x11d455dc99b1573 0x193255fc797157b 0x341314ac18456) (w 0x3341d14ac38012 0x2afa562c00f051e 0x22f2563c75f1012 0x2b2e4708ac9935a)))) (q (q (q (w 0xd4c1378471072a 0x2582566c7750752 0xf643d34961935a 0x2b461e187a6959f) (w 0x1ea2569cac9132d 0x26a44714ad58b7a 0xc8411482ec95af 0x20d44934ad9864a)) (q (w 0x249e41c89a2906b 0x209e043882710a9 0x1d241cc485591fa 0xe0256dc7750d06) (w 0x269441e4add8212 0x2b7e043804f1096 0x1d32570c207011d 0x148425a498d931a))) (q (q (w 0x2b8e336866b096b 0x2382572c5490b41 0x9bc3414ae7935a 0x2bae399872f15d3) (w 0x24ba576c7110a05 0x2bc64d88aef933a 0x1a7c32383490e59 0x2bce141839f0d3a)) (q (w 0x26c4460c99d1181 0x2bde30287d895eb 0x2be607c810b001d 0x9840074afb8702) (w 0x184c3164afd84a2 0x20ec495858e95ff 0x74c06981389077 0x2c0e4b089969603))))) (q (q (q (q (w 0x266a582c54d001d 0x1f043ad4b07933a 0x2c2e019800e9613 0xdec1be80f9153d) (w 0x2c3e1da8478961b 0xdfa588c9ad1355 0x7dc3164b1395fa 0x231a58bc5f7162b)) (q (w 0x26744b148c79072 0x26ae57389aa92c7 0xdf2573c0f9001d 0x15242d34b1981f2) (w 0xf6c2de87aa9637 0x1e843328580963b 0x254e4aa89528ccb 0x2c7e3bd86bd0f4d))) (q (q (w 0x1f52590c7790f4d 0x18143eb4b238f76 0x2ab2593c7c1164b 0x2cae3eb8b298e1e) (w 0x15c43364b2d8faa 0x122c2c04b2f8eb2 0xe8c0ec813a9663 0x269c4844b33873e)) (q (w 0x2cd604384fb109a 0x22f645e89ad10d5 0x2c2a59bc42f0fd1 0x16bc3d44b39844e) (w 0x40c1be4b3b8efa 0x2cfe01b84b6967b 0x2b325a0cb111299 0x1b2c3d64b438832)))) (q (q (q (w 0x1af43d24b4587b2 0x1dfc3d44b478ef6 0x1c345764b498786 0x16fc2da8a6e9697) (w 0x40c2dd8162969b 0x2d4640887ac969f 0x1d7435288090f25 0x2d562df87ac96a7)) (q (w 0x22025abc5f70341 0x2aac4cc4ad795ae 0x22aa5adc56916b3 0x2d7643188ab934e) (w 0x48a5afc7130fa9 0x2d3c5214b6190c6 0x2d8e079837c969f 0x22c25b2cb590f2d))) (q (q (w 0x26a445748b1933a 0x21e64d38878915f 0x17dc2b64b6790c6 0x23a449387928adb) (w 0xdf40798afc91d3 0x14ec2b4492786f6 0x1f6c3de8aac96d3 0x20bc4a84b6b8faa)) (q (w 0x2dbe389866a96db 0x13c427785190971 0x20bc4cd879489e3 0x9241bd451991ca) (w 0x266e1eb8a88905f 0x256a544cb650ad9 0xd8c0474b659352 0x2a8e551895a96e3)))))) (q (q (q (q (q (w 0xe72442c8391109 0x73c0474b73888a 0x2dca5bbc33b16eb 0x262c4924b738502) (w 0x11040474b7992ba 0x2df65b3812296f7 0x2dfe22487850fed 0x2e0631a86a50cad)) (q (w 0xe8a5c1c25306f5 0x12a43364b8584fa 0x1dec3be84ca970f 0x1a5634a87fe9713) (w 0x11ea474c8e908f5 0x1e1c2d34b8b9576 0x20cc4cf4b8d898a 0x25764ae8793171f))) (q (q (w 0x23ea5c8c0f306fd 0x1eec3e948fb930a 0x2e5614182be9727 0x2e5e37f85ed0fa5) (w 0xdea440c9a91101 0x9745b74b99849a 0x2e6e126838096df 0x23a5cec6410cd1)) (q (w 0xb7c18f4b9f8682 0x2e8e3bf87aa9743 0x2e963bc880b0f49 0x23a5d3c281011d) (w 0x2e025d4c44b089a 0x1dac3ca4bab92ba 0x1efc2814bad8ebe 0x248a5d8c7bd175f)))) (q (q (q (w 0x3dc54f48b19162 0xf645d9c37d06f6 0x2ede54f837a976b 0xb6a5dcc0f706f9) (w 0x2eee18383110dc2 0x2d561f186cf16a9 0x2e7a5dec4530741 0x2e7e2008403039e)) (q (w 0x2dea5dfc6130fd1 0x20243ca4b7b887e 0x18142a4857e9783 0x3a5e2c0fd1787) (w 0x1f042004bc782f2 0x100a5e5c4171793 0x1d7c3ca4bcd85be 0x2f462178a4e979f))) (q (q (w 0x2f4e22a8457011d 0x1e52374c6e907f5 0x1dac1d68bd59716 0x2f6612b837e97af) (w 0xffa5edc80b0fad 0x242427d444f889e 0x2f7e322866a97bb 0x2c8a5f0c4c50b55)) (q (w 0x1e2c1d04be3901a 0x2f9e254866897cb 0x1002227c2dd089d 0x23c5f4c17708a2) (w 0x10bc1cb4beb889e 0x26744914bed8ee2 0x2fbe35b879a9247 0x2fc639f87450fd1))))) (q (q (q (q (w 0x1faa5f9c7b507e5 0x13723f5c7ed0e72 0x163a3f6c4e1013a 0x17943104bf58a76) (w 0x11e25fcc1d717ef 0x85a5fdc09b0132 0x1a72108c2110112 0x85e2628b8d0eb2)) (q (w 0x1cb41a4834307fd 0x17943ff4bfd8dda 0x269c40c4bff8802 0x1d7431a86529803) (w 0x4c426285a69807 0x205c48384fa980b 0x2d419e808e902f 0x4060808580867b))) (q (q (w 0x1e52483c7650f29 0x19b2603c765100a 0x140a604c2590962 0x302e3df84af895e) (w 0x190425486bf0cd9 0x303e2a58582981b 0x1c44608c503155a 0x2d40474c138e1a)) (q (w 0x237260bc1d1182b 0x21c21d8851130a 0x23761e9837a8877 0x306606785df0309) (w 0x149460dc6f30a05 0x307e21e8400983b 0x303a495c9ad1255 0x1abc1564c0f8bfe)))) (q (q (q (w 0x9bc1554c2184de 0x9bc1ca4c238d52 0x1b0c10b4c258eea 0x1afc34e42178ef6) (w 0x309e3208787098a 0x1e663cc872f0f35 0x21ba3cdc1310745 0x12b43364ab99572)) (q (w 0x21ce4aa88729853 0x1e640a48c2b9342 0x1e64615814a985b 0x74c0c44c2f8092) (w 0xcfc11682ec9863 0x128c2d6857c85db 0x10ac1ca4c338eae 0x1ec1924c3584d6))) (q (q (w 0x13ec410890c986f 0x243620384729043 0xe7a61cc23b0561 0x14a40da4c3b84fa) (w 0x1d9c3558796987b 0x310606d81b4987f 0x1cb2621c6c10cd5 0x311634e8697068e)) (q (w 0x1e92623c049029d 0x7c46234c498d92 0x31362db87a89897 0x2da2627c48f0ac9) (w 0x1d1c2b44c51891e 0x17dc6274c538cae 0x30c60698c3098ab 0x52262bc1fd0291))))))) (q (q (q (q (q (q (w 0x1eec5414c598c4a 0x317631a865098b7 0x21c2451cb651145 0x314a62fc8a71316) (w 0x24863b0892112b6 0x256e11c8701154d 0x13ea630c1ef08e9 0x1024630490b9216)) (q (w 0x318e09a83a298c3 0x1cf432b8b790ad1 0x20b44cc87970e76 0x312a416c7611242) (w 0x2e2c5f7492181ca 0x9741c04c65876e 0x31a61e8837a98cf 0x26744524c6b84ae))) (q (q (w 0xe8c066837c914b 0x159a637c3bd18db 0x14ec3cb8c7196b2 0xd141d04c738ed2) (w 0x340668ac50746 0x89c5994ac58e9e 0x31de40887a698eb 0x7dc5c5cb8b0f31)) (q (w 0xa0c1cf4c799012 0x2b4e569879698f7 0x2a9a63ecaaf08ed 0x26944254c7f82de) (w 0x320629980871226 0x29fe53f836f1685 0x1ea2419c833114d 0x2e3c4534c838b7e)))) (q (q (q (w 0x29fe53f8a2c914f 0x160a5c7c6c30f49 0x32163ab857d02b2 0x321e2c1848b09c1) (w 0x3192644c10906f9 0x21340434c6586a6 0x20e641c8874909b 0x18c2437c99d10dd)) (q (w 0xd84047487583e2 0x12f4342436186ce 0x46c3bb83969917 0x323e13e8b32991b) (w 0xaba648c2891665 0x9a43424c9384ca 0x31762478c5c992b 0x325e08b81131569))) (q (q (w 0x323264cc7430acd 0x10641b784711596 0x25443184c9b8756 0x327e1a98b8a993b) (w 0xdfa650c7590d41 0x1f5a651c39d056a 0x17643104ca59026 0xe841a28b74994f)) (q (w 0x14c42714b758746 0x32ae2ff85ea9953 0x32b62a485ad0afd 0x1eaa657c6050afd) (w 0xf545a84cb187b2 0x1dec3bf8a7e96a3 0x308c451865294ff 0x1012451c6350d52))))) (q (q (q (q (w 0xf0c1d0440585d6 0x32d613283a49967 0x32de6468acb08e9 0x13ea65cca9f06fd) (w 0xf441c149119222 0x1f6293807c9977 0x29c653887771459 0x169c2d4854f0c41)) (q (w 0x2dce1e28b72997b 0x1f5c3ea85db1839 0x2db44974c1d8eae 0x7c42c7862d125f) (w 0x19243ad4b6d8236 0x2d642b14cbf8f02 0x21064ca88409983 0x1a478c99511e1))) (q (q (w 0x163240ac9a5102a 0xb02661c5410c1a 0x5e40d7405980b2 0x331e16f8230998b) (w 0x1692664c6f905d5 0x1642665c10f0c16 0x1cf42b34ccd8a76 0x1ff43a787fa999f)) (q (w 0x1ff649589968ff7 0x334622c845b011d 0x1bdc1cf82830e55 0x334e3c287fb0ff2) (w 0x295a5b8c36916e1 0x27fa66ac9f70d5a 0x335666a86b70d56 0x335e2238445011d)))) (q (q (q (w 0x33662ed85d90b41 0xe841cf812d174d 0x2e9e29d8566825b 0x195a66dc12b0b49) (w 0x1e5266ec7470aba 0x6b2660c53b1982 0x184c51a4cdf80e6 0x1dac5114ce1947e)) (q (w 0x177c2004ce38ed2 0x162c3424ce58bba 0x21464c2885099cf 0x33a650a8c271425) (w 0x33ae3c384c50b51 0xc8244bc9a7112d 0x1d1c2b341a7834e 0x168c3a985a899db))) (q (q (w 0x16a64d68aa08b47 0x80442589a51111 0x133c2c64201810e 0x33742b148898c56) (w 0x33be35887969543 0x33c63e486f307fd 0x33ce3e482e307fd 0x1fe267ac6b3148d)) (q (w 0xe822eec5dd0bb2 0x265a67bc78b026e 0x269c4bf4cf99622 0x242627d87211212) (w 0x5c4003881b10f5 0x33ee3e483fe9037 0x263267ec2df07fd 0x1adc3cb498d935a)))))) (q (q (q (q (q (w 0x1a5634a83a499ff 0x6d2680c6450461 0x2dda681c1b1019e 0x26b44644b77816a) (w 0x233e47588ce9193 0x34164cf8ab30cb5 0xab2683c6b314e9 0x123c2704d0984de)) (q (w 0x206640c80069a17 0x30060038c0110c5 0x163a428c851010d 0x1a5a686c53b0236) (w 0x1a0a687c787098a 0x69460c4d118c6a 0x33261a18cc89833 0x2e02659c77f1965))) (q (q (w 0xdbc5f64b818eba 0x30fe3af8c3e97db 0x85a601c6a51805 0x152c65542178b66) (w 0x2d4e3b38b529957 0x33722b6c75f0ad9 0x101c5a14cdd8e6a 0x2ffe3e58bfe9687)) (q (w 0x2a52617c3bb185d 0x1d7c5444a958eee 0x314e3b08c529513 0x4b253fc77914fd) (w 0xefc579412d8796 0x2ade2058ab695e7 0x1cb2689c80b1505 0x20940034d158dda)))) (q (q (q (w 0x207e40f8006904b 0x9a003c823000d 0x20ac01348239052 0x20ae41880269053) (w 0x21a013c837004d 0x212c0434831909e 0x21e4298086906f 0x32a052c8570149)) (q (w 0x2164065484b90b6 0x72644381c88197 0x892427c88d0449 0x223c11248539122) (w 0x2166445822490af 0x89242dc8930449 0x22d419b4225912a 0x13ee48784fa866f))) (q (q (w 0x151a443c91b0a8d 0x24dc2eb4547923a 0x222e4b986ea8baf 0x1baa446c96f0dd5) (w 0x263c3a646eb92e2 0x22464c9874c911f 0x32a3a6c9910e99 0x26b442c40cb935a)) (q (w 0xcde4d6833690b3 0x22322ebc9ad0bad 0x262c481488d935a 0x22564c589649127) (w 0x214a415c98b1055 0x262c44548539316 0x22d64aa89049117 0x292481c9551265))))) (q (q (q (q (w 0x26a446540a592aa 0x20a64d488289197 0x213a425c9a91095 0x26a4447484f9352) (w 0x24064ce8900911f 0x22ca42bc99d10ad 0x23ac45448b391d6 0x9e47580269153)) (q (w 0x8920e4c8eb0391 0x269447a422591d6 0x23d64d2894091d7 0x25f243bc9a510ed) (w 0x269441b4905934a 0x211e4d38846906f 0x234a42ec9a710b9 0x269c47748d3934e))) (q (q (w 0x243e4d3893891df 0x206248dc9a712ed 0x269c5ee4819934e 0x221e4d38886923b) (w 0x217a47cc99511f1 0x2654432485f932a 0x22764ca889c90cb 0x207a499c9851305)) (q (w 0x2524003481f930a 0x21e4a48086800f 0x151a27dc94909f5 0x237c42145479292) (w 0x212646f88489087 0x21fa434c8df10d1 0x237c46c487f91be 0x209646f882491b3)))) (q (q (q (w 0x343246fc7bf1955 0xdbc5a149378eee 0x250635b8c2e9273 0x29fa4a4c75f18e5) (w 0x1e245794955880e 0x25be0c1800e92cb 0x1a6e34d87510d3d 0x25c62ef87cb0805)) (q (w 0x1534093817f01b1 0x25ce31c898c824f 0x25de3e5896f0801 0x160a4bec289001d) (w 0x1d6a4c1c5250a42 0x1e1c26449858c86 0x17aa4c5c5a30b4a 0x33cc281498f8f96))) (q (q (w 0xb7c67d85029323 0x1c9c32386fc9327 0x2676413894a932b 0x4f24d2c7570afd) (w 0x1a5a09ec1d301a6 0xdf24d3c7810e4e 0x14c405249a987aa 0x1ce41f949ad80d2)) (q (w 0x9ac1638a7f872a 0x38c64b4af386de 0x1240a7814d135a 0x1dc41ca4b43875e) (w 0x202c1328a6717bb 0x1b0c26287a50d3a 0x19245798b4314a2 0x21bc5308a5d0ef6)))))))) (q (q (q (q (q (q (q (w 0x2b3464d8ac91192 0xd4c47088e511ce 0x290c20c8c6103de 0x43400782191352) (w 0x102c4e383af06de 0x8d41544c2f93c2 0x1245a18c7384ce 0x299a67dc3af1957)) (q (w 0x1e94087880b17da 0x33ec52886c3171a 0x2974579877b0aa2 0x232443788a514c2) (w 0x239c5668c9b1592 0x7bc1a988e111ca 0xebc1b7841918c2 0x198c1314cfb8816))) (q (q (w 0xf54408837b0fb6 0x3467d8a4316a2 0x27844fc89c7185e 0x8f41584c2f941e) (w 0x43c132821699f7 0x34363b88bed072a 0x2bcc2d98cab14a1 0x232443788a514ba)) (q (w 0x23944738c9b1592 0x31840f7835311c2 0x32ae20583af0832 0x11841b5c08906d5) (w 0x121c24487bb0676 0xf54408833b8fae 0x30bc6558a4308c3 0x299451089e1141e)))) (q (q (q (w 0x30be51989c713f2 0xe5468bc73b109d 0x325c13382350596 0x28345188af306de) (w 0x53c01e80490086 0x2b24464886f0292 0x11d447088e311ca 0x11ec55c814e9a33)) (q (w 0x282451883530092 0x7bc68ccd190832 0x34764e78d1b81ca 0x1edc2b385fb1221) (w 0xfcc2ea87310e86 0x209464b82c707e2 0xfc608980e506de 0x202c264868b0f49))) (q (q (w 0x316c50285a70eb6 0xb2c0078bf30aa2 0x1143be83f10432 0x53c4fd810f007e) (w 0x2aac4378c8d0292 0x238c4728ac91192 0x318407281ef11c2 0x26ec501836f0832)) (q (w 0x34744f789f313ee 0x10242068a088bab 0x2b8a2eac5d51a3b 0x27a2571c6bd0c82) (w 0x1df453545d58baa 0x1cec42b4d1f8ef6 0x99c11a82cb072a 0x2b241b78af3192e))))) (q (q (q (q (w 0xf40a488e11192 0x2394437814f0086 0x7bc072835308f6 0x1b0c68987a490af) (w 0x2b341ca8a390ee2 0x1c041844acd83de 0x127c485823d0592 0x159c2b485fb0be6)) (q (w 0x23b456687370e96 0x325c40e881504d6 0x44c1a980e5099a 0xb2608d8a350efa) (w 0xb241b882671599 0x2b2442b8a350efa 0x238c55588af11c2 0x46c0a78043007a))) (q (q (w 0x11ec472886f0292 0xb2607281ef06a6 0x8d43d286a30555 0x28fc64b877d1016) (w 0x10942108391146a 0xf445282c90832 0x52408d814f0086 0xd4c23d88e510de)) (q (w 0x3a164c0e503de 0x8645c685fb8aa2 0x106449c83f114fa 0x46c1648a3d14de) (w 0x52401e8043021e 0x2324555886f029e 0x11ec47088e311ca 0x24e60f780e506a6)))) (q (q (q (w 0x202c34b8d150cd5 0x3c2788227050e 0x85c3d287590aa2 0x43c3618b8d098a) (w 0x284450a8d1f0076 0x3234612814f0292 0x23844728ac910de 0x28241b7841918c2)) (q (w 0x3940f789391432 0x1a45ab4287939e 0x24e60358b5689e3 0x2b7c165827114fd) (w 0x45c278893907e2 0x2aac4378149029e 0x239456488c91102 0x3940f788e111c6))) (q (q (w 0x26ec1b7841918c2 0x133414389ef13e6 0x202c68689ec84e3 0x279c68f86c30f4a) (w 0x2b246468c2513c6 0xdbc20c847311c2 0x27ac4dc89d506a6 0x175413889d713b6)) (q (w 0x275c20389da84e3 0xeac4dd42879a3a 0x8f453944f18752 0x1a8c36186c90562) (w 0x1e943618a148bab 0xa1c27882709273 0x28b42fb8afe84e3 0x9c45144a3f9016)))))) (q (q (q (q (q (w 0x21542614271985e 0x2b363a787d694ff 0xab25abc3d51481 0xfc2686c267046a) (w 0xaba1f8cc970856 0x345664b826b069a 0x327268ec3d51495 0x20445254c9d90de)) (q (w 0x52c45e8bec9a43 0xabc13785d49a47 0x34743d445d58d46 0x99c64b4d25959a) (w 0x23241ca8af31a4f 0x10c01e836f1592 0x34966908d249a53 0x2a02695c2c71569))) (q (q (w 0x206a138c2711a4a 0xfd43f482cb0ba6 0xdbc3b887b517e6 0x18bc2f786189a4b) (w 0x207429889450c62 0x31cc696c117192e 0x37c07381171a4a 0x2bcc0fe8d19029a)) (q (w 0x21bc4528953191a 0x239c56488c91622 0x12423988e111ca 0x276c4ef836f0832) (w 0xd4c14383af1a36 0x8d41658d1698e7 0x10641f88d2904ce 0x10c08d8a3506de)))) (q (q (q (w 0x21bc0a78149007a 0x238c47288c91556 0x3940f7847b11c2 0x326a1f8c353075e) (w 0xfc44ed89e303fa 0xd4c1438c730b66 0x1cbe3978cce87e3 0x53c0a48d290bee)) (q (w 0x238c4728aab10de 0x3940f7847311c2 0xfc451e89eb0832 0x31ce1d7828706a6) (w 0x291464dc3d50675 0x2adc2158af2999f 0x18c403484d71a1a 0x20cc4a881a10aca))) (q (q (w 0x2b2446488811556 0x21ac436887110de 0xebc52080491896 0x135e0f885f701ca) (w 0x34346918af3192d 0x121c3518c5b082e 0xebc1ea87a70fae 0x20cc0d0806900d6)) (q (w 0x21c456488c91102 0xebc0a7886b10da 0x2ade0f885f701ca 0x2adc0248b570675) (w 0x1f5a19dcacd09ae 0x348419d4ab798b6 0x2b362308a2e8677 0x2ada5abcc9b13b9))))) (q (q (q (q (w 0x1ddc2fb8b6d0c26 0x184c5b64c9b8a76 0x16cc64d8cce96db 0xcee5668b570676) (w 0x1dc4522853b16d9 0x17dc26b8a4f0b66 0xcec408880b13ba 0x20445ab433b959a)) (q (w 0x2b3419d840b13ba 0x135e1358d268677 0x30bc639833b1501 0xfca19dc271139e) (w 0x105c41b881505a2 0x28b424f87f911da 0x1cdc3b0895518b6 0x182c309850d0e62))) (q (q (w 0x18b40d085650ace 0x28fc08a81190c62 0x16cc51185f70a76 0xf40248043143e) (w 0x21bc4a9814f0292 0x239c46488811556 0x11ec47088e311ca 0x3941da835303de)) (q (w 0x118450e42d18816 0x26fc50d89d905a2 0x9c4617833b1456 0x21bc08d8c5685a3) (w 0x31842d988e51422 0x282414384191a36 0xcee1d789d701ca 0x281c19d84611415)))) (q (q (q (w 0x30bc1688a19137a 0x13642b242d184e2 0x16cc4fb85f70c62 0x254c646814f13f6) (w 0x239c5648aab10de 0x318447088e311ca 0xdbc278841903de 0x27d24aac9bb01ca)) (q (w 0x2754501895508c2 0x9c416889f313e2 0x1c542814271985e 0x1f6c3de87bf05a3) (w 0x1cbc1ca49558fae 0xf402185f709ae 0x2aac072814f0292 0xdbc4708ac911c6))) (q (q (w 0x106463088e510de 0x27a4278872f83de 0x28fe53189cf1476 0x2fb4527c4d70729) (w 0x10bc3b8836f075e 0x9c61c28270959b 0x2aa2486c3531219 0x2b246124b578466)) (q (w 0xfd446588e296db 0x30be1a9840708e6 0x6c445780630621 0x30bc239816711c6) (w 0x285a64dc353080e 0x24cc3904ccf921a 0xb3c0b8887d1267 0x101c6178bf30ba6))))))) (q (q (q (q (q (q (w 0x168268bc7b50316 0x8f464d4d278eb2 0x2d1c3d786ff1396 0x5c25a3c7d70fb6) (w 0x184c30780c316fa 0x2fb43f48c2f038a 0x202c4e987710f6a 0x30944e68b4713a7)) (q (w 0x11cc4708ac91622 0xd4c203836f0832 0x27360c589bd1382 0x2c443f38d170fd1) (w 0x285c48688e11192 0xe54089811704d6 0x10641b78c2517da 0x23846674b478ee2))) (q (q (w 0x1ebc62d8b471592 0x345a5a3c4190fae 0x1f9c3f48113022e 0x30943b887b517da) (w 0x10642038af306de 0x23245888a83142e 0x202c66788e11592 0x2d1e2788419168e)) (q (w 0x30c0de823b1a49 0x1bfc6178bed1936 0x1f5c3ed87af18b6 0x2b24203836f0316) (w 0x24344708b111192 0x2c444e98b7d8832 0x26f448688e11592 0x13c41b78419168e)))) (q (q (q (w 0x9c61388a3b0316 0xd4c4f08b4314a1 0x21bc4738d1b13a7 0xa1c5648af311ca) (w 0x106448688e11192 0x34a42ea4b4383de 0xd4c14387a51686 0x323468f88e5114a)) (q (w 0x24344708ac9184a 0x32aa2eac41906de 0x45c69285d507e2 0x2fcc5f682cb0226) (w 0x2b241b782870ee2 0x24344708b111192 0x34b44ef45d58832 0x99c0898b4313a6))) (q (q (w 0x23944378395072e 0xdbc64688e712a6 0x23241438ac915e6 0x7f420c890d11c2) (w 0xb2c5a189e893a7 0xdbc4e9873907e6 0x243447088c9050e 0x215c4f349d38832)) (q (w 0x1e944e986c314c2 0x30946468d1f050e 0xdbc48688e11592 0x27822eac5d50832) (w 0xfc62ea83f11956 0x32346128d1f1271 0x3944708d191592 0x283c0f78c610676))))) (q (q (q (q (w 0xdbc14383f113ae 0x4427889cf0832 0x85c530433b84e2 0x34943978b4314ba) (w 0x43c089811704ca 0x2fcc5f683950596 0x2c4446482870ee2 0x23845648c25191a)) (q (w 0xfc620c836f199e 0xfc44f6872f14cd 0x1cbc50743f19016 0xcec4e783f113ae) (w 0xcee138801109e2 0x31cc07282c91a31 0x282451989c103de 0x13c4143833b13b6))) (q (q (w 0x1e8c01783828593 0x27340828b7d036a 0x28ec2788b47137a 0x342a138c2710592) (w 0x12ec02482c98d6a 0x29d410b85a314b2 0xcee3898a6d14f6 0x1f643ab85a514d9)) (q (w 0x24043f4860b0676 0x347c47088e51622 0x21c444984e08677 0x39c52c814f0922) (w 0x29b453d84d7042e 0xd6414d829914fe 0x298c19d81fd08f2 0x43c08b826504d6)))) (q (q (q (w 0x1dc43da8bed072a 0x10641b78c25191a 0x52210bc80b1506 0xcee0b880bd0226) (w 0x15440d78b010b49 0xb5c10c800f01ee 0x21f419d83fb0dce 0x1df40438851115a)) (q (w 0x11e41ac835114da 0x7f430986170c1e 0x1ed43f387e90c16 0xdbc0c583850ee2) (w 0x23844d88a830832 0x2b2446088cb10e6 0xbbc10b88bf118a 0x2ee400742179016))) (q (q (w 0x1e8c1f8cb990677 0x4140da4217842e 0x13c44aa821700ee 0x9c451f8a3b139e) (w 0x21c4c38720842f 0xfec19786e704e3 0x1e922eac7b50fce 0x215e361872f8b66)) (q (w 0x41449cc0f7001d 0x2e644e0c37d137b 0xe1423183e5147e 0xb2c1f949cd842e) (w 0x10c6948c970e72 0xdbc62b814f007a 0x101c20c8ac915e6 0xdf24e9c1fd1192)))))) (q (q (q (q (q (w 0x23844e98a3f81b6 0x106448688e510de 0x274427889cd1432 0x28f41c2846307ca) (w 0x25542304217842e 0x2736387850289e3 0x34844aa49d38e2a 0xe142308a4a947b)) (q (w 0x14fc2b34461947a 0xd540348310947b 0x14fc08980ca95e7 0x2d0e01e82ac8197) (w 0x2d1e165863d10b1 0x325a10bc21708c1 0xebc0a781490086 0x10c0fd814e88c3))) (q (q (w 0x183c30b8b3496fb 0xb5c0b883fa985f 0x21c42888ad10fa 0x326e40687d698e7) (w 0x1a6210bc2171501 0x123c6294cab8d86 0x16cc6244d0b8d6a 0x345e31a86849893)) (q (w 0x34663ba826f0d52 0x346e41888f90981 0x34962d986c30f55 0x30ba5dfc76f177d) (w 0x31d2694c5310a5a 0xcc3318263001a 0x34b62fa891098eb 0x89c3354d2f8bde)))) (q (q (q (w 0xd1c396828d0dda 0x13143208c270d2e 0x34ce5df8a229a63 0xdea69ac25d06f5) (w 0x16cc3d54d378786 0x2c0864d398d92 0xf0c3d54d3b801a 0x190435e866a9a7b)) (q (w 0x35063da8bbe9a7f 0x159a6a1c345051d 0x351e0728d458bee 0x4de09b86210b41) (w 0xd146a4c227051d 0x353655585649a97 0x315c2c7892b10d5 0xfc44f44d4f8a76))) (q (q (w 0x239c1f8cc61199e 0x36c0198c4710e6 0xf0c1da8d3706fa 0xed41f84d5183fa) (w 0x354e2888c2e87e3 0x194c5be871b0e3e 0x21bc3f487e718a6 0x23945888aab16ca)) (q (w 0xcc1f888e111c6 0x34dc1be823301b6 0x107c3da83c3076a 0x18d43b0876d0d52) (w 0x349469c8a7b14ea 0x354452c83c30efe 0x292c6a8ca83083e 0xfc412d837a9aab))))) (q (q (q (q (w 0x2efc4db8aaf199e 0x1ed420f8d5514da 0x292c54183b50786 0x20444058a3b1452) (w 0x4ea1f8c217139e 0xe8c0ec8ccf819a 0x1bb43954d55873e 0x356611e86529aaf)) (q (w 0x356e3da841f177d 0x1f6c69b8c7506f9 0x1dfc1e187a712aa 0x13c62788a1c98eb) (w 0x4341d18c310361 0x98c294800d044e 0x1efc33180330e2e 0x1f5c69b837d0f7a))) (q (q (w 0x1dfc1e187a70fb6 0x1eec6a88a3a9863 0x2aac6274d518fae 0xd4c50b4d5d90da) (w 0x28a46a88c749abf 0x25546184c75939e 0x2482278cc7509e2 0x248607285f71aba)) (q (w 0x30c629988171225 0x85e10b83f109e1 0xfc621384291061 0x340a278c4c10b19) (w 0x93c007850300f6 0x1efc334866b006e 0x1c4c3ec87550f7a 0x4de09b85a698eb)))) (q (q (q (w 0x1c3c38a8baf0fad 0x1dfc1e487a6975f 0x99408783a49a07 0x121c22383609aa3) (w 0x107c63043618912 0x85e10b8a629abb 0x35863de870d0fb1 0xdb6046808906d9)) (q (w 0x1fa26b1c76f14dd 0x17bc2b344338866 0x85c5404d658a7a 0x359e299862e842f) (w 0x1dc408d86131a9d 0x35ae12d83829ad3 0x35b65f688bd18ad 0x28026b7c7190d31))) (q (q (w 0x33744c64217842e 0x10ca6b8c2370c72 0x35c26b9c7b50c2e 0x6ec3f44d7186ea) (w 0x143c24f4d758372 0x206429f85670ad2 0x35de41b884d11da 0x10ce3da81c50865)) (q (w 0x14fc600cc010249 0x10541fc4d798a76 0x8761ba8235043a 0x14f42f7860f0bad) (w 0x35f63ee88129af7 0x17242b34d7f88c6 0x7140a44d818a7a 0x7e423c4d8383ce))))))))) (q (q (q (q (q (q (q (q (w 0x10cc0a44d8586b2 0x1f62219c7b51aea 0x20345414d878e26 0x11ca6c5ca4b1b13) (w 0x52a6c6c3510836 0x127c000803d024a 0x20dc42888ed10ce 0x79c20e84749b1f)) (q (w 0x364e439814e9b23 0x34c26cac34b0555 0x175a698c7870d7e 0x14f40b785f31b02) (w 0xdd41bb88188baf 0x247437187e48be7 0x159c4c685f50c4a 0x27026c0cd651622))) (q (q (w 0x20645148219077a 0x30942ea49c1959a 0x27a26ccc42f1b2f 0xd7415549c19382) (w 0x24726cdc2cb0442 0x314c24a86530e02 0x9a45248c27148e 0xfe4112841504ca)) (q (w 0x89610e88a91b36 0x213c63a82cb1415 0x1a8c359829d148e 0x29044ee8a45044a) (w 0xf440c821d1382 0x366409289410296 0x1d1c29d853f02e2 0x2d944648ac91b02)))) (q (q (q (w 0x7c44cc8aab1aca 0x21e441b88d1116e 0x1ed44288867109a 0x2c444d188390866) (w 0x1d943af8795132e 0x1c6c278421d8776 0x126448e8d8f0fca 0x20642fa86250922)) (q (w 0xdd41bb85670ad2 0x23e410e874b06de 0x1ed4495884d1062 0x2c444d188390866) (w 0x26645558d65132e 0xeec3af87650f2a 0x207411a830a843b 0x125c2898511082a))) (q (q (w 0x21f443b882111a2 0x17541f9817110f6 0x15942b3874b0a7e 0x1c7c197871d065a) (w 0x10c43f487e70c4a 0x22cc46481f1043a 0x268c41c84330f6a 0x2aac6b289971622)) (q (w 0x1d7c3b287951332 0x18dc48e421d8776 0x35dc2b4898d092a 0x89642680050a7e) (w 0x26343f2867d0981 0x49429d86130b1a 0x219c6b2892b044a 0x2c4441888f910a2))))) (q (q (q (q (w 0x8963da884d0be6 0x17d42b685070c61 0x218c43c891d02e2 0x1d7c6b280c3024a) (w 0x159c4128d2c882b 0xfec3a5837506ee 0x3504197871d082a 0x2b3411284310fce)) (q (w 0x311c0a4814f007a 0x23245648d65043a 0x10cc3da89a112a6 0x265c58889a31072) (w 0x1d943ca89991556 0x20e45be875f0776 0x1d7c3b287951346 0x143c2b4421d8776))) (q (q (w 0x35fc10e42258ace 0xdd440e421d8f1e 0x18dc30c898d022a 0x2474299849f0c5e) (w 0x10566b28569044a 0x14fc0928419149d 0x247224bc74b0a76 0x125c11284150f6e)) (q (w 0x23b4489894710ce 0x20dc42688511062 0x265c0fe8ac91aca 0x53c01e8c4718ae) (w 0x254c0fe89a31072 0xeec3af87951342 0xd4420d8478882b 0x362c0fe8415092f)))) (q (q (q (w 0x1d7c3ca89a3155e 0x25cc24f44158776 0x205c41288ed06ea 0x1ba44c644f19222) (w 0xb4c1fd45f39192 0x2474374c3750f6e 0x14cc48b8915103a 0xf4317862d0bea)) (q (w 0x70c0e28111037a 0x7a46238149029e 0x232441c8953082a 0x1e544cb89a31342) (w 0x10563af8d650776 0x251c29986190c5d 0x125c41b88511226 0x26845578953092f))) (q (q (w 0x254c31748779346 0x245447386190a66 0x23b4477847911ea 0xa9c6c7849f0836) (w 0x53c43b87990d66 0x21de0fe83bb188e 0x26844a88bef092d 0x21dc439886f11ce)) (q (w 0x21de0fe83bb0ebe 0x21bc4738951092d 0xf4248814f10e6 0xeec6c581fd10ee) (w 0x15a43b587691aca 0x1d7c20a873d044a 0x194c478849e892f 0x1f6429986ff122e)))))) (q (q (q (q (q (w 0x360c15082a70c5e 0x254c23c8c47029e 0x2684557883916ca 0x21de0f489a31332) (w 0x20544a982d310b5 0x444151829d0c5e 0x7a462b814f1b06 0xfbc0e2884a8547)) (q (w 0xb4c23a862f102a 0x21bc44688e712a2 0xa8c435886d10e6 0x205c48a87250a66) (w 0x23b447786ff120a 0x2fbc359849f0fb2 0x316c3af88770f32 0xeec0f4841d010a))) (q (q (w 0xfbe3898a748547 0x20563ec8725942e 0x53c43988e7121a 0x1074151803d0932) (w 0x362c0f48c5b0776 0x1d9c2b48225092e 0x1cfc39c873b0e7a 0xa8e3af8d65082a)) (q (w 0x105623d84071029 0x362c0fe814f054e 0x20e44d087990d66 0xa8c4948835155e) (w 0x1592151cc5b0776 0x105224bc5090a0e 0x1e643598d8b06b2 0x2df443988e71342)))) (q (q (q (w 0xa8c62d83bb03f6 0x279210ec217043a 0xa8e12e831b036a 0xa8c5068ce91421) (w 0x1cec3b487670ca6 0x285a20ac2330dfe 0x20646b882a38546 0xac41328049082a)) (q (w 0xe0442682330556 0x106c1f6841d0fb2 0x1d7c5c58479080e 0x39c06f80e501b6) (w 0x22a4557899718b6 0x1e644cc8b651346 0x194c15144158776 0x20563ec83810dfe))) (q (q (w 0x18c2151c2a30fb1 0x125424789170a66 0x35c432d881d0abe 0x205439d87410546) (w 0x1f641c086ff0466 0x2d944a9841506a6 0x1e644cb89991342 0x316c0fe83bb0ebe)) (q (w 0x36c07280df01ce 0x20561518380882b 0xc441514835880e 0xe0403186ff0466) (w 0x22bc4f481b50fb2 0x2052151c47b11c6 0xa8e41a82a306a6 0xac4188c2330701))))) (q (q (q (q (w 0x10c1ac88a9102b 0x1acc3cc84151346 0x36c1dd81fd0546 0x18b2151cc5b01ca) (w 0xef41be44158c22 0x282c18d81b4906b 0x362a425c9dd0702 0x18f434242a38546)) (q (w 0x1e3c231881290b7 0x17bc31648778fba 0x22365668a2890f7 0x1241564905906a) (w 0x270619687e692e7 0x36c3c789051025 0x265c56487dd01ce 0x1d941dd875f0f2a))) (q (q (w 0x1f6403d8bb0920b 0x212c50581b5149f 0x17cc484484b93ba 0x10bc61281670fce) (w 0x27a451481af06de 0x156c2fa884b106a 0x28c31786310c1e 0x2b243da80db06aa)) (q (w 0x29b2041c0831622 0xe5408d8265184e 0x29ec514836f085e 0x204c41a8a5914ea) (w 0x205435986b70d5a 0x10c0fd814d0106 0x20e44a98877120a 0x268c4d08ac91152)))) (q (q (q (w 0x1f743b28795132e 0xeec3af878f0546 0x2432041c0e501b6 0x20c10e42a3883e) (w 0x4140074083842e 0xaac00b82ae843b 0x20560918bec8be7 0x212e1268c370a05)) (q (w 0x21de20481f708e9 0x273a482c2330555 0x7e40a740838106 0xef41bd4bef8086) (w 0x31d611b8652986f 0x33a621b84351099 0x282a041c0831475 0x30f44ec4d2d92aa))) (q (q (w 0x1da45fa4c3d8a06 0xb1c036830a9ae3 0x24444268849069a 0x159c2f78b7d123a) (w 0x125424c87470c6e 0x22cc11e8c530ca6 0x265c588843316ca 0x266455589a31072)) (q (w 0x1d7c1dd87650f2a 0x29d437f8baf142e 0x1f5c3de87bf15da 0x10c42ea48498fb6) (w 0x2474278884d02da 0x12643a487470c6e 0x300c3298af3092a 0x8f42058d0b18a6))))))) (q (q (q (q (q (q (w 0x21242eb82d1142e 0x1ef43df8aed14ea 0x23243ed87d70dfe 0x10cc3da8b651166) (w 0x268c41c89971622 0x1d943ca89991556 0x53a168c75f0776 0xac20f6c04303da)) (q (w 0x2b340a184f186aa 0x292c41a8c3d17da 0xe0450b82330546 0x1f5c5d787bd0f7e) (w 0x39456487db01b6 0x2abc4cb82d101ce 0x1d943ca89a31152 0x29d2168c3bb0ebe))) (q (q (w 0x1ef43df884995da 0xb4435987db0fae 0x20c10b8a3b156e 0x7f423a4083939e) (w 0xb4630587e8842f 0xe7a041c08314c5 0x2ade3c283bd0892 0x44606f81111859)) (q (w 0x1a0a576c42d072d 0x35441574baf84da 0x1ed41b783f4987b 0xb4c24a87089aff) (w 0x2aec6034d818cae 0x1ee411289109b1f 0x19ba6ccc7430f6e 0x12fc3424d9b8c8a)))) (q (q (q (w 0x367e322800e9b3b 0x20c261ecc3d0299 0x135c1cb4da183f2 0x99c1554da3872a) (w 0xf461c4da5846a 0x2f8261ccda5103a 0x153c3ad4be18f0e 0x36a60418a009b4f)) (q (w 0x36ae32086bf0cd5 0xab263ac63918e9 0x7e423d4dad8286 0x1c743f341f986b2) (w 0x13ee27d89788e3b 0x1f9a6d7c8bb06b9 0xdbc6124db1885e 0x126411f8c529b67))) (q (q (w 0x1a62629cb651556 0x36d63c486490512 0x11ca6dbc8ab1099 0xaba6dcc351084e) (w 0x12ec2d54dbb8722 0x242c31c881c9b7b 0x37063a386849b7f 0x2bb61b7811715d9)) (q (w 0x194261ac36f1869 0x9141564dc38c6e 0xccc19682aa9b8b 0xddc29f888e9b8f) (w 0xdd431c888e9b93 0x6dc0e2862c9b97 0x373e67c87e89b9b 0x36aa6e8c6371ab1))))) (q (q (q (q (w 0x29d452c8a7b04ba 0x35ee0b78d7a9b57 0x20c22a9c5530eb5 0x24e2215c42d0856) (w 0x34dc1be825b049a 0x374e06d85689273 0x3232590c80f1641 0x10bc1b78d4115ea)) (q (w 0x375e371898c9bab 0xe026ecc3c306fd 0x15445c64ddb81ee 0x1dfc69e4ddd826a) (w 0x377e10e89d89a7b 0x1d6a19dc33b13ad 0x98432f810d158a 0x1af41ea8d37106a))) (q (q (w 0x1df469c465f8efe 0x378648188c49a73 0xed407281ef188d 0x19443a385629bc7) (w 0x2b463bf8ad09bcb 0x1a5c6f3c3470519 0x1f926f4c77b0d3a 0x1a026f5c76f0c26)) (q (w 0x21bc4a84ded8e32 0x37c613782ae9bdf 0x19b46f9c7590b01 0x40c1c04df58952) (w 0x30943a5858c9bef 0x25a44b388c71206 0x1dd413783a90d0a 0x30946f0858c9bf3)))) (q (q (q (w 0x1abc6fc87490e8e 0x1cdc5b64df98eea 0x8f461188a31142 0xdc41b9881896db) (w 0x46408a8ab49bf7 0x37f61e083a2822b 0x1f9a6e8c7011ba1 0x38c0a74dff8e8a)) (q (w 0x22544614e01807a 0x215642a84be9c07 0x18b2702c73d1a8d 0x21cc4a981491996) (w 0x1a0413688549997 0x23e448548558d06 0x2132704c4bf1c0f 0x432705c06f108e))) (q (q (w 0xf243d44e0d8066 0x201c10b4e0f8efe 0x384611682ea842f 0x37866468de1126d) (w 0x3842709c1790801 0x2de432d4e11867e 0x1d8424786b5189e 0x206447b84be96f3)) (q (w 0xd141a387f69c2b 0x385e1ec8b82868f 0x38663be85af15c9 0x11d2658c6cf1961) (w 0x38762118e1b83d6 0x160a70fc5bb0b01 0x1adc63c4c0b9816 0x388e320869c9c43)))))) (q (q (q (q (q (w 0x32426f6cded0fe9 0x202c3d44c91801a 0x389e1e1837c9c4b 0x1241588c5f0299) (w 0x23942384c5f8d6a 0x38ae1ec8bd89c53 0x259a716c80b0fed 0x2b2c23c49679206)) (q (w 0x37e625e8df89c5f 0x1d6a718c1f10291 0x312a719c7790f76 0x255271ac9a31072) (w 0x2a62594cb6b1652 0x1df43974a9981fe 0x2dae3df8b4a8e5f 0x122271bc7d70fb6))) (q (q (w 0x1c5a71cc20d06d2 0x19cc3694e3b8a02 0x38fe225872a9c7b 0x159a587c1fd161d) (w 0x25545044e419556 0x1dec2dc8b8e9c87 0x1efc2ff87d6971f 0x391e30587f49c8b)) (q (w 0x39263bd86c50f4d 0x392e3a5873d1b45 0x2efa726c4bb0b25 0x2c44727c58f0e86) (w 0x201c10b88e11256 0x32343a5858e9ca3 0x17fc2bf4e538236 0x395e323875a9cab)))) (q (q (q (w 0x11e272cc0fb06f9 0x123426e4e5b83fe 0x397e3d98b349cbb 0x482730c5490af9) (w 0x14ec2c64e63818a 0x397e3d88e5e9ccb 0x399e41b884500d9 0x168c65e81dd19ed)) (q (w 0x240c4d88e4e997b 0x12e267bc8c51182 0x33409c4e4f8a3e 0x39a62d385a103b6) (w 0xe924b3c9670b25 0x1e4a735c7890512 0x96c0074e6d875a 0x24be497858c9cdf))) (q (q (w 0x1eaa090c0bb0241 0x253a738c5b30d9e 0x1b1434f4e739c82 0xa401982be8d3f) (w 0x11d455c814c9ceb 0x39e62dc87aa9cef 0x39ee21384291669 0xf3473ec6cb0f4d)) (q (w 0x32740a74e7f8efe 0x3a060e683a0993b 0x2cd26f6c60b1bd9 0x18aa306c6150c1a) (w 0x203c3d4492f925e 0x7fc23d4e838ef2 0x1af43d54e8586b2 0x7fc59a4e878ef6))))) (q (q (q (q (w 0x11cc23d8e1d0842 0x39c63be8e709d13 0x2cd2745c0fd0b09 0x37ec1cc4e8d8a0e) (w 0x3a4606e881c9d1f 0x20e44548dbb0299 0x39c40c4dbb875e 0x3a560a58e9381be)) (q (w 0x15fa74bc0db029d 0x2c6c73481db194e 0x15242d7877d1c32 0x1fa45a0862c9d33) (w 0x53441c89b69683 0x213274dc1fd177e 0xebc7254e9d9bf6 0xe643a486849c97))) (q (q (w 0x24d449888c7112a 0x380c34249318eea 0x16443a587470732 0x1dd408d84bd1262) (w 0x380e1ea8e829263 0x3492741c6c30b85 0xa540a54d258ef6 0x9ac1338ab49d3f)) (q (w 0x3a8638d8b34956b 0x1fec3e18e490e55 0x2ea42438c170ff2 0xd8c1ef8779101e) (w 0x16bc2bf436986d2 0x16bc3d54ea38a92 0x3a9e55187969d4b 0x1a0a754c7451919)))) (q (q (q (w 0x3aae612826f0e92 0x1e4a6e0cdc10b19 0x18ba756c7670d5a 0x128204cc09d0132) (w 0x38fc3fa44a18032 0xcf271fc5d90bba 0x1e1424384851d02 0x8140474e818892)) (q (w 0x3abe3238698840b 0x20c2102c20d0409 0x18c431680a3038e 0xf2c5ca4eb18656) (w 0x2a8e5518652972b 0x1e5a594cb291411 0x18aa759c2ab114e 0x36fa75ac5f10c1e))) (q (q (w 0x183c3164dbf8c6e 0x2a8c3cb4eb78be2 0x194275cc73f0e92 0xe6275dc5690e8e) (w 0x102c1fa4e9f9d3e 0x3afe1e98b629d7b 0x369a760c25106f5 0x8c26d3c7c50f06)) (q (w 0x373a761c341068a 0x1d941d68c07084a 0x31b61418c6c9b9f 0x2ccc0aa8a9f1729) (w 0xa0c1d186c50f56 0x1a7c3f9896482ab 0xe7c63681550b3a 0x1eac72482830746)))))))) (q (q (q (q (q (q (q (w 0x92c00741558d8a 0x1fcc396425984b2 0x39241418647073e 0xaf405882be8b3b) (w 0xaf614483a28163 0x311a0e9c1d30275 0x2efa15fc1fd076a 0xeac514469f900e)) (q (w 0x2e5657a8bbe92cb 0x2a0a636caab174d 0xe245df4ec5901e 0x184c4958b1117ea) (w 0x39cc31643898ede 0x3b1e30b87e89ce7 0x3b263b88ce9109a 0x3b2e3bc880b0f4d))) (q (q (w 0x1bec766c34105d5 0x2b9e573857e9d9f 0x2aac5fa8145174d 0x18b44a6894f1256) (w 0x3b464898532828b 0x3b4e1d38e7114d9 0x1d844f485f70289 0x95c0078a7501ee)) (q (w 0x34dc1be824904aa 0xe9c2dc8a631452 0x3b4c309876f1002 0x28a20a2c3ab03fa) (w 0x1b3c1d581451a7a 0x5166908d13139e 0x2b3c769c7791505 0x1d846364ed58d9e)))) (q (q (q (w 0x17b406d8a75125a 0x1f5c4d48c6b126e 0x29b45148a630c26 0x1eb42dc8ad11ce2) (w 0x1eb63678acf0e9e 0x292a496c5ed0fad 0xe9c76a89cf0f5a 0x25944e747ad828a)) (q (w 0x1b3c0a287ad15a2 0x1eb620b8b40828b 0x1822636ccc90ffd 0x17dc7394ed58a02) (w 0x3b5e3b08e7383ee 0x1db4213871f0fcd 0x74e06981d29db3 0xdfa76dc2830745))) (q (q (w 0xe7a76ec0db0466 0x12da76fc28108b2 0x3b862c0857f0a3e 0x187a771c54d1971) (w 0x2cec30f4ee583ba 0x140437686090fea 0x1c5a773c5250ef2 0x2ea471c8ee71706)) (q (w 0x12242428525039e 0x39f41b48be30fae 0x31721b4c7bb0ef2 0x259c3404c5d8ec2) (w 0x259e3ba84bd0236 0x1a042c987191c8d 0x334c0ed8cce9c73 0x334e3bc8edf1966))))) (q (q (q (q (w 0x170a723c0f90b85 0x9f4723800f0216 0x334c22d8ccf0746 0x1fd2669c7790f52) (w 0x140437ac6f50c3e 0x4ec06a875b0c9a 0x9241cf83a308b6 0x39f4669837f056e)) (q (w 0x1de43dd8e490f4e 0xe8c15b8d3699a7 0x1de43d487a70b36 0x1cac37687d49c8f) (w 0x1eec3fc87f50692 0x334e6698e471dbf 0x1224242844b0409 0xeac6698a28840b))) (q (q (w 0x1de44e781451496 0xda41d3880b1c92 0x16aa1b4c80b074e 0x7641cf4cd397f2) (w 0x1d0c2c64e478746 0x195a773c6130d3e 0x2a9a774c48f0ec2 0x2d02775c48d0926)) (q (w 0x14c42724eed8e86 0x1a9c31a8c8a9ddf 0x3bc6298862e9917 0x3bce29881ff0c61) (w 0x3bd62a881350b55 0x345a647c00d191d 0x1df47524d178d4e 0x28a41d58a4a9d4b)))) (q (q (q (w 0x3be60728c549def 0x19b419c86410521 0xa473a80350586 0x15e425a42c38016) (w 0x1d44161866d0cd6 0x2d1473e82571c56 0x181c3ed42c38d96 0x15e638687d4896b)) (q (w 0x38225a2c6c11c45 0x74a704c6130c1e 0x10f41cf4e238f16 0xa0c3c48b449c57) (w 0x25dc7668402968b 0x60c00680090a02 0x37863098de092ef 0x10fc201822905d5))) (q (q (w 0x7742f08620887f 0x3b3647284789ceb 0x24c613786af1261 0xe024e6c5ff1399) (w 0x46c7184efb84c6 0x3bf638787d49c63 0x32ba77fc4a90b01 0x36c5984caf81fa)) (q (w 0x3c0612a837e9663 0x209c6974f0381fe 0x3c1e2f685629e0b 0x2242784c6010a05) (w 0xf474e4f0b918e 0x8b41474e9d8086 0x6bc03b8bc69e1b 0xd2437e4bc7836a)))))) (q (q (q (q (q (w 0x3c3e3a787510682 0x269a07ac0f5024d 0x1f0c4ca41278c8e 0x269e3be8c48932b) (w 0x318a624c78b1de9 0x274c50b4c638f16 0x215e3be88569deb 0x5526adc8071ab5)) (q (w 0x1a9c62e4155879a 0x25de3e5897698bb 0x2b12498c3af1261 0xdcc0654ac58012) (w 0x2d1e1ba8b468197 0x2fba6bdc7b91af5 0xed40fc4bef876a 0x3c463b48bc083f3))) (q (q (w 0xb0a736c76b1cd9 0x16d460242c39cfe 0x33063af8cc0980b 0x4da4d6c1f51359) (w 0xeac6b441378f16 0x20e14980829ad3 0x35b275cc7371d71 0x1ee42eb4d6d8756)) (q (w 0x1ee63988d988baf 0x394a6ccc7751d55 0x1ddc5494e538eee 0x38fe2808e3e9527) (w 0x3b9a755c7611d75 0x184c7284ebb8ede 0x368e1d78da29ca3 0x197a61cc3af1871)))) (q (q (q (w 0xebc74f465f8d96 0x5563c481548d97 0xb0a065c0df0195 0x1e2c60242c387b2) (w 0x33063b48cc0980b 0x37e23e2c7c51c7d 0x1dbc7284df98752 0xf7402a815e9c7f)) (q (w 0x316c2ff87d287bb 0x12a42dd8df29ca3 0x1d643344df397ce 0x263e0be898e9d3f) (w 0x195a6b7c2651add 0x24a44af856916ae 0x231c4af4ee78ec2 0x3b8400481389e27))) (q (q (w 0x15245728e6903b6 0x33ee35a8cfa8273 0x91e3248247198d 0x26c4663cbf11849) (w 0x1a144b48963118e 0x18d43b8826f0d52 0x1fe43e38a3a92c7 0x38a278ac4170832)) (q (w 0x22f41cb4e29914a 0x18d47538d58917b 0xd0422e4f178eba 0x8c6723839f0462) (w 0x289278cc3b70f31 0x49278dca79084a 0x286a78ec85110ce 0x3c7e212841f0f82))))) (q (q (q (q (w 0x6d266dc55119b5 0x1002038c20d00e2 0x100a790c7cb02fa 0x21c4c34f238f92) (w 0x7ec021814c9e4b 0x1fa419a87e49e4f 0x3aae2478eaa9e53 0x1a02795c02900c1)) (q (w 0x14e42b34f2d9c12 0x3cc62408da89e5f 0x37c51e4f339002 0x3cde0738c529e6b) (w 0x2f360be87cb1799 0x3ce638987bf0fb1 0x32a25eec42f17b9 0x14943eb4ca9808e))) (q (q (w 0x202c3dd8f3b8faa 0x3cfe1ec8e489e7b 0x3d062db85bf098d 0x3d0e53a86b514b1) (w 0x280453a86a914f5 0xd2418d86fc9e8b 0x7545f5845f1d86 0x2f4c3258f230f92)) (q (w 0x1ec039850316f6 0x194a039c2df179a 0xc7437f864b8466 0x9fc123431d8642) (w 0x1ec0398992848f 0x2ec55a4073979a 0x1cc126832284ff 0x1ce5e689d305be)))) (q (q (q (w 0x264e3a4873b0729 0x2f3629d811b0b21 0x32aa5f5c9af0fcd 0x1acc5324cab8ef6) (w 0xe7a761c9f914be 0x1e241448e6b02a2 0x1a84262855482a3 0x3c8e3e486ed0eb6)) (q (w 0xe4e1cd873f0725 0x5221cdc93114b1 0x341c540473f8386 0xf644174f479402) (w 0x3d2e3618d0e9e93 0x39e67528e79098d 0xe62752c3d1105d 0xdea7a6c3730226))) (q (q (w 0x1df46264f4f87aa 0x3d461ab884c989b 0x300a7a9c91d069e 0x25763ae86a512ba) (w 0xe927aac0bb0731 0x34143cb4f57851e 0x3ec41a4d05891e 0x30dc70688349eb3)) (q (w 0x100423e8b189c1b 0x3d762c486849eb7 0x392a5eec36f17b9 0xe4a7afc81919d2) (w 0xc540d64f6184de 0x3d8e0ff8826862b 0x21da693cd270d41 0xf041be4f658832))))))) (q (q (q (q (q (q (w 0x3da6116828c9ecf 0xe0a7b5c63910b1 0x16cc3694f6d81f6 0x24ac7294f6f8d42) (w 0x3dc658788e11592 0xe0a6a4c6c31a91 0x184c7394f7381fe 0x9845824f758a76)) (q (w 0xdfc3328f7784a2 0x199608183db163a 0x1f627bcc5390b1d 0x5641bd4f7b8f82) (w 0x3dfe07d8f669efb 0x120a7c0c6ff0615 0x388c1ce4f838416 0x21a46974e23873e))) (q (q (w 0x6540c7862c9f0b 0x65621f8400831f 0x10fe08280770365 0x90a7c3c4bd0b19) (w 0x23f2003c0071132 0xecc6464243904a 0xeb420c84729f13 0x20443ea4f8b880e)) (q (w 0x2e8e1e68ba29f1b 0x1c2a67bc61319ed 0x18ba383c70709ee 0x2762284c62d0a12) (w 0x1f52385ca210c0a 0x21f40b84f8f93a6 0x3e4e3618a589f23 0x4927cac4bb09c1)))) (q (q (q (w 0x2d9e061817116ce 0x1f624c7c54f131d 0x16b45474f978bda 0x3e6625d8b1a951f) (w 0x15fa7cdc6c51745 0x140a7cec57d006a 0x14d42794f9f99ca 0x130a028c051094e)) (q (w 0x152454742438486 0x18c42e48618894f 0x14d64a5861889e7 0x4e62a481390b4d) (w 0x2a3e514877514f5 0x3e86514877714d9 0xa327d1c1fd0299 0x186c5584fa5844e))) (q (q (w 0x3e9e20b839c9563 0x1fd27d4c1c30299 0x3a045bf4fab8bb2 0x3a0635b8a5896ff) (w 0x16127d6c7c70eb5 0xa9c23d4faf8956 0x3ece322875a9f63 0x29527dac5330c55)) (q (w 0x17aa7dbc6b70d66 0x15443ad4fb98a9e 0x3ef630087d69f77 0x6cc0e680a90429) (w 0x304c5f34fbf835e 0x2962609c6410952 0x1d6a7e0ca750d62 0x1c343374fc38c82))))) (q (q (q (q (w 0x20343dd8b7e9f8b 0x1c9c32386a09f8f 0x3f2e03d85029f93 0x1a6c1cf83490b39) (w 0x1dbc511459d8d3a 0x1ffa538ca710ee2 0x15c0474fcd8c3e 0x3f3e4c284ae80af)) (q (w 0x4b2109c08b0425 0x1814745412d99a2 0x38b63dd8e2c99a3 0x2f12745c209011d) (w 0x1dbc5364fd18b62 0x2b861078ae09fa7 0x97e258825f0cdd 0x138a7eac7c71c25))) (q (q (w 0x12c40804fd794fe 0x3c6635b8f188203 0x3c04780510a05 0x153c14582890c3a) (w 0x1afc6138ceb024e 0x4c42628c051bba 0x49e1e38fc680a3 0x12a028c5b500a1)) (q (w 0x3621e3c4e10fda 0x358c542461d82f2 0x299c3b78a5c8fdb 0x2f0e0848bc2950b) (w 0x39ba602c7bd1cad 0x181c2594c27849a 0x356a01cc1b50072 0x1672259c8771356)))) (q (q (q (w 0xa0c3c48f410d8a 0x260c38b459d8796 0x54c4be8dfc8d8b 0x3d9c3c480f301fe) (w 0x37763e087d49ac7 0x73c0af802b00bd 0x2a641be405f8112 0x3f6e0f5862c9fb3)) (q (w 0x1f527eec4910ac5 0x3f863868fdf9026 0x2d945558aa1189d 0x1e40da4aa1891e) (w 0x1ef428180798c0e 0x25f41d14fe38f7e 0x1e2415e497d8f12 0x12bc29184b6857b))) (q (q (w 0x1ef43df8fe3190a 0x321630280fd036a 0x140a7f2c5ed1949 0x180c2b78fe7980a) (w 0xd4c759456f8bfe 0xfc41a884789fd3 0x8dc40e4feb9062 0x315455080e101d2)) (q (w 0x21da7f6c5f71556 0x2aec43b4fef883e 0x141c7034ff18f32 0x18ac3d887b30982) (w 0x184c34f8ebb1982 0x265c588892b1012 0x3aea703c9a112a6 0x11cc1a98a111a36)))))) (q (q (q (q (q (w 0x36e44cb8b111256 0x7fc0f589a3155e 0x3fd63098e649fe7 0x263270dc4291c35) (w 0x2efc37184291cc6 0x398e58887b11bd6 0x18b428485ef1239 0x9c63d882709fef)) (q (w 0x11e43f587e906a2 0x13e43904ff9900a 0x24fe49f89890bfa 0xb5a778c1f51de1) (w 0xfe431b841b1b6e 0x36de464898d07ea 0xdfa7fdca991ecd 0xaf47fd405f80be))) (q (q (w 0xd4c23d4ffd8782 0x1acc3c84fff876e 0xcfc14750018eba 0xffa801c3a507fe) (w 0x366a802c3a5045a 0x1ab453047138e26 0x366e3ca87990ebe 0x7fc803c86507e1)) (q (w 0x25246b8862d0242 0x10a44cb892b0c26 0x40264d089531012 0x337e0bc8cdf011d) (w 0x142431783591861 0x219c090500b88f2 0x7fc72f8851044a 0x1d3c652412183d6)))) (q (q (q (w 0xd4425e8908a01b 0x2abc23c85092016 0x403e4d089531346 0x1ec43d9871f0242) (w 0x265c588869f0fd6 0x14ec30989991556 0x40461a98c788243 0x12f44ef5013881a)) (q (w 0x264158501593ce 0x206430b884ca02f 0x3c3619f8f0ca033 0x406e4f585bd13c1) (w 0xe8280ec52d0c55 0x2faa6a1c3a31a86 0x2fae31d871b111e 0x407e6fe82271ff5))) (q (q (w 0x3c2068b991421 0x352c1d0502193c6 0x54c810878b1bfa 0xdf41bd80f301fe) (w 0x407a6a5cf7f0782 0xf041be837b02a6 0xa3c113837aa03f 0x4c46fe83a1068a)) (q (w 0x29a2812c3c12047 0xdec12e88550c6a 0xd643168a110fc6 0x31e42fb8fff158e) (w 0x278c26686ad03ee 0x407c3c585c114d6 0x3dfc1e08d4b1c36 0x268c557899712c2))))) (q (q (q (q (w 0x201c6cd89a112a6 0x3e9a6a5c557076e 0x279c0078121044e 0x36c07980ff1ce6) (w 0xe1409f837d06f6 0x184c7bf88070782 0x35c47d3c10f0a76 0x24ac6a586131fea)) (q (w 0xedc3af8d9b132e 0x407a6a5c557100e 0x29da813ca6f0f16 0x39cc12890298ec2) (w 0xdf41bd80db1532 0x27ac81386130a76 0xf046b18f7f1a96 0x40c7b34d4b900e))) (q (q (w 0x2e642068a0ea04f 0x3fc081800f13c2 0x4042815c37d01e6 0xedc5308a0f0d5a) (w 0x40be7bf89e8a05b 0x40c0078b992059 0x3d9c816c0f301fe 0xf047bf902b205e)) (q (w 0x40c48138a64a063 0x407a6a5cd631a96 0x352e6a5901f8efe 0x358e6b1878b2049) (w 0x14ec73980db1ecd 0x27546b189fb0c26 0x1d7c6a588071efe 0x358c81389f89ac7)))) (q (q (q (w 0x407c5014d639a96 0x2a0c5258d4b1ac6 0x3b6438d8c2e9a97 0x16aa6b1c8070fce) (w 0xb4629c874305a2 0x29b280fc7b51475 0x1ff43ca50258c26 0x3a2a818cd710ffb)) (q (w 0x8240af42038406 0x3dcc0074e8b80aa 0x3d9c4178a989ee7 0x352e6a590338796) (w 0x9da81ac10317b1 0x117281bc8191136 0x1d32109c1cf0426 0xd94047474d912a))) (q (q (w 0x25fc391435f86be 0x183c43d4365923a 0x40e655689e090f7 0x3ffa81dc0a30c5d) (w 0x40fe0fb903d881a 0x201c6ad8cf90f31 0x5840578b7499f3 0x5863c5813102c6)) (q (w 0x2842811c78b2045 0x3c0fb8b991ffe 0x3fd27ffc9e32042 0x3ffc3098bf51f4e) (w 0x265c4d1892b155e 0x19cc35683b70f26 0x3e9e7bf875f100e 0x3e9c4fd8f7513a9)))))))))) (q (q (q (q (w 0x1d7c7bf80f301fe 0x408c7b380db100e 0x40b27d3c6730782 0x27e47bf902f2056) (w 0x19cc1e08f671f4e 0x27ac76b8a769f4f 0x14ec54c8f7f1d82 0x3e9c5378a650c26)) (q (w 0x201c1e086732046 0x3b5e8138f6701b6 0x25845558ced0d09 0x17dc3c889971332) (w 0x8244ee8b4f0ebe 0x1144047805702ca 0x350c1d08265050a 0x27d435686730746))) (q (q (w 0xa16098878b01b6 0x26642d28aab1e5d 0x17dc22e879103ba 0x277452183450ebe) (w 0x3ec0818dfd0742 0x32f425d84c9050a 0x19cc6a5878b0262 0x200c4fa86ad0782)) (q (w 0x3d9c06d8ed7149a 0x14ec6388790850b 0x277452185f70ebe 0x291406d80fb0206) (w 0x1ab44018f67050a 0xa1676b89f5149a 0x40225a7ce750801 0x304c5344c718bda)))) (q (q (w 0x39d63af8c0699db 0x2f52731ce631fed 0x3b5e1db835903fe 0x294c35186b319d9) (w 0x356c4d582a299db 0x201c5198a5d141e 0x1e4c6768a6a9357 0x33b678c83b71e22)) (w 0x609c6bf1825 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1623493642814782324740),(19,130868728892618215167950853),(28,37887298245931664108309937892885594245),(40,77077544427637189358575769),(43,905319193217540233),(44,70125113957525223174881425),(47,495233748711197219786698440852),(56,8117436673481881297029),(57,102815948365981),(60,923325895078477957),(62,995381289220677764),(65,66498742336049359281455145),(67,222654191878160),(76,1585337443886964745),(82,129660245848911147956273160),(88,8560118005452542083217),(101,15237393441090730926099),(122,959369535638675603),(128,8449581680390569140357),(136,2596448042192128384983836318179347),(138,26295833830209098598187012),(144,2311099068199027346204383653077251924897239273288178532375),(147,140200686051481),(150,9408947463716861059216),(155,76774833298840821064843447),(156,4990037328446152376214733440073880),(158,117659959255191),(162,1121506819476488249),(168,8523251546599267180693),(170,136904701305001),(176,7969961814929762885780),(199,12987084340324968144917),(202,75566497671438363453071514),(211,71334777610872354512281755),(228,130869688240410236721250326),(233,117658147291287),(246,84626873593023827017891857),(252,96718788228420167501291537),(256,19344510362924130330935312),(257,95668317429913),(258,9445881489759491457181),(264,105563922071704),(265,9371810785588751376540),(267,96718751334933120869138457),(270,89070979162258),(274,12544308434414017814548),(280,42207978898540510334971110010352074915),(289,3763523139639647027204),(291,1040434329870999715),(300,125905424130194),(303,8707894651364685750405),(312,38387933171762245665013776),(319,136185797250024038571903680516),(322,5152346115622201442820988435611751),(323,837764099160416317),(337,792320315454636805206386778153),(350,1040432681274597526),(351,10330505479787026522132),(353,1153058409174073513),(356,99135643833548586854195208),(360,63475626803866295497465273195050983486),(374,128655344099495),(392,1212453),(394,52292351227987830456402068),(398,7220973626086137346667485489569890),(411,124825649438156246720266278),(413,6789176527330323300380),(414,131403519107230),(419,9445881521099733590183),(431,97318390276254),(432,9445602261634725028000),(434,4649079464413601824814),(436,1148554805519777849),(437,797232803100295327),(438,105564995911839),(452,1022577162761974256911493046327),(457,11437260579666835849238),(461,7379161548077886939161),(483,6653284013773255429744325292130308),(494,58336906516562834594365585),(503,15906218084),(504,1783495275789672464),(514,619040748813742610065285988506),(522,12987084339227469807647),(533,1783460091014864912),(537,63476316190369793204402951771094458388),(541,38083487868852574695440400),(543,990887036314665093),(551,1126002723462176941),(560,5679210876330948822257730150629380),(587,1531270607986597908),(592,11953940565911115702281),(595,1031445275377049801),(599,1053968221517553861),(601,316951036661856351740534128669),(602,140753327726749),(619,16624242828369326241873924),(632,732891937394493123879929782280),(633,7140274777203162990485819206402078),(637,200667986346060),(644,1585337443887456288),(652,11843386222602208837688),(666,15053110669932885622814),(675,14942268070955837972498),(681,1126035161941237907),(690,1531274456545656852),(694,12544330952411214749716),(695,1108012516758986965),(700,140754267496677),(718,9187518999530573209753),(721,999917878962077846),(724,124825944586065824656539670),(746,4259869748842425809506429084599448541866442768),(747,1022641235424445849946437165076),(750,9445881518899032973502),(761,89464347826477860678582277),(765,118211661283460),(774,3911137633424881598480),(782,7748474770410060284051),(805,107600485893723258083909730),(815,5050896940586398461057778566004888),(818,9482747985449224675481),(842,5172633493308279950214278132719766),(845,1071984270166769830),(847,14093884496542821785662),(866,71637488915331101794599060),(869,51513264203524986388969750141889331220),(884,11585037197538547228698),(885,126941712560545388294848554),(890,5192928283521803754940005034410142),(899,200118431940652),(901,995395578844594204),(905,1031432078418542755),(910,945824880326280696911654010927),(914,15905620012),(919,1153058409375523017),(927,84627131914996503032307732),(934,108505593847455487841943602),(972,1693423836756508728),(973,9076766459352336089241),(982,472931785319265431899316387872),(988,15054074455645969932308),(994,77380661402825826055708865),(1013,14093889002892771967038),(1014,1144050659156230263),(1021,1153061708313116862),(1022,12655042961845429108792),(1034,51513223660998069299976717788797665298),(1035,213862125879372),(1036,216056316706820),(1037,27202085455049552476389380),(1038,218255339962372),(1039,220454363217924),(1040,220459195646028),(1041,124521868339641412000743429),(1042,224852409729028),(1043,224853215133712),(1044,126033025614159698469126149),(1045,128450877253388956818538501),(1046,299612925304997153128940077076),(1047,12349415587),(1048,217706389553168),(1049,3481897),(1050,12953510036),(1051,213858098855952),(1052,3547417),(1053,15237542081323005001750),(1056,3252489),(1057,3350793),(1059,3219725),(1060,130307833151588),(1061,71335257415371104779002013),(1062,215507366297616),(1063,126034132481866612198375459),(1064,220455168622608),(1065,128451984121095870547787811),(1066,487303957775044286251988678992109318160400),(1067,1153058409308414153),(1068,124825206662251983023669283),(1069,108203214755541697383677987),(1070,3219733),(1071,3252501),(1074,3252503),(1076,3350807),(1079,3449113),(1081,3514649),(1082,12987084339226731585561),(1083,96718788228421268221132829),(1084,3219739),(1085,12987084358468923727904),(1087,3350811),(1088,3416349),(1090,3547421),(1091,14499546213186808733714),(1092,58492968715569064116190747404477734981),(1093,128452869835063674763231274),(1094,767577835167466965706813341700),(1095,126035018231867610875183154),(1096,130568490055422470280331314),(1097,3481929),(1098,3481959),(1099,3219749),(1102,3252519),(1105,2353026940205645760928668862193700),(1106,3449129),(1107,3088681),(1108,3547433),(1109,3219755),(1111,3416365),(1112,2793773),(1113,3547437),(1114,3514697),(1118,84931392538783061891235862),(1120,3449143),(1123,3547447),(1124,3383611),(1125,3416379),(1127,3547451),(1129,3219773),(1132,3350845),(1134,12953354393),(1135,122060489269402),(1140,21270102396309607775916314000624058400),(1141,3187015),(1143,3219781),(1144,3252549),(1146,3187039),(1148,3252551),(1149,3285319),(1152,3449161),(1153,3514711),(1154,89466598545432033873960998),(1155,13872528074008995725368),(1156,4095654622005155168302),(1157,217710416576588),(1158,792320313167227029267520266281),(1159,3219805),(1160,224307486343244),(1165,3219821),(1166,216061149134924),(1168,30528513220555479160430617),(1169,3449173),(1171,15369437337),(1173,3383639),(1174,17181917277),(1175,316948316837138246792202813510),(1176,3800421132487614603289),(1177,1806004480585285678),(1179,12617996332616766644249),(1180,1121497474567348381),(1183,1010192623511919282263966466076),(1184,38690090668519285766406164),(1188,36573843380488864300204052),(1193,3514721),(1194,17181671597),(1197,269901457261914400895564660740),(1198,316949224417018739693548142628),(1200,3383655),(1201,21270224053624494666641532201210404905),(1202,100059920670745),(1203,2231322579063310946032723608133657),(1207,986391133604241540),(1208,121510733242538),(1209,732891938021731961982089986073),(1211,120409074008211),(1214,8523224525000630485124),(1217,1067470223769706644),(1218,1126035162545299666),(1221,8191327264458147430550),(1222,124826092412252981700476978),(1223,8191345281056015605917),(1224,981896881705017517),(1225,11437427216151650689062),(1226,1148547663124029610),(1229,1384601),(1230,192967377928208),(1234,1130524467246309524),(1235,1153058409174196425),(1236,16711688340),(1237,4340960597979511336006218240426025),(1238,129659987594501263653478408),(1246,10872922261),(1248,945824880326280696908634005551),(1254,1067474622017536173),(1257,15906586797),(1310,12544308438262509371411),(1311,1507349),(1319,1062970469949612173),(1336,139652339515511),(1343,3763523139640452431888),(1346,1144031967324332116),(1347,92919806705796),(1348,299617156656046268773308801044),(1349,126451958227045),(1350,126459139006569),(1351,15436529783),(1352,12987084338677445558301),(1353,846844682090599974905636642838),(1354,103374594950225399827062815),(1355,15705284765),(1356,10872889493),(1357,94019318333572),(1358,92919806836882),(1359,11342749842),(1360,1032477055450153654989126967332),(1361,113945538629749841471488036),(1362,1126020315916615837),(1363,3911115109376611991556),(1364,1343509),(1365,3416405),(1366,15705284821),(1367,3547457),(1368,9408947483511157735574),(1369,3481957),(1370,16624242828372074685399044),(1371,140200686051494),(1372,2629913),(1373,3088705),(1374,113945981157929734027804704),(1375,21270102396309607775916315100404187168),(1376,1053968771944571045),(1377,1026915284316102803),(1378,75868581511854835132178579),(1379,2454463747326331020283447431594016),(1380,3383607),(1381,2629943),(1382,767561209928672056132652630020),(1383,1153058410315186345),(1384,140754200363191),(1385,11474419814281224454200),(1386,9445854497300731592857),(1387,2629917),(1388,71335257271255916770336908),(1389,7261870194180952373614738944606230),(1390,14295531677),(1391,21762362033678585266511876),(1392,106114550341785),(1393,75264155698213596261810308),(1394,9076798002144061595846),(1395,8117540287063797284996),(1396,886400735498763035597200613417),(1397,108203177889075699699343401),(1398,93696104717478324525588505),(1399,3449175),(1400,3137879),(1401,742796666782169733297973993489),(1402,3137847),(1403,137454792908957),(1404,14295515285),(1405,14295531682),(1406,15369281682),(1407,12987084358468990853152),(1408,100065961246871),(1409,3088743),(1410,117112149655684),(1411,3449209),(1412,135255098540219),(1413,90720582148242),(1414,14295695529),(1415,96718788228421267482812441),(1416,3383679),(1417,125906430623890),(1418,12987084340327048814621),(1419,12987084340326579052573),(1420,14295695507),(1421,9076770979996407218326),(1422,1121531562716471449),(1423,1153058409308528824),(1424,1148554809747972280),(1425,17181958380),(1426,140754267316381),(1427,140751784075421),(1428,1153038615077929004),(1429,1153058959466864813),(1430,140754267316397),(1431,8560320693827207323812),(1432,972894631593811989),(1433,74356833941526189823950994),(1434,3911115109377417396240),(1435,945824880326280696910781571127),(1436,91820295102610),(1437,1153058408234655928),(1438,14295695513),(1439,1026932878649893029),(1440,316951037953367145274854064160),(1441,732891937394475107832152924165),(1442,1040457421293019305),(1443,124825391170226766032961571),(1444,140754200232119),(1445,15906676954),(1446,977391630326628438),(1447,9372072011961002844314),(1448,136904768684225),(1449,13872496535616122003512),(1450,1153058407294771353),(1451,303125),(1452,3088725),(1453,13909367495868524560404),(1454,2449687),(1455,140754267447469),(1456,14462634679850527547410),(1457,12349284499),(1458,3416421),(1459,27204004024520708905459735),(1460,12544308435513730695188),(1461,16846266597),(1462,2190755283370137787889277928316969),(1463,127558718603437),(1464,106114751733918),(1465,869295345141883030),(1466,9076626847212655263888),(1467,12819243169),(1468,267425577257171164430682325012),(1469,106115691405456),(1470,10330428905398147907601),(1471,9445881521096176894135),(1472,13134626772667739963428),(1473,12349448361),(1474,9076626847213192241302),(1475,8560320698775009566884),(1476,16712130759),(1477,316949223900316227203183804448),(1478,8523368657784919367830),(1479,1153058409308397769),(1480,101166076862611),(1481,140754603049180),(1482,11474451344426820886590),(1483,140754266464349),(1484,12349448355),(1485,11611168916),(1486,1062977070912282820),(1487,1126002721985609872),(1488,8707705472689861066915),(1489,1121523865061089449),(1490,140204444549336),(1491,12544308438262644121620),(1492,140200686117008),(1493,21270102396309607776087473327257878564),(1494,13872528070708044431415),(1495,886400735498763035597200547881),(1496,2056396),(1497,12349415581),(1498,16711491741),(1499,12349415570),(1500,12349317267),(1501,49852094148566569341403767552728121356),(1502,9408947465916891193494),(1503,14093889002893577216062),(1504,13872496543863465844792),(1505,118761685950621),(1506,972895731307487385),(1507,66497819940299978696794260),(1508,12752216218),(1509,12550619199),(1510,103367511400512091415044121),(1511,13872528070710259261496),(1512,9371810715761507786807),(1513,140200551866512),(1514,2596448046424512492315399908884512),(1515,316949224343038084972145934368),(1516,125906430795924),(1517,140204511797468),(1518,11437553315291949621286),(1519,1062977070777532579),(1520,8523395679382683590806),(1521,17114693825),(1522,968378385838825622),(1523,8707908163813708046537),(1524,1126002723462045853),(1525,21270224100671354906042739792535863346),(1526,11437553315291949621270),(1527,10330469437794794242065),(1528,14093889002891697963059),(1529,94905362591999278646181930),(1530,12618104422856248696854),(1531,139652943298715),(1532,17047478427),(1533,96718788228421268019486729),(1534,1144051760346538171),(1535,9408947493956786569403),(1536,25993897523213369436422148),(1537,13134626775416653520932),(1538,135255702692050),(1539,13872523567110497509432),(1540,8560320698775009304709),(1541,75868729288489752025776276),(1542,1040457422299799716),(1543,120410819035284),(1544,1053959424484868244),(1545,1040457422299799700),(1546,97318457319582),(1547,122607426191521),(1548,121506639339669),(1549,130306759295147),(1550,17181597867),(1551,1126006022265561242),(1552,732891635790277066021579030536),(1553,732891636823294734149783724068),(1554,93695551328666912121307177),(1555,11611185298),(1556,8560320698774203957381),(1557,3088665),(1558,316949223900275679411294093332),(1559,4685950428514630352912),(1560,3911115112128210075664),(1561,9261256435132012273865),(1562,93696104717478324525719593),(1563,12953510052),(1564,8052849504587070771455789512204306),(1565,9076653869361651851427),(1566,3300891446511098657354710709095590715988320264),(1567,13872496535615048327224),(1568,990879889488969749),(1569,8707903660214080315556),(1570,76775866397583089350754502),(1571,84627500849882925092773908),(1572,999917328065290387),(1573,84627500849882924891447316),(1574,1153058408234418329),(1575,12544240884268099248148),(1576,102762974766779977291079700),(1577,126034354072502717410082821),(1578,12544240880419002884116),(1579,10330469446041131466772),(1580,84628312673263600393175060),(1581,2056318),(1582,13134568225872584286281),(1583,2048704126141286925042070294044694),(1584,792320313167227029267520135193),(1585,968375087236694163),(1586,2596448045818463162517745561837600),(1587,15369347220),(1588,12953395364),(1589,15369511081),(1590,631424986976067842369496899746),(1591,1107991623487504531),(1592,4203991300639329433946591296191397034677682200),(1593,234973840362461255965449623938842395960839134672732176),(1594,107598678076773038303813667),(1595,1121531562716307640),(1596,36573843258876829008003101),(1597,9076838520244976148649),(1598,130870942632534542473625632),(1599,262466260095942235262722129924),(1600,2988714853098133372944),(1601,9445854497299926286489),(1602,75867954394615022020173977),(1603,6653175107998081659955539956252680),(1604,14295695517),(1605,108203214751036999385817126),(1606,93694961032856553415655449),(1607,74356833941526190025367704),(1608,74357461265933235666575512),(1609,89466672332408328712167432),(1610,886400735277397600362400391203),(1611,16624427273292065200537604),(1612,12544339976654510792724),(1613,140204511559873),(1614,316940458302639757811718979592),(1615,2596448042191390533248481524785184),(1616,9076870067984168173734),(1617,57430765657765661522428041),(1618,1144051760950378688),(1619,139652943814814),(1620,12101532526851584761873),(1621,9187550532427432140966),(1622,990910129817329812),(1623,972894631594533017),(1624,1121531561642631337),(1625,136901949841558),(1626,1107989974219931687),(1627,21269412663145117332952779528645902361),(1628,101166412365970),(1629,106114214822036),(1630,628947896864841301969411170454),(1631,1148555359436816547),(1632,38690090754112971480793144),(1633,1540295949854367814),(1634,8117409653533988520083),(1635,63476924662657902201270977264517308457),(1636,131403183644834),(1637,583965419778733641545224454123686281289748),(1638,12618104419007823659030),(1639,963857191877664917),(1640,972894630655008921),(1641,76775866312002599587635350),(1642,1035937876733272169),(1643,106115691372688),(1644,9076793500193768792262),(1645,9076798002144061104275),(1646,107598235323379625314517013),(1647,463042169349179571497212215443),(1648,1144031965579305018),(1649,117659958976631),(1650,121510733267131),(1651,7261394823392441142182530987114519),(1652,1765480877145907216),(1653,8523395679932774949014),(1654,511820241018498410068040730500882405793833),(1655,113643491687329514616594488),(1656,130307900031163),(1657,129205368479917),(1658,8412580055267511107625),(1659,93998705413542317679689750),(1660,38387859353252508373311544),(1661,732891031327367254858969456648),(1662,1126004372998037667),(1663,113643491687329512737407017),(1664,1031417784297619619),(1665,1153058409375342775),(1666,20106967047814817423495603954800590884),(1667,125352446599209),(1668,732891939128536614101445804040),(1669,881516070392483148200608563220),(1670,732891937394538162075562434568),(1671,8781695141208057897161),(1672,108203214782563847118823462),(1673,17249017982),(1674,3300651856152882949797695300215089977597427716),(1675,108203214751036998446268454),(1676,13208332683067693391913),(1677,3763460089245669244944),(1678,16711622720),(1679,136905774383190),(1680,17249017920),(1681,314454603700608953585051533320),(1682,1121523315238314168),(1683,609138438938069845619039060134),(1684,4685950428514966118446),(1685,146090526637718666236546646020),(1686,1153042463771328556),(1687,224307486367829),(1688,76775312972733532064891048),(1689,945850874260571286093534052406),(1690,15369437357),(1691,16711606436),(1692,1121522215726686392),(1693,954852741670437013),(1694,136904768684215),(1695,1121526065091354788),(1696,14093889002891228201019),(1697,74357424237336548663902358),(1698,12544308434414017421332),(1699,12544308434414017421337),(1700,75264229359068208665256101),(1701,9371923376128990060662),(1702,1878051627853185044),(1703,2393557092255555577392935643299860),(1704,1107989974219022359),(1705,38387416640406336913653776),(1706,74356833941526189823950997),(1707,131407546204334),(1708,881448370804924729788666847273),(1709,1720444882482896955),(1710,792320315454636805206386647065),(1711,94562362466345),(1712,15772459228),(1713,63473212966842433391069209999912189968),(1714,1531287651087982612),(1715,871611342148545205400550768656),(1716,38386604889075007904489492),(1717,101166680801413),(1718,38385793115236674801156116),(1719,9076843046387409870887),(1720,12618117933655130808342),(1721,14093889002893308551199),(1722,115457138711704186634117151),(1723,462803294846866623524554135008024583077892),(1724,25692736069540179337207812),(1725,15237582612070249488413),(1726,141303888740479),(1727,94905362591999278646222874),(1728,33253131939832510932431732117450266018616617238563),(1729,84628312547162811229478932),(1730,792320313167227027617246027793),(1731,137454323204269),(1732,17248559230),(1733,17248010304),(1734,792320313167218022068265541673),(1735,11843381719002446831672),(1736,792320313167218022068265410585),(1737,15827558634415791964168),(1738,89467041267289802433413156),(1739,2341888177456330234033907793996366710355084966714618888208),(1740,7261870194180952373618037546737705),(1741,931000430599229822435213115433),(1742,7261909810680061145035885890830374),(1743,125909316288644),(1744,14610114065644726239257),(1745,6287839149721668752245907385352196),(1746,732891937394538163725098360867),(1747,140202900938967),(1748,66498742336053757865033856),(1749,1062944626661163080),(1750,6003850751135540083360996754907157),(1751,14905257468874591666192),(1752,945824880326280696911855312951),(1753,93695551328668561455898665),(1754,1071984270166646947),(1755,2531773935528590787552497903237215776657238207537581604880),(1756,792320315454636805756142608425),(1757,8782540868951955669640180626825224),(1758,9076798001593969721415),(1759,3726688208735562776580),(1760,7261949424761318277202483706642470),(1761,107598678076774687773073476),(1762,402942841365855493884212297054180364845060),(1763,89464606297072073175277604),(1764,1032478869355459468289701797907),(1765,1032478869355459469938767912995),(1766,1585337443752861719),(1767,316951037953380668168498323511),(1768,107598678072269438676475945),(1769,12544457070244352639044),(1770,38690312092508462749507609),(1771,1022575349041176433238810968114),(1772,136901479923860),(1773,11007139987),(1774,17181802683),(1775,6715344507893325414428),(1776,314463067251288954506465132569),(1777,84627943648315082530856985),(1778,7221379653189542463486212950368324),(1779,1076460377775333538),(1780,616564265785070709825361739938),(1781,14093889002893577404503),(1782,487326889899282490291595814244302061297734),(1783,2892057),(1784,732891939128536614101915607048),(1785,71335183677954748685951124),(1786,70126147119328882098208916),(1787,14295531673),(1788,255044061059611547751374315561),(1789,216057726263300),(1790,1107986124788408470),(1791,115457138711701987074228275),(1792,84626873593025476553809925),(1793,140204444418241),(1794,12544321962255531089945),(1795,513166913265632418060621562268736828194872),(1796,4685950428514630565959),(1797,22971287871307612950732804),(1798,7822288782596716560530),(1799,1153058408301600951),(1800,128654404575399),(1801,1126004372997906579),(1802,3173164278886158188548),(1803,16711524521),(1804,1121518367436087494),(1805,96718788507646094452654111),(1806,96718788228420168508170271),(1807,7859258841836089974932),(1808,299603554801616969857457528861),(1809,7010591510957521068184),(1810,1148554810687684792),(1811,16711606420),(1812,89765140462371964467937312),(1813,9076667381809868628134),(1814,1148554810687865022),(1815,93998705134288352376651808),(1816,84628017358724685340286996),(1817,140204444500178),(1818,113943951975537682378072084),(1819,17181745372),(1820,32704912911199419471982784599190940700395056971798),(1821,1067478470710886572),(1822,1049464070926041191),(1823,314463066513419193757173227542),(1824,15385107025613780828180),(1825,1153042463368626220),(1826,17181663445),(1827,1107986675685179551),(1828,1153058409308160169),(1829,767547911855336759653988171780),(1830,12618469227620675018774),(1831,1026942225304035460),(1832,1153051261677510782),(1833,846844682090599974905636642841),(1834,986407079945846932),(1835,1126035162545316050),(1836,12349317273),(1837,96718788228421268019740689),(1838,99135754586074471910154310),(1839,4686026979260921790480),(1840,990910679707459780),(1841,169918082909232337106474068387193998037396756829653806533090410519),(1842,12618104422856248696902),(1843,22971287808256118655918084),(1844,609131789255712101706524459157),(1845,1040435979809480854),(1846,113643749955257345633689655),(1847,95118830092434),(1848,1121514518205628585),(1849,316947712374196911530303528980),(1850,13872523567108417134648),(1851,2596309380213084979235755401592840),(1852,9187586561773334487224),(1853,38387305887873854989656080),(1854,9445854497301805334697),(1855,1153058409173934249),(1856,109959283810345),(1857,75264229494199840073744536),(1858,96718788228420168508055569),(1859,1121523316177961144),(1860,53171716242296394293606361263161925680),(1861,55616823408919120069165201),(1862,32039854998550446904426512),(1863,973114566983012863045458378756),(1864,14646867932857311076356),(1865,1769961385082691605),(1866,973105498821880632916073168904),(1867,10330847748410300375048),(1868,76775976992468691112607896),(1869,21270224100661983849170143072477167624),(1870,16624611794784794387357705),(1871,1062977070777917636),(1872,314470321470415540719135735824),(1873,1121517267924459668),(1874,12953395363),(1875,13171520269062503202872),(1876,93696289311023149789667353),(1877,881516070650823149021578207252),(1878,113643749955257345566507049),(1879,9076870070184600985766),(1880,119696643226187513886810144),(1881,2454463750953809414862041415729188),(1882,12987084358468923686941),(1883,12987084358468923293725),(1884,36573991008492344140259364),(1885,115465033918148489647759422),(1886,777463219196379063835288641562),(1887,12953264275),(1888,15369437347),(1889,9150611997834485768276),(1890,141303955857534),(1891,115457138711704186634354719),(1892,970660447938449839703319756816),(1893,140204444549304),(1894,126941933718786997387395104),(1895,1022422130317680802),(1896,1747441190741540880),(1897,16712130686),(1898,1058467422695686300),(1899,316949224417054747597094592529),(1900,115457138711704185627746351),(1901,9076838516946374041750),(1902,12348334101),(1903,1153061708850053342),(1904,68916741670855888258367620),(1905,959382731456061588),(1906,122610177982655),(1907,130567825896064726594109508),(1908,107598235323386772274618404),(1909,32040260867454665727688722),(1910,316951037805685105194005151776),(1911,12101532526851450347528),(1912,12987084340325773451281),(1913,12987084339226262118417),(1914,15906586668),(1915,105565330546713),(1916,12544240880419002884121),(1917,8412490009117312843908),(1918,140754267496621),(1919,8449581680390569533588),(1920,101166412365957),(1921,101166412406917),(1922,3911128625124101832720),(1923,12544781329417523314756),(1924,128657693180061),(1925,93998484012079937745469490),(1926,126455314186407),(1927,1112518866104737967),(1928,13872496542762008059960),(1929,2924855),(1930,77380661402821417538936887),(1931,2454463748535957987331103617556521),(1932,13872528070707239198761),(1933,9371972910221762240575),(1934,25993897577256564964868112),(1935,1130503570551480383),(1936,120409275457693),(1937,334877232196516829649340327827948380143762),(1938,201763470950416),(1939,10330428905398147923985),(1940,115457138711704186634616879),(1941,900812294652600457),(1942,487305453318813677298946285945276269690952),(1944,5213124025835954586834444133531776),(1945,636367678935053050150688981144),(1946,12544308438262509412371),(1947,126034354072502717410123781),(1948,125908847124653),(1949,17181917389),(1950,17114800333),(1951,140754200354985),(1952,136903761911961),(1953,125357748199465),(1954,126459139391593),(1955,136354744041577),(1956,16711491747),(1957,9187550532427432255689),(1958,93696104703966974746763283),(1959,16711688356),(1960,14462540114705189806110),(1961,32039854976030249945767966),(1962,767558489734897463723427012627),(1963,609136019573621938838140371094),(1964,106115154288793),(1965,77682708241649615303295123),(1966,7261394823392441142178132672167959),(1967,51510160908199824601345341847800774660),(1968,93695551328666912121233430),(1969,1842007984809713694),(1970,96718788228419618752356381),(1971,12282175636),(1972,819750801170038951),(1973,124825317342716425280978979),(1974,101166076895385),(1975,338962116041915530417128072931203161063590),(1976,21269554694482611391354166521551462425),(1977,828752502262538386),(1978,316951037731866599852276424724),(1979,125908377297061),(1980,12618523270816203464726),(1981,15839494331),(1982,119308018720917),(1983,12282208409),(1984,90678180443985650374705164),(1985,7121298997547969519769),(1986,153388986376277),(1987,103367511472574634396368969),(1988,93696215524046854884311065),(1989,792320315233275876321805074477),(1990,137455665512641),(1991,140754267357357),(1992,14757800599428658323474),(1993,136904835915848),(1994,12101960385858816737288),(1995,16779149405),(1996,9076770979996406825031),(1997,1121523315305275561),(1998,990910679573217413),(1999,1053963822531330235),(2000,14362787959),(2001,10330469446041131466760),(2002,819750800968704165),(2004,84627131914996503032307720),(2005,77380661420849021799080155),(2006,1148553160078016699),(2007,8117540287063193190533),(2008,6490688017555292704873859384606729),(2009,1126035162142490787),(2010,871611342148545214196912554000),(2011,1026930674324283433),(2012,9224371956933029716122),(2013,1126035161941205139),(2014,140754267365533),(2015,66498004335678723170951316),(2016,125357748330601),(2017,1126035162276864210),(2018,1058471821681655972),(2019,140200686059703),(2020,9408947492308324499622),(2021,1053962171183243405),(2022,631424986976139915359516344478),(2023,75566940555442764249710789),(2024,118211795460249),(2025,14362337399),(2026,1148522371134759059),(2027,54500457450346093433927310449412538376),(2028,12349358233),(2029,12987084340327048814623),(2030,102762974726246480931790853),(2031,1144051760950509760),(2032,9372072025706509148352),(2033,1130491477937520773),(2034,1144051760950149213),(2035,1108012516557603020),(2036,20106967047813607058627267600668999716),(2037,65803276479377540093433181158271860752),(2038,8458747764176625305226147852001309),(2039,96718788507646094385545245),(2040,316949223900316228302896824349),(2041,34439018743481181452507270904340253317798790766625),(2042,12618144968447034564678),(2043,118789948861484240667844640),(2044,285875567684735970792779848081926520983062385724211216),(2045,12282249369),(2046,127005875183766),(2047,435596990240038128227547003900291300466729),(2048,13872528070710259392553),(2049,5071211536932491245944997273682070),(2050,75566940379785334338379926),(2051,1256574119387324432),(2053,3925366737640846574880091452226211177524699168),(2054,1144050661371642048),(2055,34438059728405091060665568316985864634272261152800),(2056,299612923976718983233360175133),(2057,36573843258874629246492701),(2058,8486403079599613861916),(2059,58492035724723064898820443598993260561),(2060,38386899861322756876533764),(2061,8006589573652508475420),(2062,12987084340327048912969),(2063,12483289211),(2064,529893953157886779715377176637),(2065,8486470648993630453913),(2066,14362337375),(2068,1117018059967471701),(2069,6789104464785261994045),(2072,2596448046424512622934634455826454),(2073,12282306713),(2074,1031441425005617305),(2075,16322195845417702990692356),(2076,1053963819309236252),(2077,12987084340324162863121),(2078,792320315233275868624284024861),(2079,96718788480624495681675293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478404,get4 s2478404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222629d88891981 0x408c58b861314d5 0x3cbe40389e714c2 0x3ffc3ad86131ef1) (w 0x3fec08781310c92 0x254c797878912fa 0x268c4d0892b155e 0x1f041e08807132e)) (q (w 0x283c76190109e5f 0x3c8158b991d82 0xedc7978e7513d2 0x3fbc51c4f2f8782) (w 0x25f27bcc80713ce 0x2fd4519497d8262 0x3ff43098d5b021e 0x2abc7bc897d1ffe))) (q (q (w 0x265c4d1892b1622 0x3e9e1e083b7100e 0x29845cc897d1355 0x3cbc7d38e75001e) (w 0x3fc08183c1076e 0x3d9c14280f301f6 0x27ec3af8f749e5f 0x40c4be89d513f2)) (q (w 0xf0407980fb01fe 0x3d9c06d8f2f13fe 0x1552797c807050a 0x1d6c2018fa78bce) (w 0x1924114897d1fdf 0x1f041bd800d0016 0x25f61e087891ff6 0x3ff60b082bd1531)))) (q (q (q (w 0x28ea7ffc3c10262 0x25345888d5b12fa 0x27ac0fb85f70c5a 0x184c4038a651efe) (w 0xf0459e8fff14de 0xa146a58f2f14fa 0x3cbe04c82ae850b 0x32f2142c2851495)) (q (w 0x32f63bf83cf0262 0x34dc11582291fdd 0x3fec3e09023001a 0x25f63bf83cf12fa) (w 0x3fbe4f090151fe9 0x3fbc7fdcb1714c5 0x1a7c4da890312a6 0x132465e8a6d0c26))) (q (q (w 0x3fbe20f87b51002 0x374a804cb991531 0x14ec3b08f67091e 0x3dfc4f089e513be) (w 0x26d455589531ff6 0x29b4309869f135e 0x20047f78e871ffe 0x1dfc1e787a91efe)) (q (w 0x25f451d841f0f6a 0x5926e9c2851a96 0x32f465984e70426 0x59669e83cf0262) (w 0x26d44a98ffb13d1 0x59453686130d3e 0x28ec3da841f1ba6 0x1ea47bf880112fa))))) (q (q (q (q (w 0xa143bf83cf1a96 0x84e1e78b3c82cb 0x1ea410981651a41 0xa143bf83cf1a96) (w 0x1f546788a9682cb 0x36c1bf42858fae 0x3cc0948162879f 0x139e12b837a82c7)) (q (w 0x5924bec76118a1 0x3c0c5434165a066 0x25f2543c10306fe 0x2c14770497d81b6) (w 0x40c1bf824904ae 0x2a1a029c05b00a6 0x14e1e5805302c6 0x31f202dc1651505))) (q (q (w 0x20747584163882e 0x3b8401b8580950f 0x31f66338a0698a3 0x239445289050701) (w 0x187265ec26f08f2 0x3c4f9861d8aa2 0x27bc1308251080e 0x3626a5cc670702)) (q (w 0x3fa2669c55119a6 0x334c0074dd384de 0xe0413082511d63 0x123c1888b809dc3) (w 0x3fbe5108a251fd3 0x3fee42883590be5 0x48c43188671bf6 0xdcc5f8871f0c2e)))) (q (q (q (w 0x9bc6128f611b32 0x2c444b08ac9100e 0x40464d188a9132e 0x40447f7cfef1455) (w 0x4056357899916ca 0x408e515875f1441 0x366a813d02914c9 0xc4432b5029a022)) (q (w 0x3640bc8a1aa057 0x40b6503800f080e 0x2884512848f1701 0x26648088b651456) (w 0x11c80c502f8d5e 0xdcc5f8871f0082 0x30946cc8c2106e2 0x2b244b08b111152))) (q (q (w 0x18d432b895912be 0x29dc5159027091e 0x201c817879914ca 0x2bf41c0495f8d5e) (w 0x40647f48a46a033 0x3fa65ee8a2f0c3a 0x409e212841f1435 0x1804817cfe10a05)) (q (w 0x3b843a78ca50c0e 0x40542128fee9dc3 0x257a7f7c99916ca 0x1e6451584250622) (w 0x257e35788071fde 0x18d44cc8b652055 0x30fc3af86ab091e 0x257c4fc8a0313fa)))))) (q (q (q (q (q (w 0x16c1d3813f1dc2 0x2b245b28fe892bf 0x1d7c3ca89971332 0x2934521826f1006) (w 0x13244af8a1d13ea 0x5641d384cd0b82 0x40424afc05b02ae 0x29442128e7519aa)) (q (w 0x30fe50f89f714b6 0x3b8635684252021 0x288c4fd8a5d1cea 0x4fc61f85b5169a) (w 0x29042da8a44969b 0xe9c02d895f169a 0x101c30e8a3892bf 0x9841288a15001e))) (q (q (w 0x28525a6c38118ce 0x11cc1a98c3f98ce 0x268c5578805169a 0x1bfc6824b4d9cea) (w 0xe043ab82330fb2 0x17b40d78bf90b56 0x123c3af82d10ac6 0x2a8437f8f9685a3)) (q (w 0x1d3c1c082331a0a 0x29cc555875f05a2 0x295c66a8b11169a 0x10944cb89990992) (w 0x289c4028e750b6a 0x27fc5248a6b14c2 0x5641d3895f14fa 0xb4602d815702b6)))) (q (q (q (w 0x30942c781211441 0x3aec5f887310e86 0x2b244958b11177e 0x4864038613132e) (w 0xd0403f808908bd 0x226201852700ff 0x149e40381211b35 0xe547fa867f0fd5)) (q (w 0x1d14564892b1622 0x1d7c73a8dcf132e 0x2b245888cc692bf 0x4fc2938a80969b) (w 0x31c46524527874e 0x28843e08d9b0d5a 0x149c21290271456 0x201c1d3805b027e))) (q (q (w 0x280c212895e8a4f 0x201c30989f113f2 0xe9c168852712bf 0x1d5c06c452780b6) (w 0x1a0a638c1791c26 0x18d4663c88f0fc2 0xe346389019148e 0x2f745fa8417145e)) (q (w 0x2b244958961169a 0x14ec3af89971332 0x9bc4018d9b0d5a 0x28744fa8a4d1486) (w 0x55c0ac83a70a4e 0x149e168861300b6 0xe547cbc26b1211 0x1ec43d985f50fd6))))) (q (q (q (q (w 0x381c5648b110e8a 0x1d7c21289971b9e 0x298451388051b36 0x149c53e89ff1492) (w 0x161c30985c1099a 0xb461d3805b05a2 0x98412885fb2059 0x31f2293cc670702)) (q (w 0x201c293847306a6 0x1fa43a0902a8a4f 0x371c1ac884c8bf7 0x18943f3891d08f2) (w 0x2a843a086370bea 0x123c5b288070cae 0xc44524c6170c1e 0x1adc40385fb1fd3))) (q (q (w 0x22a455789971622 0x39d44cc8b651346 0x2abc2938a25091e 0x16d473a8a1f1346) (w 0xe9c5118a212046 0x3ac2293c15702b2 0x204c3ed4eb18f0e 0x1efc28186070e22)) (q (w 0x3ac42cb875b180a 0x564758c7870c82 0x181c03f4fef82ae 0x1fe65281ad0806) (w 0x28d463887c102f2 0x3fbc508800f080e 0x319c1c0826104a2 0x55c0ad815900b6)))) (q (q (q (w 0xd4c7f98bd6a023 0x2844266875f1cea 0x9447f785c114ba 0xe9c633838104c2) (w 0x4044403867302b2 0x9fa7f7c05b0a4e 0xe541cb81eb03fe 0x2c445648bf10c5a)) (q (w 0x26844a98807132e 0x284c2478a0c84ff 0x99436b869ca023 0x158c80883531d66) (w 0x191c60285390b2e 0x3edc3c386070a06 0x6b42ef85ed0ebe 0x2aac017825b036a))) (q (q (w 0x373a80ac3810466 0x404452486570e82 0x265c5888a13141a 0x2d944d188a9155e) (w 0x201c7db87991332 0x165c3504a138ebe 0x1fac3d787190eb6 0x159a808c7871b9e)) (q (w 0x37ec29f83970176 0x2aac4cb8ac91032 0x20b452a502b9332 0x40ac02080150032) (w 0x9ac8088625109a 0x3acc15881eb03fe 0x89c509835308f2 0x2c4413182190c92))))))) (q (q (q (q (q (q (w 0x268c4548aaf132e 0x8cc4038fb70f32 0x24cc46b502d8ebe 0x1ed43d88dc70826) (w 0x265c5888dcf0fd6 0x201c3cc89a31152 0x1f9c3738c2e9267 0x1ed461a83fb0a0a)) (q (w 0x59c0bd850306de 0x187406c8c05146e 0x3bcc550800f0aa2 0x1f62819c787100e) (w 0xc6c52750419762 0x8cc81985ed036a 0x1b9c5ae82d6949f 0xfec3f382670246))) (q (q (w 0x1ed45ee8bed186a 0x364518816706de 0x3c05c85510c3a 0x9344998617149e) (w 0x1d7c80a902d05de 0x2b244cc86730316 0x254c4cb8b111192 0x201c7db87991342)) (q (w 0x397216bc3810466 0x191c8088c2f0c4e 0x9ac3038a7f0a06 0x11e475981eb04ca) (w 0x177c1a98dd11de6 0x6d40d68a0f0bda 0x2c44339802f04b6 0x2d944d18aaf132e)))) (q (q (q (w 0x26844a988b51332 0xe0411988070f32 0x29fc72e4b5d8eba 0x185c313826b166a) (w 0x11e475980470c1e 0xd4c67d8dd12022 0x98c5078649044e 0x2abc4cb8b110ce6)) (q (w 0x26645b289a31152 0x201c3cc89a1116a 0x397652f875d0466 0x1f9c13386e718e5) (w 0x1ed45ee8c3507f6 0x28cc0b38ca906de 0x334c30e80d90976 0x183c30b80b90aa2))) (q (q (w 0xbbc1268933001e 0x297c3ae8b5d1cba 0xe0411982d714a2 0x2b243c386730316) (w 0x22d44cb8b111192 0x201c7db87991342 0x11e41508aa085af 0x137427086270c46)) (q (w 0x16d416b4b5d891e 0x56c0ac83a7027e 0x314a16bc52702ae 0x20c4420804d002a) (w 0xac40f581ff04d6 0x1acc3af84791d66 0x31ce24c86569083 0x48c1cb87491bf6))))) (q (q (q (q (w 0x213405c886519a7 0x93430b800f1062 0xd4c508893304b6 0x8cc420835906a2) (w 0x2b24359875f100e 0x268c4548aaf132e 0xe0473a899916ca 0x170452e8a69099a)) (q (w 0xe9c0c5813f05ae 0xb5e293867302b2 0x9c66e782710fd5 0x187443288151461) (w 0x293c00788310172 0x8cc509825b049a 0x232456489990702 0x26844a989971622))) (q (q (w 0x1d7c4038fb70f32 0x265c588875f04e2 0x7fc70d847306a6 0x2abc6dc867308ea) (w 0x201c7db87991346 0x24ce6fd8394902b 0x138c527c0410532 0x21343ae82710c4e)) (q (w 0x29fc40a8a5114be 0x11d42398e1b03fe 0x2c4455788b51b72 0x265c4d189a11592) (w 0x4fc2da8fb70f32 0x55c0ad8159074e 0x334a40ac8070ce6 0x96c432800f0172)))) (q (q (q (w 0x20c45cd884d0466 0x7ac7f98db90702 0x2b1c5648aaf16ca 0x3b5c4cb89a31332) (w 0x13343af8e750d66 0x20542e08a5d14d2 0x5641d3813f05ae 0x3fbc29388070ce6)) (q (w 0xb5e54082d100b6 0x149e518890d1419 0x373a01cc0770071 0x11c78240778c16) (w 0x8f46e88cfb1542 0xe240acb6506a6 0x281c039800f04b6 0x22a480c8f1b102a))) (q (q (w 0x287c4d189990d6e 0x408c30e85b51cea 0x409c5158a231442 0xb5c2128429084e) (w 0x5740ad8159074e 0x247201cc05b02ae 0x1ecc70388f70bea 0x3fd45df84c10f62)) (q (w 0x39d44cb892b1622 0x1d5c044415d900e 0x31c406c81ad035e 0x984128800f02f2) (w 0x22663389ab0702 0x19cc266815d14c5 0x266413f8e4085af 0xe5c08e8ab484ff)))))) (q (q (q (q (q (w 0x96c1c04815872a 0xe9c16b8a809357 0xe42c385c105a2 0x7fc4348e6285af) (w 0x130468d88f711fa 0x24ac4a98bf51fea 0x14ec73a89971342 0x109c5158a212046)) (q (w 0x133416b84250852 0xe42c386130b82 0x19cc1d3805b027e 0x3ac201cc80705a2) (w 0xb5e1c0826104a2 0x1f9c199889d04f1 0x18dc31c89931216 0x195c28a85ef0e82))) (q (q (w 0x123c5b2865b1542 0xe601c8a0090d3 0x1d246df80bb072d 0x342c32b85f50bde) (w 0x26ac505823d1542 0x123c5b28aab0022 0x3e5c3f340bb9486 0x17d42f787411326)) (q (w 0x8f46e88aa10cae 0x3f2a563c48f16ca 0x3640bd81b5180a 0x2a8400785ed0aa2) (w 0xe043c38233049a 0x291c05d8ac71416 0x2c44564867305ae 0x1d7c3ca8999132e)))) (q (q (q (w 0x1adc1d38a431006 0x3f8c3ec40bb949a 0x2a8468285ed0dfe 0x1d7c4d58a0b047a) (w 0x3dea16bc6b71486 0x2a8468285ed0dfe 0x3c0398a0b047a 0x187480c8a4705ae)) (q (w 0x266405d842f145e 0x290c401875f0f2a 0x290452686b7074e 0x55c0ad81590b6a) (w 0x1c8205dc05b143a 0x1fac3d8839504d6 0xb5e3098bbf17e2 0x33d2505c09f2075))) (q (q (w 0x282c63882af2032 0xe445178d1b0132 0xb5c20b842f086a 0x47c26088f91302) (w 0x13343098bf51fea 0x254c05d85c1148a 0x2b244958b111152 0x1e544cb89a31342)) (q (w 0x293452188030ebe 0x19cc01c8a1d13ea 0x5641d3805b05a2 0x89c571403982ae) (w 0x19046f4869d0016 0xe61ed80388177 0x218c4338ffb1031 0xdcc0e2871f0246))))) (q (q (q (q (w 0x2d347b08d9906e2 0x2b24212826f184a 0x198c3ea415792c2 0x18cc119865685a3) (w 0x339a16bcb090702 0x1ab45a68f611326 0x198e4b08ac904de 0x1a7434b82271bcd)) (q (w 0x330428a865a95c7 0x48a5fac75f092a 0x20c481588650002 0x334e7798dcd109a) (w 0x335453e86af14b5 0x29948148a6099ab 0x33d6283856299cf 0x14fc40f886101d5))) (q (q (w 0x313c2b18237047e 0x3ae2478aab1542 0x207e6e782331491 0x334a0e7c1cf08bd) (w 0x1fa2430c9a112a6 0x14b423c8e5f0c4e 0x29fc27084dd0532 0x2932313cef31b9a)) (q (w 0x572669c8071006 0x18726dcce750242 0x2abc4864de78256 0xe601c8e589c0f) (w 0x572720c7c11949 0x13342da89fb12be 0x27c42128a0313f2 0xea41db8a2a9cbb)))) (q (q (q (w 0x28741d88a4c9cc7 0x1af405d4e639cc6 0xc425b40bb8ef6 0x32144098b248063) (w 0x2c962dd85bd02b6 0x32946b087571815 0xe45928c889817 0x9c40ff900e8073)) (q (w 0x10346324b2584d6 0x321602d8c7c98cb 0x3cc07f8ec1001d 0x28946328c8502b2) (w 0x1adc7798feb1fda 0x184c51185b5143e 0x2abc4a98b170c2e 0x17dc4d189991342))) (q (q (w 0x408c4ec8e7503ee 0x398c4038a2b1442 0x204c79d4c8580b6 0x2c242a78eb18c12) (w 0x27943e08ca50c82 0x201c4868ac713b6 0x279c3c389e1084a 0x1ebc40f838093cf)) (q (w 0x279407585ed194a 0x2c444cc842518ce 0x268c4548aaf132e 0x1adc4f088070f2a) (w 0x564804481f93be 0x279c4eb881f02b3 0x2b244cc8c85027e 0x268c55789971622)))))))) (q (q (q (q (q (q (q (w 0x201c02d8e630f2a 0x55c2da89df0d6e 0x321409f89df0d6e 0x268c45489970b6a) (w 0x201c02d8e630f2a 0x1b6c3298a7482af 0x34a472f87e70dc6 0x18c431686170a5a)) (q (w 0xe0465282330bda 0x185c7f5481f8f82 0x28cc51b8b171fda 0xd6443b8b65103e) (w 0x201c0fb847906a2 0x1094633805b1cc6 0x2c4435b8159190a 0x11e41a98a171332))) (q (q (w 0x254c0ab8aaf03ee 0x1e544cb89a31342 0x398c6428425100e 0x2ad4499415980b6) (w 0x14cc24b80e901c2 0x185c413884d1232 0x29442fb8b170c62 0x11e41ac835102b2)) (q (w 0x2aac4a9815703ee 0x26644d08ac9155e 0x201c3ca89971346 0x3214212805b1cc6) (w 0x1d7c53141578b6a 0x55e01c8a6d02ae 0x1ecc55789532015 0x373c4d189a10f62)))) (q (q (q (w 0x56621288070f2a 0x11e41ca829b0f31 0x26c455788c7160e 0x1cc439b869f136e) (w 0x36e44f081f702b2 0x161c30985c1099a 0x398c403813f02ae 0xe4642842500b6)) (q (w 0x319c12e8f7c82af 0x55e0ab8a808b83 0x408240fc1eb1ec5 0x36c07980ff1eea) (w 0x201c23a83db06fa 0x409458b49e183ee 0x201c4f088e712a6 0x40945a049e194c6))) (q (q (w 0x1cc40fb88070bee 0x28924f0c9e114c6 0x28a24bec37d12fa 0x27a44f089e7884a) (w 0x2ec4be49e18b6e 0x2aac7fa84bd144e 0x2c5c4a6894f1256 0x27645118a1f0c26)) (q (w 0x27841d383a91442 0x3d042df85b7100e 0x2ee01c805b02ae 0x1ac462a8b571541) (w 0x10344f785c113fa 0x27dc5578aab08ea 0x39d472e89a31332 0x201c50183ad0ebe))))) (q (q (q (q (w 0x27e42fb89f1084a 0x28fc739415783ee 0xf6c5a087310b83 0x16dc4fd86130a76) (w 0x10942fb81f702ae 0x2ec4f889f913aa 0x2ee01c805b100e 0x55e07484911511)) (q (w 0x1ecc1ca852d1f2d 0x2fc43f5862b0f62 0x2c4456487e9169a 0x247c491895112fb) (w 0x2b1e1ed837c93c3 0x3cc5abc0ff1535 0x292a642c37b07fe 0x103423940bb8176))) (q (q (w 0x7cc23c4e5d86a6 0x2b2c5ee4e7386b2 0x1ecc59283949597 0x2fc43f587310f62) (w 0x2c4454a8ebb177e 0x37e44cb8ac91256 0x10941d486131e32 0x406c4ea89e313be)) (q (w 0x17b47204b2593b2 0x268450d89530c5a 0x184c35b8f1919f2 0x334c5158a23143e) (w 0x1faa67cce6303ee 0x24ac588858d201e 0x265c3a187b10f66 0x184c2128f191b9e)))) (q (q (q (w 0x1cc4588869e9bf3 0x2a0478c8df9132e 0x10940fb8cd314da 0x39062f68c0a9bf3) (w 0x1cc43ae8b4114aa 0x296c529861302b2 0x398c0fb81031bf2 0x334c5928cf9084a)) (q (w 0x16c42dd80390aae 0x56602d80bb0b7a 0x3bc428483291cbd 0x254c1ca8a9508f2) (w 0x2684564892b155e 0x1e543a289971346 0xeb421281f71b9e 0x39044fe4cf98c26))) (q (q (w 0x33e4398875d1682 0x27dc21286130206 0x5644f88a0313f6 0xe402d8b2503ee) (w 0x334c2dd85b10aae 0x397a0acc0bb0b7a 0xe541998b258bf2 0x2fc43f5897d023e)) (q (w 0x24ac5648a93177e 0x33e63098ef11622 0x32942ff8603205d 0x39061378c8a9bf3) (w 0x1b6472f87211bd5 0x180c31585030a5a 0x262430985ed0bfe 0x291c7208ca5104e)))))) (q (q (q (q (q (w 0x291450e87c11bf2 0x254c4cb8b1112c2 0x293435b87991342 0x10d45178e6319a6) (w 0x3bc467c842f086e 0x1e644cb89a112a6 0x290473186b70c26 0x27d44ee8a4d148a)) (q (w 0x16c6698159143a 0x16c42dd85bd0072 0x3c46f340398176 0x5663d78fe48177) (w 0x277607d80bb2031 0x125427dc4fb0e11 0x28a2517c95d1702 0x2743184a4180b6))) (q (q (w 0x2d3e5fc8b4e949b 0x349a67ccceb171a 0x2fc43f3860b0e32 0xe4c1cb82650e8a) (w 0x3b847564d278f0e 0x37e62fa89089bcf 0x334c6e7815912f9 0x254c4cb875f084a)) (q (w 0x24120acce751342 0x2f74504838106a6 0x268c45489971592 0x37ec3a58fdc920b) (w 0x3bcc430884d072e 0x26844a989991556 0x3f5a504c9971592 0x188c23c83590532)))) (q (q (q (w 0x99c50486238c4a 0x185c4828f0584d6 0x379c21286b702b2 0x268c5578cd30ebe) (w 0x149c73a89a1116a 0x334c09f8c6713ba 0x2abc2c380fb084a 0x16c7318e751346)) (q (w 0x28e44868c3e82b3 0x10940ac8d3113ba 0x161c3af8de701f6 0x268c557813f19a6) (w 0x56602d8e631cea 0x1d5c3d780770b41 0x3ac2f68ca5201a 0x379c53984c914ae))) (q (q (w 0x266466985870ebe 0x218203bcfb71cea 0xe5c6e382671fca 0x1d7c5f887eb072a) (w 0x268c4548b1119a6 0x109473a89971592 0x18941358a0881d7 0xd4c6d284790556)) (q (w 0x149e4d188a9155e 0x284c312cb9b1cdd 0x109473a875f0a4e 0x3ac30b82331f6e) (w 0x1f0405d83810466 0x161c07d8cd3027e 0x3ae7db805b1cc6 0x1d7c669901f1b9d))))) (q (q (q (q (w 0x268c5578f048a4f 0x28da430c9a1116a 0x26644308bdd1fd2 0x268c4548aaf1622) (w 0x185c21289971592 0x379c07d80eb0a4e 0x4fc66985870ebe 0x3edc02d8e631cea)) (q (w 0xd4c3128a0c81d7 0x2ec1c082331082 0x3a482c0fb027e 0x2e6c2d285511356) (w 0x2fb43058a0d021e 0x24145188527121a 0x1dc3c380eb14aa 0x266409f8cd301f6))) (q (q (w 0x2b244d188a9155e 0x398c2128e75132e 0x189450a407780b6 0x8cc539884106a6) (w 0x149e0878d2681d7 0xe0407584c519f2 0x379c07d87c10176 0x266409f85870ebe)) (q (w 0x268c4548aaf1622 0x109473a89971592 0x32845c64905899a 0x9940878787098a) (w 0xe541cb87191472 0x373c5f887eb0f6a 0x59c2ea4a09884a 0x21042a880d906b2)))) (q (q (q (w 0x26641c0823301d6 0x22a45578b111192 0x379c53984251346 0x43c1b785870ebe) (w 0x39d44cb8ac917da 0x161c3af8de71472 0x13142938cea81d7 0x182c30b80eb0a4f)) (q (w 0x1dc26689051412 0x3ec212803902b2 0x29042c3875f1bce 0x2c44564813f19a6) (w 0x16c7318e75132e 0xabc2f9804c80ef 0x283c70389a281d7 0x29446338a331e32))) (q (q (w 0x398c07d8d3113ba 0x29843568ce682b3 0x17b44be4905884a 0x33e437f8a510fb2) (w 0xe5c3a0810f0ca6 0x2c445648bf10fd2 0x254c4cc8b65132e 0x1f043ae87931342)) (q (w 0x195c36d8d5292fb 0x1d2475c826b0fce 0x2b241cb83930e8a 0x26645b289971622) (w 0x223a4eec75d0f26 0x12346178e5f0c6e 0xe5413586230c4e 0x3baa313c617084a))))))) (q (q (q (q (q (q (w 0x3ae43f386570db6 0x1d143a4837106e6 0x26645b289971622 0x189a504c75d0f26) (w 0x43c77985a50a72 0xe541cb826b0c46 0x26642c384251412 0x2abc4cb8b111592)) (q (w 0x26844a988b51346 0x183c305875d0f26 0x2b2429346238c2e 0x188c52845279622) (w 0x8cc4be860b0a4e 0x1e1c33984250702 0x188e3ae8793132e 0x12ec29c8ca90c4d))) (q (q (w 0x33ac2d185a514a2 0x2fb43f4810f0c16 0x188c519836f0f6a 0x2c4455788b512a6) (w 0x268c4cc89a11592 0x297c3ae8793132e 0x109401c81591d86 0x24143c3867301f6)) (q (w 0x334c2c3805b1cc6 0x1de5208077027e 0x2a020acc23f18e5 0x207c488407780ee) (w 0x18ac31685630a0e 0xe5465283330bda 0x1ebc3a187b10f66 0x334c3f48bf10fd6)))) (q (q (q (w 0x59c6bf4623884a 0x2ec06c8d4b13e6 0x3ec21285510256 0x265c46480fb2032) (w 0x280c3af83ad0f2a 0x207c31640bb99a6 0x1c0c3ec89110bda 0x2d944ae8a2f0dfe)) (q (w 0x1e544d089531332 0x1ac443446278ebe 0x27fc67c886993ee 0x43c1c082330c4e) (w 0xe5c1ca833313e6 0x1ebc3da87b10f66 0x10943f48bf10fd6 0x265c5888ac91332))) (q (q (w 0x189e3af83ad0f2a 0x1f7e3d887df1e59 0x24160ff835708f1 0x1f9c6b1871b145e) (w 0x2e0424784950fbe 0x2abc4cb8b1112c2 0x1e544cc8b651346 0x18d4352860f0ebe)) (q (w 0x27fc29388688fbf 0x182c1c082330fbe 0xe405d89fd0c4e 0x2b244cc80fb084a) (w 0xeb43ca89971622 0x27e46698a030ebe 0x384a03bca4100ee 0x77c3e0817900fe))))) (q (q (q (q (w 0xd4c4868479146a 0x9741308a11001e 0x184c1c08e6304a2 0x1d7c07d8cd30c46) (w 0x10944cb8b111592 0x266455589a3155e 0x398c73a89a112a6 0x37e4444407f80b6)) (q (w 0x26844a9892b1b72 0x1fac3f487b30f62 0x2ee73a89971622 0x1acc0ac8df904fd) (w 0xe5413580bb14d2 0x1d043a187b10f66 0x1fa45a68bf10fd6 0x26645b28b110ebe))) (q (q (w 0x109473a89971592 0x9fe05c800e8177 0x219c5cd825b0246 0xd4c4ee88511422) (w 0x2924420835906a2 0x2c444cc875f0466 0x265c4d188a9155e 0x184c30b84251cea)) (q (w 0x184c53483810d66 0x334c09f807f0176 0x2a0402d8e6301f6 0x22203fc0771482) (w 0x18b41cb81df021e 0x26842f68ac912a6 0x1ebc7888ca5132e 0x334c5df8bf10e62)))) (q (q (q (w 0x29743098e63084a 0x207c23c408994ca 0x1304135829b11fa 0x1cd439b858d072a) (w 0x301c78c87990ce6 0x231c4818b071b36 0x26dc4da89b1155e 0x242205dc613084a)) (q (w 0x194c32b8dc70a22 0x8cc4548b650c47 0xe044d189990242 0x1ecc7618a5f1e22) (w 0x22439887410f62 0x184c05d8bbf0fd6 0x4fc03f8a5d14ca 0x3ec520842519a6))) (q (q (w 0x1fe02d8e6300ee 0x254c3d78fe51111 0x26846e7815d1256 0x39d4309895f132e) (w 0x280c4fd83ad0ebe 0x16c03b807f13f2 0x27a4520842519a6 0x12542858de480ef)) (q (w 0x40f450b407f8a66 0x39d40fb89a3155e 0x334c03b805b1cc6 0x2ee3e08fde8113) (w 0x15b454c848b0e25 0x224633825d01b6 0x398c73a89991556 0x1fa044c07700b6)))))) (q (q (q (q (q (w 0x2aac3af86b316ba 0x55c499407f96ca 0x1d7c52a8fb710c2 0x246453f807f109a) (w 0x2b2423c8351104e 0x254c58b8631132e 0x2abc4d088b51ce6 0x17dc0fb89991346)) (q (w 0x4842938a688243 0x29fc044807f14e6 0x184c4138de71232 0x18c41a8860b0c2e) (w 0x254c7398479162e 0x26644d08aaf116a 0x1d7c73a89971346 0x7dc669813f0bee))) (q (q (w 0x2904212805b1cc6 0x2a04531803900ee 0x23fc52784e080ff 0x1ad47f6848f117e) (w 0x4861268ba08113 0x55e04388bb06b5 0x37fc1ca415d8146 0x5741adc329065a)) (q (w 0x2c5c318840d0c2e 0x2abc4a9847908ea 0x268c4d08ac91622 0x1d7c1d68795132e) (w 0x27e450184250bee 0x1dc0fb807f13e2 0x2f7203bccd300b6 0x9bc688407f84de)))) (q (q (q (w 0x1de03b8a4a8a4f 0xb8c18b8a970fb1 0x3ec56346278f82 0x285a420c0770fbf) (w 0xf6c3d4486184b6 0x210642089e890d3 0x612444c0ff1ad5 0x100c2a7893383aa)) (q (w 0x8ac114875b07fe 0x257e3e08fd906f6 0x285c4bed00906f9 0x238472e83db13bb) (w 0x27fe1d48425169a 0x123c4f08eed0ac5 0x3e4c3d549e18ec2 0x3a1c53a89e10ef6))) (q (q (w 0x17dc4ff8a7b07b6 0xea421281f7100e 0x2b2c43b49e194c6 0x336c4af89ff9476) (w 0x9bc53683db0efa 0xea4212818b100e 0x222504c6130c16 0xd44418884d14fe)) (q (w 0xea40fb84791ce6 0x3b7462740898ec2 0x2244718aab1542 0x3a1c7c98a750ec2) (w 0xf6c3d586a314f6 0x201c2fb8a091a3e 0x27843098617084a 0xe44208a4114c6))))) (q (q (q (q (w 0x14fc091407780ee 0x1dc50040898a76 0x1cc43a185c080ef 0x17dc0fb88071682) (w 0x17065b1895e8753 0x34fa03bc0771495 0x1dec5718c450e1a 0x1e4a420c6bd0c82)) (q (w 0x198c4cb495f8d66 0x10944038de71d5a 0x287c6328c7c8cc7 0x40c2c081f70952) (w 0x13ee28584fa93c3 0x201c81388771435 0x1e1c5c08a269413 0x28246fb82d70466))) (q (q (w 0x268c4cc8aaf16ca 0x278451286b30f26 0x276408185810916 0x27865e28549100e) (w 0x3012504cbc513d1 0x28542578a0d8f0e 0x15fc2c08c670bfe 0x268c5578e5d0206)) (q (w 0x3a02507c549100e 0x1e4c08185810952 0x198c5048549141e 0x201c4f08425027e) (w 0x3d4787845e9427 0x96c00789910a06 0x274c5cd8df705ae 0x29cc50a8f790d66)))) (q (q (q (w 0x1e1c7f342d78206 0x17fc301848b05ae 0x3974081857f0b02 0x268c4cc8aaf16ca) (w 0x398c5e28549100e 0x2b942ff862085af 0x2e34262857f025e 0x1acc53981030f0e)) (q (w 0x284c16b87931f6e 0x278421286631412 0x15244038039027e 0x4be02d8e6300ee) (w 0x286216bc3531979 0x29f466a82d718ce 0x160425489850f0e 0x40c2bf8aad0f7a))) (q (q (w 0x22c22f49e18a92 0xffc19080f500fa 0x37dc171862504b6 0x27fc55687bd0206) (w 0x28644e98cbd0696 0x201c13786a905ae 0x40c51584251cc6 0x1f62ff89eb03ee)) (q (w 0x29dc03e8a0d14f9 0x7dc2bf8aad13c2 0x28ac4f584250206 0x398c5e28549100e) (w 0x18b4694863080fb 0x289c58889531db2 0x3c643c389971342 0x1b643de8a1f130a))))))))) (q (q (q (q (q (q (q (q (w 0x16042f68aad0952 0x289408181f70afe 0x2f142a4880713b2 0x185c47c8fea8117) (w 0x1a1473987e9097e 0x7dc44a88e11362 0x27a44618ac91182 0x1ab47708c251e32)) (q (w 0x3d6212880704de 0x1ef452b87871309 0x16042ff84af0952 0x283c78c81030afe) (w 0x1e62190c549100e 0x180c7f34625960e 0x40c3c3857f0bfe 0x3d4504832114e6))) (q (q (w 0x1cdc3ae808b084a 0x1f409787310e66 0x161c02d813f1cc6 0x1dc01c8bc50a92) (w 0x40fc385407d9402 0x28ac6338ca5140e 0x7dc385408b8f82 0x1ecc245900f0b0a)) (q (w 0x34cc75d85fb0f62 0x184c40385570fd6 0x2c444cc8b651256 0x288c1db8f11132e) (w 0xdc007412f8d66 0x27646688c710643 0x17ee3e083ff0452 0x17ec0fb8fe50c59)))) (q (q (q (w 0x4bc20b8bc9027a 0x1f041c0808b144a 0x2abc4a98d5b1436 0x265c4d189a11622) (w 0xedc40385571e22 0x16c51186131456 0x1c946f9412f8206 0x286c50f86a30546)) (q (w 0x2c1c0458f190f32 0x155c4db89b1155e 0x40c51583b7100e 0x254c58a413d944a) (w 0x329447385ed0e16 0x356c50d87c10116 0x4bc3ae8a25027a 0x27c451186130206))) (q (q (w 0x155c01c805b1456 0x22e03e880700ee 0x18142ab8fe12071 0x2a54138412f994a) (w 0x11e450883510c26 0x4bc0fb8e731cba 0x398c21287c118ce 0x265c588892b1592)) (q (w 0x201c67689a3155e 0x4f63028c0a825f 0x28d46708a951ff1 0x27a40fb88771ce6) (w 0x24ac097813d04e3 0x2b244d18aaf1622 0x10944038ced132e 0x204c593412f9cc6))))) (q (q (q (q (w 0x1ec43d986228bf7 0x2efc35987eb0e82 0x201c4f189e50c26 0x17b457f8a6c8c47) (w 0x17ec31181f7194a 0x201c3e083810466 0x1d5c65245fb8206 0x9c4311ccaf0c0a)) (q (w 0x2d944a9812f0bf6 0x24ac5888aaf1152 0x268c4cc89a11592 0x198c0818ced132e) (w 0x201c03b8039027e 0x398c045842500fa 0x2e5407a412f80b6 0x3d62128807184a))) (q (q (w 0xd4c2068e2114a5 0x9c65358a111826 0x17b413886131681 0x7dc3e08c67194a) (w 0x9c6403813d13d2 0x3c645358c1314a5 0x23945888b070d3e 0x9c451d887711c2)) (q (w 0x40c09e89e901ea 0x398c2128807027e 0x1cdc399873100b6 0x346c14d8e5a81eb) (w 0x163478c879904d6 0x2c1c1ca8c25152a 0x26c455788c71206 0x184c5df89b7136a)))) (q (q (q (w 0x1cdc3ae80f514d2 0x1dc09787310e6a 0x22c212807d100e 0x209a07ac05b1cc6) (w 0x1c8448489890a5e 0x4f640384b2825f 0x4ba07ac0f51501 0x1fac31783330cfe)) (q (w 0x254c1ca8a950b1a 0x1ecc564892b1622 0x26843a287430f62 0x201c7888dcf132e) (w 0x9c630983ad084a 0x9c43988fe51681 0x7dc09e89f30f82 0xeb4309862313aa))) (q (q (w 0x109407a8a0313f6 0x201c03b80390116 0x1924584403980fa 0x22e0818ac680fb) (w 0x100a01cc03900ee 0x292a03bc3ff1266 0x1ccc32d40398072 0x12f46e040f58caa)) (q (w 0x76c65342718d5e 0x12a42648e190b4e 0x12ce3be8ea30b02 0x17ee0fb840d08e9) (w 0x39d2311cbb313b1 0x139a32ac807157a 0x28c31844e787ae 0x57232dc1ff08f2)))))) (q (q (q (q (q (w 0x57623c8631065a 0xe2331c6171fb5 0x1ac4550470b9336 0x2d3c2d149338ebe) (w 0x140a2d1c7c10b4e 0xf5c1be498599e2 0x74431049898206 0x279609e8a6c93c3)) (q (w 0x3952336c6c10cd9 0x190c7e249ff8a96 0x1d3631a874c9413 0x2ad2506c8f70981) (w 0x28346664a0f808e 0x1c2e3858a82941b 0x12a46068f770b01 0x28567a98e889427))) (q (q (w 0x19c433584ad1b3d 0x387450a44ad8d92 0x289e0ae87e6942b 0x181c517c7150fb1) (w 0x198c6bc85669467 0x12542b24a39900e 0x292667286089483 0x2e8a527c5f713d1)) (q (w 0x3cec5244a518d9e 0xbfc0cb4a498fae 0x295e01e814e85ff 0x184c5b48509093d) (w 0x29ae6bb8005024a 0x1f5a539c0990299 0x210c48c4a778f82 0x125c26c8533009e)))) (q (q (q (w 0x1594318814f013a 0x210e38887d8809f 0x9a55ec3310d05 0x24647da4027807a) (w 0xdf2563c827185e 0x33459c4acb87b2 0x32cc1cf837d06f6 0x382a572c77f0786)) (q (w 0x40f43188513012e 0x26e400881f70332 0x2c2411789bd001e 0x14e429d89c90f16) (w 0x36c3af85650ace 0x2c564038f749393 0x263a59cc70b139d 0x7c027498f8c02))) (q (q (w 0x39c26b401f8aca 0x53c0a682ad024a 0x266441c88a91b92 0x2d363af8bcf1346) (w 0x158c74987471929 0x26644b08aab0aca 0x1d7c5e786ad132e 0x20dc3d8871c969f)) (q (w 0x14cc48a8913123a 0x1ec47fb891496bb 0x2e5631787e90a66 0x24425d0c6b51541) (w 0x1ec43d9841311b2 0x27040ab48d98f6a 0x9cc09249c191b2 0x219440e814d10b2))))) (q (q (q (q (w 0x20c40978adf05e6 0x1d1c3f3832d02ba 0x158c073874b0e86 0x2d7427b8507092e) (w 0x266441c8aab1e6a 0x1d7c5e789971346 0x184c318866310f6 0x7f423c82170c5a)) (q (w 0xe02179c8070cb6 0x33d446c4859953e 0x12fc5a74ba38e86 0x2d7427b8507025e) (w 0x2f3c4cb8b11109a 0x104c3718b4c969f 0x2d3c02486b71a52 0x213447c886511a6))) (q (q (w 0x1f9c0ae832d1fd6 0x265c58886551746 0x2abc32d887b08f2 0x2664555875f1346) (w 0x18b430986310cc6 0x2f3c4d0895303fa 0x1f520aec8070772 0x1f044c786d91092)) (q (w 0xbcc51d8d291266 0xd4c203834f14da 0x18c4305861302ba 0x2c4432a818b0c5a) (w 0x26844a98999132e 0x2f3c4d18aaf08f2 0xbce40381fd0772 0x1b8e77a84071475)))) (q (q (q (w 0x1f5c53b87db0f7e 0xee432a82f30bda 0x2ce4540881303fa 0x2d3626c8b5c85e7) (w 0x3942b68497029e 0x57433186310cb6 0x2aac4d18839155e 0x21ec4cb8b111332)) (q (w 0xee45e789a112a6 0x27a20aec1fd100e 0x293c0ae8b4f881a 0x2ce40fe83b90caa) (w 0x1cc464c415d85e6 0x5760ae8a8085e7 0x18c428980691699 0x15940a7887b0cc6))) (q (q (w 0x2aac43789530342 0x23944738b111102 0x10342fd88e111c6 0x55c02485328a27) (w 0x214a5aec8271232 0xb642b1874b0e8e 0x2d7414c84f70a0e 0x5345ea8e9302ae)) (q (w 0x22b4092841318ae 0x21c426886511ae 0x107c21283f110a2 0x20e44cf84270852) (w 0x26645558f351346 0x18b430986310ebe 0x7f45e789a112a6 0x234c43142d9900e))))))) (q (q (q (q (q (q (w 0x5345ea81250826 0x109416c809d0146 0x268c41c8429083e 0x1d7c4cc8aab1e6a) (w 0x254c31686130c62 0x201c0fe8bcf1342 0x49404e900685b3 0xb640728149029e)) (q (w 0x3cd431686310c26 0x268441c8aab12a6 0x1d7c5e789a31332 0x10a421281fd100e) (w 0x2e8e1df8b8285b3 0x32942ef8a971d61 0x286467987c11792 0x107c20b82d91476))) (q (q (w 0x390a16ccb3902ba 0x204c5e2c7d70f82 0x57420f82d90bda 0x1d2c13d885285b3) (w 0x136c2b1827b8d02 0x14cc02484d909aa 0x301e61782cd0c7e 0x28ec605c7c107fd)) (q (w 0x1434285830b058a 0x267c20f8417180e 0x18c4459899712c2 0x209c48c889d0fc6) (w 0x49462b8e93029a 0x184c21283f110ca 0x268c41c8f350c5a 0x21343af89991556)))) (q (q (q (w 0x26844a98429084e 0x301e0fe8807179e 0x158c166863f04f5 0x136469484d509b6) (w 0x3a4c603835315be 0x49462b814d01ce 0xfc44268865113a 0x267c2138429084a)) (q (w 0x268c41c899712c2 0x1d7c4cc8aab1e6a 0x18b43f186130c62 0x7f45e789a112a6) (w 0x2ec51d427b900e 0x3a4c166830b0dfe 0x5340928863123a 0xd5c04e8097029e))) (q (q (w 0x18c4309827b0a5e 0x254c79a887b0c5a 0x268441c88b31556 0x1d7c5e789a31332) (w 0x7f4214841f084a 0x204c14240bb900e 0x394166c9eb04f7 0x2b5c0cd463f8f82)) (q (w 0xb3456bc40d08f6 0x59c0fe88070c7e 0x2eda166c7c11792 0x18fe1df837d019e) (w 0xb3213dc7c104f5 0x2f2431f8a0306a6 0x105c05d8a2b1476 0x2ce40ae841f084a))))) (q (q (q (q (w 0xb147c040bb85b2 0xb363e083ff0fb2 0x39c0368bb79476 0x21142f6841f082e) (w 0x301e2148427106e 0x2eca609c0131ccd 0x304c5db4c3f877e 0x107c20b8c07029e)) (q (w 0x17dc2f684270852 0x268c45988390bea 0x2ede40381fd179e 0x27644f1878b0749) (w 0x43c0468215036a 0x53470882eb0c26 0x24c67882290c5e 0x1f641c08063012e))) (q (q (w 0xbbc3e082cd07fe 0x254c4d188b31072 0x201c51d80911342 0x107c212841703fa) (w 0x27cc1df882e80c7 0xb348138287137a 0x36c5be814f0126 0x7f45ea8bb700c6)) (q (w 0x17b4177841f082e 0x22cc41c875f0bee 0x18e4038bcf1346 0x1f6416286ff061d) (w 0xdf2166c7c107fe 0x409c4f98bb7877e 0x36c073806d059a 0x27ca603c41f082e)))) (q (q (q (w 0xb3481389db187e 0x2114603814f1826 0x11941ab8353106e 0x268c41c88b300c6) (w 0x105c0fe8807179e 0x17b42138429083e 0x27aa031c5f50bee 0x17dc0318a3b04f6)) (q (w 0x2ce438582d90176 0x18e0ae841f082e 0x280c05dc63f1791 0xee41da8a2b1476) (w 0x105c212841f00c6 0x368a031cb3902ba 0x189c4ec415d9bf6 0x50c1c9427b940e))) (q (q (w 0x2752166c26b0552 0x9ec16689ef062a 0x117c0e781d50806 0x73e06d87c1064e) (w 0xb66514815d1401 0xf640e78315909a 0x39c713837d0702 0x2d320e7c0db01ca)) (q (w 0xc9e0a78565092e 0x275412d861d001d 0x213222fc9ef13f6 0x117c30ec15d059a) (w 0xf64580822904f6 0xdf41c08bc907fe 0x39407381cf1c4e 0x21ec3e0832701b6)))))) (q (q (q (q (q (w 0x73e31686130c62 0x224436d855d0cb1 0x1ec43b086370fce 0x20744b6890b0d72) (w 0x9bc133838f1d26 0x37c07382b10552 0x28a41ec8a0108bf 0x53406d8e2706fa)) (q (w 0x3bcc297809d029e 0x21ec3318631039e 0x2d9443788a512a6 0x2abc5648b111556) (w 0x238447188e511ce 0x1e3c0fe880708f2 0x189e56482d8839f 0x235c209847511c2))) (q (q (w 0x3941a88851109a 0xdf41ec8e2701ce 0x7f44038a0101b6 0x36c1be83d907ce) (w 0x25343a285a88c7f 0x185c33181171682 0x28022d4c1fd100e 0x28a42d4863f06b2)) (q (w 0x36c713837d07b2 0x2aac43783268c7f 0x238447188e51622 0x29b2193c63110f6) (w 0x350c58486931892 0x3406680d10746 0x235c209818b021a 0x1dfc1f3835110a2)))) (q (q (q (w 0x85c50086b98786 0x18b43058613064e 0xcc31f81fd100e 0x55a4b6ce271a6e) (w 0x1f9c30586b9065a 0x85c1798b410d3e 0x253c5888aaf1556 0x201c4b6894d12ae)) (q (w 0x34dc019863f03fa 0x1bec708469f9c4e 0x3441d184031612 0x2e0c00780cd019e) (w 0x34dc019869f1e92 0x1f043bf83c31c4e 0x97450b469f839e 0x24a401386268d73))) (q (q (w 0x125c283850d123e 0x1ae453a89210a66 0x213448c88d70826 0x189e1a8882710a2) (w 0x18c419382171402 0xf641c081fd100e 0xcb418a496d86fa 0x159417980190fce)) (q (w 0x2c4441c8aab029e 0x25344ab894f1592 0xdf41ec896d169b 0x29ea4b6c1fd100e) (w 0x1c944198d3f1842 0x53c490887114ea 0x209c48c8b5d0a66 0x9c564815c90e3))))) (q (q (q (q (w 0x141c286891f1252 0x235c2098871092e 0xd443138851109a 0x85c5008a2903fa) (w 0x7f44038631064e 0x9e0fe8807169a 0x2f242018ecf1611 0x284406780d10efa)) (q (w 0x281c0198d69001e 0x3d241ec8e1706f6 0xf9c34f896d004e 0x9e0e7863f0f82) (w 0x2d044a78aab05e5 0x143640386170cc6 0x3272313cdef029d 0x143401380a30136))) (q (q (w 0x7f440381cf0c7e 0x2f741998314804f 0x2b2c0e7ce271452 0x1f9c19380db01ce) (w 0x239c5648b1112a6 0x1ed45a0861711c2 0x1ae418f8a16862b 0x1a143548a750e4a)) (q (w 0x18f4162852d097e 0x26c42ea83fb1ac6 0x230c46088cb112a 0xb6455a881d117e) (w 0x184c30b87b5100e 0x21f40b888f906de 0xd447f58851109a 0xd2c6ae86170c1e)))) (q (q (q (w 0x201c0fe84791452 0x1ed45a082d99402 0x37c0738a3b062a 0x201c31880db1c4e) (w 0x73c3f3431f83fa 0xc7c4a68ac91622 0x185c06d80e71596 0x201c0fe87b51682)) (q (w 0x3dc4f441cf9476 0x18fe019831f801e 0x18fc126c24d142d 0x357431fcd371c4e) (w 0x1a7e40381fd062a 0x2b244648b111b2d 0xb6401e814f10d6 0xdbc6b6811302e2))) (q (q (w 0x21f46ae860f1452 0x7f423c835110a2 0x1ed45a08617100e 0xb6640381fd062a) (w 0xca43f38af517b9 0x27c4438c157065a 0x2d0430b869f05b2 0x28ec18a84790f6a)) (q (w 0x201c3188027039e 0xcc19d42d983fa 0xf647a48d371746 0x21c4311433b9596) (w 0xb6414983d90676 0x11e43da8b410c2e 0x201c0fe83151aba 0x3a16cc0271476)))))))) (w 0xe8c01980b9044e 0xf0c7138d37024a 0x1a7e08783850efe 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1623493642814782324740),(15,3925393985485978377928578539292010473626697741),(19,12756597250519211564837335055705410110620760253754199435935769),(24,1026932878649893005),(28,9371810772942152786038),(39,3925393985485978377928578539292010473626697732),(40,77077544427637189358575769),(41,972894629782691993),(43,905319193217540233),(44,70125113957525223174881425),(45,1144019870750548086),(47,495233748711197219786698440852),(49,5152346121667162397620632086388772),(56,8117436673481881297029),(57,102815948365981),(59,9224353924389289558162),(60,923325895078477957),(62,1108012516020543651),(63,93696436957031684236566569),(65,66498742336049359281455145),(67,222654191878160),(68,10256772556582583205911),(69,16711852185),(76,1585337443886964745),(82,129660245848911147956273160),(88,8560118005452542083217),(93,104466155495593),(101,15237393441090730926099),(117,49186790657690542240796475388997074960),(122,13134568226422339960868),(128,8449581680390569140357),(136,2596448042192128384983836318179347),(138,26295833830209098598187012),(144,1062952328209211555),(147,140200686051481),(150,9408947463716861059216),(151,33551602663466231474274334),(155,76774833298840821064843447),(156,4990037328446152376214733440073880),(158,38386604799001366358327325),(162,1121506819476488249),(168,8523251546599267180693),(170,136904701305001),(171,1807988108998335512592),(172,881448370657337264749968433157),(174,7971754532725062734998929022255108),(176,7969961814929762885780),(177,130873267206016255668912160),(178,9371810781188489994358),(199,12987084340324968144917),(202,75566497671438363453071514),(211,71334777610872354512281755),(228,130869688240410236721250326),(231,22746693373148690387463727969430553399007002140688),(233,117658147291287),(246,84626873593023827017891857),(252,96718788228420167501291537),(256,19344510362924130330935312),(257,95668317429913),(258,9445881489759491457181),(264,105563922071704),(265,136903493345433),(267,96718751334933120869138457),(270,89070979162258),(274,12544308434414017814548),(280,42207978898540510334971110010352074915),(289,3763523139639647027204),(291,1040434329870999715),(294,11074297900),(300,125905424130194),(303,8707894651364685750405),(312,7261949424761281343178090410745894),(317,56523997452032993808187420),(319,10872717331),(322,1153058956312535197),(323,837764099160416317),(337,792320315454636805206386778153),(350,1040432681274597526),(351,10330505479787026522132),(353,1153058409174073513),(356,99135643833548586854195208),(358,421999317675455797917186601776093396672533),(360,1153058959198560421),(363,201468430974753763099482958174397416153120),(364,144817157641516650920811828329395662994523224938527997467499372560),(374,128655344099495),(377,1531291499445788692),(383,5760474216501333891119185895047188),(392,1212453),(394,29324153215974132610548266876112468560535441580048),(398,7220973626086137346667485489569890),(399,89070442151964),(400,108312969625746),(403,263426993890344174526472204495733299020921817616515088),(411,124825649438156246720266278),(413,1121496923870953500),(414,131403519107230),(419,9445881521099733590183),(429,63476924662657902754529180989125959727),(431,97318390276254),(432,9445602261634725028000),(434,4649079464413601824814),(436,1148554805519777849),(437,797232803100295327),(438,105564995911839),(452,1022577162761974256911493046327),(457,11437260579666835849238),(461,7379161548077886939161),(468,455600322205647692133208408093),(483,6653284013773255429744325292130308),(487,12349374485),(494,58336906516562834594365585),(503,15906218084),(504,1783495275789672464),(514,619040748813742610065285988506),(522,12987084339227469807647),(533,1783460091014864912),(537,63476316190369793204402951771094458388),(541,38083487868852574695440400),(543,990887036314665093),(551,1126002723462176941),(559,6557215313031113237847027430212028901978586865329069406688030376626837020570535763976),(560,5679210876330948822257730150629380),(587,1531270607986597908),(592,11953940565911115702281),(595,1031445275377049801),(598,9187541524126987747474),(599,1053968221517553861),(601,5152348602988772616582169418678420),(602,140753327726749),(619,16624242828369326241873924),(627,15369314457),(632,732891937394493123879929782280),(633,7140274777203162990485819206402078),(637,490950639540117548),(644,1585337443887456288),(646,2576158201321463583983241535938580),(649,11693429356595895072999214723007313331029197135892),(652,11843386222602208837688),(659,886400735498763035597401940009),(666,15053110669932885622814),(675,14942268070955837972498),(681,1126035161941237907),(690,1531274456545656852),(694,12544330952411214749716),(695,1108012516758986965),(700,140754267496677),(718,9187518999530573209753),(721,76775866316508947994337430),(724,2576158201320725700706197280383001),(736,9076766461001670557849),(746,4259869748842425809506429084599448541866442768),(747,1022641235424445849946437165076),(750,9445881518899032973502),(761,89464347826477860678582277),(765,96718788228421268019716125),(774,3911137633424881598480),(782,231996578973279898927290404784928528652767556695883780),(785,828762398336139292),(786,1896085819988181048),(787,13023653535211940118536),(799,136901478940700),(805,107600485893723258083909730),(810,314473343120769192952202723360),(813,871606506445257733636612358161),(815,5050896940586398461057778566004888),(817,12987084358468990672927),(818,9482747985449224675481),(822,8523427210626449350820),(842,5172633493308279950214278132719766),(845,1071984270166769830),(847,10257511201900811501591),(860,15369281580),(866,71637488915331101794599060),(869,51513264203524986388969750141889331220),(881,1067472970937016381),(884,11585037197538547228698),(885,126941712560545388294848554),(890,5192928283521803754940005034410142),(899,200118431940652),(901,139650862882934),(905,1031432078418542755),(910,945824880326280696911654010927),(914,15905620012),(919,1153058409375523017),(927,84627131914996503032307732),(934,888877824798355359151256387634),(972,1693423836756508728),(973,9076766459352336089241),(982,472931785319265431899316387872),(988,15054074455645969932308),(994,77380661402825826055708865),(1007,16711393433),(1013,14093889002892771967038),(1014,1144050659156230263),(1021,1153061708313116862),(1022,12655042961845429108792),(1034,421969742859624679213267400062469937430532),(1035,213862125879372),(1036,216056316706820),(1037,27202085455049552476389380),(1038,218255339962372),(1039,224854490333217),(1040,220459195646028),(1041,124521868339641412000743429),(1042,224852409729028),(1043,224853215133712),(1044,126033025614159698469126149),(1045,128450877253388956818538501),(1046,299612925304997153128940077076),(1047,12349415587),(1048,217706389553168),(1049,3481897),(1050,12953510036),(1051,213858098855952),(1052,3547417),(1053,15237542081323005001750),(1056,76775977064535081243558056),(1057,137454323204301),(1059,3219725),(1060,130307833151588),(1061,71335257415371104779002013),(1062,215507366297616),(1063,126034132481866612198375459),(1064,220455168622608),(1065,128451984121095870547787811),(1066,487303957775044286251988678992109318160400),(1067,1153058409308414153),(1068,11342610578),(1069,108203214755541697383677987),(1070,3219733),(1071,3252501),(1072,11074052140),(1074,3252503),(1076,1153058410315055257),(1079,3449113),(1081,3514649),(1082,12987084339226731585561),(1083,96718788228421268221132829),(1084,3219739),(1085,12987084358468923727904),(1087,3350811),(1088,3416349),(1090,3547421),(1091,14499546213186808733714),(1092,101166680842373),(1093,128452869835063674763231274),(1094,767577835167466965706813341700),(1095,126035018231867610875183154),(1096,130568490055422470280331314),(1097,3481929),(1098,3481959),(1099,3219749),(1102,3252519),(1105,2353026940205645760928668862193700),(1106,3449129),(1107,3088681),(1108,3547433),(1109,3219755),(1111,3416365),(1112,2793773),(1113,3547437),(1114,3514697),(1118,84931392538783061891235862),(1123,3547447),(1124,3383611),(1125,3416379),(1127,3547451),(1129,3219773),(1132,4686026979261928538140),(1134,12953354393),(1135,122060489269402),(1140,21270102396309607775916314000624058400),(1141,3187015),(1143,3219781),(1144,3252549),(1146,3187039),(1148,3252551),(1149,3285319),(1152,3449161),(1153,3514711),(1154,96718788228421268019716113),(1155,13872528074008995725368),(1156,4095654622005155168302),(1157,217710416576588),(1158,792320313167227029267520266281),(1159,3219805),(1160,224307486343244),(1165,3219821),(1166,216061149134924),(1168,30528513220555479160430617),(1169,3449173),(1171,15369437337),(1173,3383639),(1174,17181917277),(1175,316948316837138246792202813510),(1176,3800421132487614603289),(1177,126034981261805074778759204),(1179,12617996332616766644249),(1180,1121497474567348381),(1183,1010192623511919282263966466076),(1184,38690090668519285766406164),(1188,36573843380488864300204052),(1193,3514721),(1194,17181671597),(1197,269901457261914400895564660740),(1198,316949224417018739693548142628),(1199,930969599633477189229926088745),(1200,3383655),(1201,21270224053624494666641532201210404905),(1202,100059920670745),(1203,2231322579063310946032723608133657),(1207,986391133604241540),(1208,121510733242538),(1209,732891938021731961982089986073),(1211,120409074008211),(1214,12349448345),(1217,1067470223769706644),(1218,1067472972146000059),(1220,14295572633),(1221,8191327264458147430550),(1222,124826092412252981700476978),(1223,999919528229429405),(1224,981896881705017517),(1225,11437427216151650689062),(1226,1148547663124029610),(1229,1384601),(1230,192967377928208),(1234,1130524467246309524),(1235,1153058409174196425),(1236,16711688340),(1237,11611046021),(1238,129659987594501263653478408),(1246,10872922261),(1248,34894779011851063182385253495915405915672048533520),(1252,79616448804201226421717471722784771793263869147246089778014406964223420874776),(1254,1067474622017536173),(1257,15906586797),(1262,12349284396),(1264,139652943790241),(1266,64682217115145447672315933),(1267,100064081485887),(1279,120411020501140),(1284,129207985799332),(1285,1585337443887226897),(1286,970648358311206202707257393174),(1287,180755869978493892209957478404),(1289,8523427205130032324756),(1290,53171716242296394293606361263161925677),(1299,2341916613345624667413564438660312084169398595737966870558),(1303,137453719101613),(1305,137452712206493),(1308,3925393960064249569626818982066057899682201604),(1310,12544308438262509371411),(1311,1507349),(1312,12544240884268099280916),(1316,9445858982207117811868),(1318,12987084339223510261769),(1319,10469744725),(1320,1121515067961434281),(1323,84626873593025476285333509),(1333,1186377537513952382435224511425958066643791338823012869482471982497796),(1336,139652339515511),(1337,7140101465596482269956539945238545),(1339,17181671611),(1343,3763523139640452431888),(1346,1144031967324332116),(1347,7139725120943063408164640636682244),(1348,299617156656046268773308801044),(1349,126451958227045),(1350,126459139006569),(1351,15436529783),(1352,12987084338677445558301),(1353,846844682090599974905636642838),(1354,103374594950225399827062815),(1355,15705284765),(1356,10872889493),(1357,94019318333572),(1358,92919806836882),(1359,11342749842),(1360,1032477055450153654989126967332),(1361,113945538629749841471488036),(1362,1126020315916615837),(1363,3911115109376611991556),(1364,1343509),(1365,3416405),(1366,15705284821),(1367,3547457),(1368,9408947483511157735574),(1369,3481957),(1370,16624242828372074685399044),(1371,140200686051494),(1372,2629913),(1373,3088705),(1374,886400735498763035597200678959),(1375,21270102396309607775916315100404187168),(1376,1053968771944571045),(1377,1026915284316102803),(1378,75868581511854835132178579),(1379,58488628277434375728831376117750546448),(1380,3383607),(1381,16711491732),(1382,767561209928672056132652630020),(1383,1153058410315186345),(1384,140754200363191),(1385,11474419814281224454200),(1386,9445854497300731592857),(1387,21269514075191321759804067310416904212),(1388,71335257271255916770336908),(1389,7261870194180952373614738944606230),(1390,14295531677),(1391,21762362033678585266511876),(1392,106114550341785),(1393,609136625549358428175966994597),(1394,16711663799),(1395,8117540287063797284996),(1396,886400735498763035597200613417),(1397,108203177889075699699343401),(1398,93696104717478324525588505),(1399,3449175),(1400,3137879),(1401,742796666782169733297973993489),(1403,137454792908957),(1404,14295515285),(1405,14295531682),(1406,15369281682),(1407,12987084358468990853152),(1408,100065961246871),(1409,3088743),(1410,117112149655684),(1411,3449209),(1412,135255098540219),(1413,90720582148242),(1414,14295695529),(1415,96718788228421267482812441),(1416,3383679),(1417,125906430623890),(1418,38387674809249478100623380),(1419,12987084340326579052573),(1420,14295695507),(1421,9076770979996407218326),(1422,1121531562716471449),(1423,1153058409308528824),(1424,1148554809747972280),(1425,17181958380),(1426,38387933090666664973017104),(1427,140751784075421),(1428,1153038615077929004),(1429,1153058959466864813),(1430,140754267316397),(1431,8560320693827207323812),(1432,972894631593811989),(1433,74356833941526189823950994),(1434,3911115109377417396240),(1435,945824880326280696910781571127),(1436,139650862596120),(1437,1153058408234655928),(1438,14295695513),(1439,1026932878649893029),(1440,316951037953367145274854064160),(1441,732891937394475107832152924165),(1442,1040457421293019305),(1443,124825391170226766032961571),(1444,140754200232119),(1445,15906676954),(1447,85766269542445),(1448,136904768684225),(1449,13872496535616122003512),(1450,1153058407294771353),(1451,770206256258523282),(1452,3088725),(1453,13909367495868524560404),(1455,140754267447469),(1456,14462634679850527547410),(1457,12349284499),(1458,3416421),(1459,27204004024520708905459735),(1460,12544308435513730695188),(1461,16846266597),(1462,2190755283370137787889277928316969),(1463,127558718603437),(1464,106114751733918),(1465,869295345141883030),(1466,9076626847212655263888),(1467,12819243169),(1468,267425577257171164430682325012),(1469,106115691405456),(1470,10330428905398147907601),(1471,9445881521096176894135),(1472,13134626772667739963428),(1473,12349448361),(1474,9076626847213192241302),(1475,8560320698775009566884),(1476,16712130759),(1477,316949223900316227203183804448),(1478,8523368657784919367830),(1479,1153058409308397769),(1480,101166076862611),(1481,140754603049180),(1482,4259921471762197792150458514527349593365282832),(1483,140754266464349),(1484,12349448355),(1485,11611168916),(1486,1062977070912282820),(1487,1126002721985609872),(1488,1032477055339432654301127057444),(1489,12282339497),(1490,140204444549336),(1491,12544308438262644121620),(1492,140200686117008),(1493,21270102396309607776087473327257878564),(1494,13872528070708044431415),(1495,886400735498763035597200547881),(1496,2056396),(1497,12349415581),(1498,16711491741),(1499,12282306708),(1500,12349317267),(1501,49852094148566569341403767552728121356),(1502,9408947465916891193494),(1503,14093889002893577216062),(1504,13872496543863465844792),(1505,118761685950621),(1506,140752252780588),(1507,66497819940299978696794260),(1508,12752216218),(1509,12550619199),(1510,103367511400512091415044121),(1511,13872528070710259261496),(1512,9371810715761507786807),(1513,140200551866512),(1514,2596448046424512492315399908884512),(1515,316949224343038084972145934368),(1516,125906430795924),(1517,140204511797468),(1518,11437553315291949621286),(1519,1062977070777532579),(1520,8523395679382683590806),(1521,17114693825),(1522,968378385838825622),(1523,8707908163813708046537),(1524,1126002723462045853),(1525,21270224100671354906042739792535863346),(1526,11437553315291949621270),(1527,10330469437794794242065),(1528,14093889002891697963059),(1529,94905362591999278646181930),(1530,59153242260470949063039849106093047844),(1531,139652943298715),(1532,17047478427),(1533,96718788228421268019486729),(1534,1144051760346538171),(1535,9408947493956786569403),(1536,25993897523213369436422148),(1537,13134626775416653520932),(1538,135255702692050),(1540,8560320698775009304709),(1541,12752216234),(1542,1040457422299799716),(1543,120410819035284),(1544,1053959424484868244),(1545,22971287808256118655918089),(1546,97318457319582),(1547,122607426191521),(1548,121506639339669),(1549,130306759295147),(1550,17181597867),(1551,1126006022265561242),(1552,732891635790277066021579030536),(1553,732891636823294734149783724068),(1554,93695551328666912121307177),(1555,11611185298),(1556,8560320698774203957381),(1557,3088665),(1558,316949223900275679411294093332),(1559,4685950428514630352912),(1560,3911115112128210075664),(1561,9261256435132012273865),(1562,93696104717478324525719593),(1563,12953510052),(1564,8052849504587070771455789512204306),(1565,9076653869361651851427),(1566,3300891446511098657354710709095590715988320264),(1567,12282306717),(1568,990879889488969749),(1569,8707903660214080315556),(1570,76775866397583089350754502),(1571,84627500849882925092773908),(1572,999917328065290387),(1573,84627500849882924891447316),(1574,1153058408234418329),(1576,68916741670855888258506900),(1577,126034354072502717410082821),(1578,12544240880419002884116),(1579,10330469446041131466772),(1580,84628312673263600393175060),(1581,2056318),(1582,13134568225872584286281),(1583,2048704126141286925042070294044694),(1584,792320313167227029267520135193),(1585,968375087236694163),(1587,15369347220),(1588,12953395364),(1589,15369511081),(1590,631424986976067842369496899746),(1591,1107991623487504531),(1594,107598678076773038303813667),(1595,1121531562716307640),(1596,36573843258876829008003101),(1597,9076838520244976148649),(1599,262466260095942235262722129924),(1600,2988714853098133372944),(1601,9445854497299926286489),(1602,9224227823600662683797),(1603,6653175107998081659955539956252680),(1604,14295695517),(1605,108203214751036999385817126),(1606,93694961032856553415655449),(1607,74356833941526190025367704),(1608,74357461265933235666575512),(1609,89466672332408328712167432),(1611,16624427273292065200537604),(1613,140204511559873),(1615,2596448042191390533248481524785184),(1617,57430765657765661522428041),(1618,1144051760950378688),(1620,12101532526851584761873),(1621,9187550532427432140966),(1622,990910129817329812),(1624,1121531561642631337),(1625,136901949841558),(1626,1107989974219931687),(1627,21269412663145117332952779528645902361),(1628,101166412365970),(1629,106114214822036),(1631,1148555359436816547),(1632,38690090754112971480793144),(1633,1540295949854367814),(1634,8117409653533988520083),(1635,4650192679346953753542172177731869690672070694),(1636,131403183644834),(1637,583965419778733641545224454123686281289748),(1638,12618104419007823659030),(1639,963857191877664917),(1643,106115691372688),(1644,9076793500193768792262),(1646,107598235323379625314517013),(1647,463042169349179571497212215443),(1649,117659958976631),(1650,121510733267131),(1652,1765480877145907216),(1655,113643491687329514616594488),(1656,130307900031163),(1657,129205368479917),(1659,93998705413542317679689750),(1660,628949106344067751756489515158),(1661,732891031327367254858969456648),(1662,1126004372998037667),(1663,113643491687329512737407017),(1664,1031417784297619619),(1665,1153058409375342775),(1666,20106967047814817423495603954800590884),(1667,125352446599209),(1668,732891939128536614101445804040),(1669,881516070392483148200608563220),(1670,732891937394538162075562434568),(1671,8781695141208057897161),(1673,17249017982),(1674,3300651856152882949797695300215089977597427716),(1675,108203214751036998446268454),(1676,13208332683067693391913),(1677,3763460089245669244944),(1678,16711622720),(1680,17249017920),(1681,314454603700608953585051533320),(1682,1121523315238314168),(1685,146090526637718666236546646020),(1686,1153042463771328556),(1687,224307486367829),(1690,15369437357),(1691,16711606436),(1692,1121522215726686392),(1693,954852741670437013),(1694,136904768684215),(1696,14093889002891228201019),(1697,74357424237336548663902358),(1698,12544308434414017421332),(1699,12544308434414017421337),(1700,75264229359068208665256101),(1702,1878051627853185044),(1703,2393557092255555577392935643299860),(1704,1107989974219022359),(1706,74356833941526189823950997),(1707,131407546204334),(1708,881448370804924729788666847273),(1709,1720444882482896955),(1710,792320315454636805206386647065),(1711,94562362466345),(1712,15772459228),(1713,63473212966842433391069209999912189968),(1714,1531287651087982612),(1715,871611342148545205400550768656),(1716,38386604889075007904489492),(1718,38385793115236674801156116),(1719,9076843046387409870887),(1720,12618117933655130808342),(1721,14093889002893308551199),(1722,115457138711704186634117151),(1724,25692736069540179337207812),(1725,15237582612070249488413),(1726,141303888740479),(1728,33253131939832510932431732117450266018616617238563),(1729,84628312547162811229478932),(1730,792320313167227027617246027793),(1731,137454323204269),(1732,17248559230),(1733,17248010304),(1734,792320313167218022068265541673),(1735,11843381719002446831672),(1736,792320313167218022068265410585),(1737,15827558634415791964168),(1738,89467041267289802433413156),(1740,7261870194180952373618037546737705),(1742,7261909810680061145035885890830374),(1743,125909316288644),(1744,14610114065644726239257),(1745,6287839149721668752245907385352196),(1746,732891937394538163725098360867),(1747,140202900938967),(1748,66498742336053757865033856),(1749,1062944626661163080),(1750,6003850751135540083360996754907157),(1751,14905257468874591666192),(1752,945824880326280696911855312951),(1753,93695551328668561455898665),(1754,1071984270166646947),(1755,2531773935528590787552497903237215776657238207537581604880),(1757,8782540868951955669640180626825224),(1758,9076798001593969721415),(1759,3726688208735562776580),(1761,107598678076774687773073476),(1762,402942841365855493884212297054180364845060),(1763,89464606297072073175277604),(1764,1032478869355459468289701797907),(1765,1032478869355459469938767912995),(1766,1585337443752861719),(1768,107598678072269438676475945),(1769,164716274055689080509401953464277329584164),(1770,38690312092508462749507609),(1771,1022575349041176433238810968114),(1772,136901479923860),(1773,11007139987),(1774,17181802683),(1775,6715344507893325414428),(1776,314463067251288954506465132569),(1777,84627943648315082530856985),(1780,616564265785070709825361739938),(1781,14093889002893577404503),(1782,487326889899282490291595814244302061297734),(1783,2892057),(1784,732891939128536614101915607048),(1786,70126147119328882098208916),(1787,14295531673),(1789,216057726263300),(1790,1107986124788408470),(1792,84626873593025476553809925),(1793,140204444418241),(1794,12544321962255531089945),(1796,4685950428514630565959),(1798,7822288782596716560530),(1799,1153058408301600951),(1800,128654404575399),(1801,1126004372997906579),(1802,3173164278886158188548),(1803,16711524521),(1804,1121518367436087494),(1805,96718788507646094452654111),(1806,96718788228420168508170271),(1807,7859258841836089974932),(1809,7010591510957521068184),(1810,1148554810687684792),(1811,16711606420),(1812,89765140462371964467937312),(1813,9076667381809868628134),(1814,1148554810687865022),(1815,93998705134288352376651808),(1816,84628017358724685340286996),(1817,140204444500178),(1818,113943951975537682378072084),(1819,17181745372),(1820,32704912911199419471982784599190940700395056971798),(1821,1067478470710886572),(1822,1049464070926041191),(1823,314463066513419193757173227542),(1824,886400735240495098968614035497),(1826,17181663445),(1827,1107986675685179551),(1828,1153058409308160169),(1829,767547911855336759653988171780),(1830,12618469227620675018774),(1831,1026942225304035460),(1832,1153051261677510782),(1833,846844682090599974905636642841),(1835,1126035162545316050),(1836,12349317273),(1838,792320313167227027617514594333),(1839,4686026979260921790480),(1840,990910679707459780),(1842,12618104422856248696902),(1843,22971287808256118655918084),(1844,609131789255712101706524459157),(1845,1040435979809480854),(1846,113643749955257345633689655),(1848,1121514518205628585),(1850,13872523567108417134648),(1851,2596309380213084979235755401592840),(1852,9187586561773334487224),(1853,38387305887873854989656080),(1854,9445854497301805334697),(1855,1153058409173934249),(1856,109959283810345),(1857,75264229494199840073744536),(1858,96718788228420168508055569),(1859,1121523316177961144),(1861,55616823408919120069165201),(1862,32039854998550446904426512),(1863,973114566983012863045458378756),(1864,14646867932857311076356),(1865,1769961385082691605),(1866,973105498821880632916073168904),(1867,10330847748410300375048),(1868,76775976992468691112607896),(1869,21270224100661983849170143072477167624),(1870,16624611794784794387357705),(1871,1062977070777917636),(1872,314470321470415540719135735824),(1874,12953395363),(1875,13171520269062503202872),(1876,93696289311023149789667353),(1877,881516070650823149021578207252),(1878,113643749955257345566507049),(1879,9076870070184600985766),(1881,2454463750953809414862041415729188),(1882,12987084358468923686941),(1883,12987084358468923293725),(1884,36573991008492344140259364),(1885,115465033918148489647759422),(1886,777463219196379063835288641562),(1887,12953264275),(1888,15369437347),(1890,141303955857534),(1891,115457138711704186634354719),(1892,970660447938449839703319756816),(1893,140204444549304),(1894,126941933718786997387395104),(1896,1747441190741540880),(1897,16712130686),(1898,1058467422695686300),(1899,316949224417054747597094592529),(1901,9076838516946374041750),(1903,1153061708850053342),(1905,959382731456061588),(1906,122610177982655),(1907,130567825896064726594109508),(1908,107598235323386772274618404),(1911,12101532526851450347528),(1912,12987084340325773451281),(1913,12987084339226262118417),(1914,15906586668),(1915,105565330546713),(1916,12544240880419002884121),(1917,8412490009117312843908),(1918,140754267496621),(1919,8449581680390569533588),(1920,101166412365957),(1921,101166412406917),(1923,12544781329417523314756),(1924,128657693180061),(1925,93998484012079937745469490),(1926,126455314186407),(1928,13872496542762008059960),(1929,2924855),(1930,77380661402821417538936887),(1931,2454463748535957987331103617556521),(1932,13872528070707239198761),(1934,25993897577256564964868112),(1935,1130503570551480383),(1936,120409275457693),(1937,334877232196516829649340327827948380143762),(1938,201763470950416),(1939,10330428905398147923985),(1940,115457138711704186634616879),(1941,900812294652600457),(1943,58492035724723064898820443598993276945),(1944,5213124025835954586834444133531776),(1945,636367678935053050150688981144),(1946,12544308438262509412371),(1947,126034354072502717410123781),(1948,125908847124653),(1949,17181917389),(1950,17114800333),(1951,140754200354985),(1953,125357748199465),(1954,126459139391593),(1955,136354744041577),(1956,16711491747),(1957,9187550532427432255689),(1958,93696104703966974746763283),(1959,16711688356),(1960,14462540114705189806110),(1962,767558489734897463723427012627),(1963,609136019573621938838140371094),(1964,106115154288793),(1965,77682708241649615303295123),(1966,7261394823392441142178132672167959),(1967,51510160908199824601345341847800774660),(1968,93695551328666912121233430),(1970,96718788228419618752356381),(1971,12282175636),(1972,819750801170038951),(1973,124825317342716425280978979),(1974,101166076895385),(1975,338962116041915530417128072931203161063590),(1976,21269554694482611391354166521551462425),(1977,828752502262538386),(1981,15839494331),(1983,12282208409),(1985,7121298997547969519769),(1986,153388986376277),(1987,103367511472574634396368969),(1988,93696215524046854884311065),(1989,792320315233275876321805074477),(1990,137455665512641),(1991,140754267357357),(1992,14757800599428658323474),(1994,12101960385858816737288),(1996,9076770979996406825031),(1997,1121523315305275561),(1998,990910679573217413),(1999,1053963822531330235),(2000,14362787959),(2001,10330469446041131466760),(2002,819750800968704165),(2003,963886882651070610),(2004,84627131914996503032307720),(2005,77380661420849021799080155),(2006,1148553160078016699),(2007,8117540287063193190533),(2008,6490688017555292704873859384606729),(2009,1126035162142490787),(2011,1026930674324283433),(2012,9224371956933029716122),(2013,1126035161941205139),(2014,140754267365533),(2015,66498004335678723170951316),(2016,125357748330601),(2017,1126035162276864210),(2019,140200686059703),(2020,9408947492308324499622),(2022,631424986976139915359516344478),(2023,75566940555442764249710789),(2024,118211795460249),(2025,14362337399),(2026,1148522371134759059),(2034,1144051760950149213),(2040,316949223900316228302896824349),(2042,12618144968447034564678),(2043,118789948861484240667844640),(2046,69823436044559764602167446),(2047,1040450275608289433),(2048,13872528070710259392553),(2049,5071211536932491245944997273682070),(2050,75566940379785334338379926),(2057,36573843258874629246492701),(2059,58492035724723064898820443598993260561),(2060,15369142418),(2062,12987084340327048912969),(2065,1117009268035199030),(2067,837769594772398143),(2072,2596448046424512622934634455826454),(2074,1031441425005617305),(2075,16322195845417702990692356),(2078,792320315233275868624284024861),(2080,15839494348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219434f888d02ad 0x159419680191062 0x2aac3f3814f0292 0x253c5648b111072) (w 0x73c16c894d12ae 0x1ed45a086130c2e 0x201c0fe831508f2 0x28a20e7c0271476)) (q (w 0x18c4779852f08be 0x21bc4528953029a 0x239c5578b1116ca 0x11e447088e311ca) (w 0x2b2c500804306b2 0x7f43c780db1c4e 0x29340a742d9900e 0x2394473886f12a6))) (q (q (w 0x2fec313865a862b 0x183c0e782d9062a 0x9c51d87b51682 0x274a013c1fd100e) (w 0x293c50b8317154a 0x1f641c081cf8f82 0xb662f68a3b0f82 0x1c945668dbf1e15)) (q (w 0xcb61b787b50fb2 0x169400780d31f7d 0x285c5368b9b04b6 0x278477a87db0f46) (w 0x1d3c3df837d0702 0xcb4069c2110eae 0x36a45148a011baa 0x201c38582d907ce)))) (q (q (q (w 0x39c2f785f50bda 0x389c2b0855b01be 0x18c01380db1596 0x26f216cc70b1672) (w 0x376c10e432d80e6 0x285c0e780730702 0x28ec3e087d9149e 0x21bc15f41cf8bda)) (q (w 0x29ec5f088cd14b2 0x1b9c38d860b07f6 0x1ed440387e70fd2 0x223c2ac86588ab7) (w 0x5c42ad89af16ca 0x2cd4428863710fa 0x1ed42f785f50bee 0x38bc61a455b8ec2))) (q (q (w 0x274c2a7855b06a2 0x1bfc3928a1714da 0x44c069810f0fb2 0x37541b78d6d022e) (w 0x2b2c5148a011b52 0xf9c0fe88071c4e 0x9c2f682d9039e 0x156e3858b3900c6)) (q (w 0x1f644e98fb914d9 0x274c425800e8ac3 0x285c2b087bf0f7a 0x189e40387e90c16) (w 0x231c0a7829917b9 0x375431389b71072 0x11e41a5863f1452 0x28043da81fd100e))))) (q (q (q (q (w 0x85231fc70b0422 0x350431380b506da 0x41431f88e11622 0x36a410881a301ee) (w 0x1ed41f388070e16 0x2f7419481568c4f 0x11e44e089b7118e 0x19660fe8807042e)) (q (w 0x358c4288f910ba9 0x2f743f387e90666 0x238456488c91622 0x35b408b81130cb2) (w 0xf6419d862306de 0x1ed42ad86270526 0x17b440382d9039e 0x9c2f785f50bee))) (q (q (w 0xb663858b3900c6 0x7440e58561142d 0x36a46ea821501a6 0xf9c7138acb1452) (w 0xd644378ecc81a7 0x293a0e5c1fd16fa 0x2e0c50b455b937a 0x28047a4855a8ac3)) (q (w 0x73c06980db0396 0x9c2f682d90122 0x18c59c88070e16 0x389c13d8380804f) (w 0x73e0198a9a81a7 0x33f46ef427b9a6e 0x34c067827b140e 0x34e3e083ff1792)))) (q (q (q (w 0xb6658a85a51445 0x35c3b0879f0f46 0xc5c0078a250faa 0x2c04114825b04ba) (w 0x389c1be8381140e 0x149419245d58f82 0x339460c860906da 0x1d842f382d8864b)) (q (w 0x1e8c38a8a250a06 0x2f143ec8d870f3e 0xc945038a3b0f82 0xb470b82e306f6) (w 0x4345038b0104b6 0x3942ea80cf04f6 0xffc5fc80d30316 0x107c51d87c11792))) (q (q (w 0x1c2c0138417084a 0x1872013c0631672 0x23844728ac9114a 0x39c403835308f2) (w 0x117a069c5a903fa 0x3c9c3188ef30a5e 0x2abc3c780d30086 0x238c5b288e11622)) (q (w 0x21ec47288a510de 0xd4c23c88e712a6 0x3b22069c1fd100e 0x5766d1815d0e8a) (w 0x14c426f84bb0b45 0x43c08d845f14da 0x1e8c0ae80431e4e 0x17d42af87d70f3e)))))) (q (q (q (q (q (w 0x21ec06982cd0bda 0x21bc452890112a6 0x2abc5648b1116ca 0x238447188e511ce) (w 0x28a4500835308f2 0x1e3c0fe880701ce 0xdf41ec8e270f82 0x1d146b18a7a81a7)) (q (w 0x368c5ca82cd99f2 0x1f5c3d18a6d14b2 0x45c19385ed0bea 0x524623803d021e) (w 0x2c444378953029e 0x238447288e71592 0x28041a981cb08f2 0xf640698a291ad2))) (q (q (w 0x7f44038e2706fa 0x143419340d38f82 0x239c4a981fd100e 0x1c444bb850285b3) (w 0x89c131800f0e1a 0xf0c69b83a30066 0x5243ec810f0efe 0x239416c886f0bda)) (q (w 0x201c500835308f2 0x36c3e082ef03fa 0xc7e7a4831e864f 0xc7c50081cb064d) (w 0x201c5148d370066 0xb32193c0d301b6 0x29646d18b950b66 0x311c01e810f14da)))) (q (q (q (w 0x254c2fa814f0292 0xb645648b1110de 0x11e447088e511ce 0x35a43e0880706a6) (w 0xcc18f42cd83fa 0xb321b6c3d906f6 0xc9c1b68a010396 0x34e40380d301b6)) (q (w 0x35cc07380df1035 0xfd4473895310f6 0x2f7411087b51622 0x28a41b78bf31592) (w 0x101c23a88e11192 0xc52193c1fd100e 0x21f443f88511a5e 0xb3c193811302e2))) (q (q (w 0x2f745f983f50666 0x2b24514836f17da 0x2c443f38d731192 0x254c43d87b511c2) (w 0x201c203847511ce 0x3e14092432783fa 0x1d2c1bb82cf0ace 0x2d9c1fa83f70e6e)) (q (w 0xe1471380db0292 0x35cc6a0887b064e 0x2c44555886f12a6 0x238c47288e71192) (w 0x1ed4203847511c2 0x7f440380d31476 0xb3e18a82d881a7 0x34c07285f70a25))))) (q (q (q (q (w 0x9ea069c1fd100e 0xffc5148e27019e 0x107c51d87c11792 0x34c13dc417084a) (w 0x9e0318b39004e 0x2752069c33b0c45 0x34c4f789f11272 0xcc18f8a0081a7)) (q (w 0xed477b8e271a6e 0x29b42648c48862b 0x184c500814502aa 0x32cc20b83a90c16) (w 0xc540c5810d019a 0x3bdc7138d370066 0x18c01383a7076a 0x2a02013cb390e16))) (q (q (w 0xb3c63040638772 0x39420f81fd100e 0x181c42142cf8bee 0x201c3318a26862b) (w 0xc9e2858630863f 0xcee02486b70561 0x2c445578953063d 0xc7e4cb89a31342)) (q (w 0x5721b6c0e714ad 0x576403835906a2 0x2fc21bbc7611741 0x155c01343a995e2) (w 0x2422013c7dd08c6 0xb6458743f78dce 0x117e40381cb0542 0xdea26fc9bd13d5)))) (q (q (q (w 0xf0c4f3450b8466 0xedc4e8450d8a16 0x3f944e44513876a 0x2abc4428aab12a6) (w 0x26ec4d189991342 0xe040b380cf07fe 0x1f041df875f0f2a 0x1c2c4df89d11792)) (q (w 0x168e1d3823308c6 0x8dc20985f71471 0x234c5ea8a6b047a 0x213415088f110ca) (w 0x315c5be814f07e2 0x109c212841f188e 0x254c4cc8aab0852 0x268c41c836d1342))) (q (q (w 0x7f43af88070f2a 0x3c01683248b53 0x155c6528cfd065a 0x2f2406787c10526) (w 0x694652402d8702 0x28641a98ad713d6 0x1f040fe8463005a 0xe0406d8bc902ce)) (q (w 0x36c2d48fe50466 0xe9c11987c10702 0x118c286850b0b46 0x105c21284270852) (w 0xb63ee8807004e 0x3f940fe8807009d 0x2aac4a9814f002e 0x268c4cc89a11072))))))) (q (q (q (q (q (q (w 0x280c3af83258f2a 0x7f401387dd08c6 0xc922d4c7c1100e 0x16a41df8a2b2046) (w 0xb43e0838101b6 0x201c2ab85a303fa 0x109c21284170466 0x143428583a70852)) (q (w 0x28ec23187dd004e 0x1f7459c402d883e 0x364c462432588c6 0x142e2858026884f) (w 0x2a5c4e982e10645 0x15920d5c1ab0c02 0x2c44555815d004a 0x2c3c435886d1592))) (q (q (w 0x7f422f82d9029e 0x28a20aec8070396 0x285a16cc50b0786 0x293c2ad82cd00e6) (w 0x36c0e582d902ba 0x8cc40387dd0702 0x142c1d3802d004e 0x243431f41cb864a)) (q (w 0xb3640387dd08c6 0x21bc5ee8295029d 0xb3447088e51592 0x8440d180f7020a) (w 0x28a40ae85ed0106 0x1f74385855701b6 0xb4013880708c6 0xb3c0fe83c307b2)))) (q (q (q (w 0x142c1d381cb1476 0x9c1198381064a 0x57628583d91402 0x26840e5ce751501) (w 0x2c3c150814f10e6 0x72a14ac1fd100e 0x36c14a88e5160e 0x1c2c28982330702)) (q (w 0x9c016815d064a 0xc7a0e5c7dd08c6 0xa564cc8aab05e6 0x23643f486171381) (w 0x2fec14a85f70bea 0x20e44cb8b11029e 0x201c4d18aaf08f2 0x574540429583fa))) (q (q (w 0x85c17b8478859b 0x2abc14a81fd100e 0x1d7c3ca86551346 0x36c16681fd100e) (w 0x57419281cb00c6 0x9a016c027005a 0x2f7a013c02d0622 0x35bc3f3402d84a2)) (q (w 0x5765648b1117ba 0x72e54f8c2713dd 0x356214ac78918f5 0x2752166c6350d52) (w 0x2a7c50142cf953a 0xdf40688b0a85b3 0x3e1a170cb0906f6 0x5d406c431f8a76))))) (q (q (q (q (w 0x12415741338266 0x79e0f38da082eb 0xc8e463810f1ec1 0xd4c5b686ff0fa9) (w 0x3cec2ef8c1a864b 0x2f241ff87d70faa 0x117e20b90270f82 0x142e6f18ab91ab9)) (q (w 0xdf4170868d1aa9 0x33c77d450d9922 0x100c03b8009001a 0x1932289c7170de6) (w 0x1e2c3cd455b8dde 0x400c0e984008b47 0x17566a8814c8b53 0x18760f780e50291))) (q (q (w 0x11ea313cdfb072d 0x32147b341f383e6 0x15aa31fc7c10782 0x15415d456b8e8e) (w 0xaee19f8f6880ab 0x39e2018c5230061 0x1f047c6433f9712 0x19561e98f6c8a47)) (q (w 0x3f2232cc64f0e49 0x1e145de469f8f02 0x1e8e3bc8e248f37 0xf7240dc7791c59) (w 0x180479c420f841e 0x210e3c28fac87bb 0x3c62425c3d71e05 0x1dcc64548719012)))) (q (q (q (w 0xc7e3b9831e90f7 0x19b243ec75f174d 0x200c483466d8c82 0x22363b3895c90ff) (w 0x3fd2460c7771c81 0x1aa429348cd8ede 0x235e4038e1a8a4f 0x4f20acc76102b1)) (q (w 0x201c331413d883e 0x23663af87908cc7 0x3f0a473c073178d 0x24c60949078f12) (w 0x24e61d3837a9233 0x3c5a4abc2931e65 0x1d74682495d8d52 0x1a563c2869492db))) (q (q (w 0x2faa4e0c7611541 0x202476b49c98eda 0x279620f89e493c3 0x3dc2138c77304e1) (w 0x76402f49e78756 0x7663c4850c80bf 0x2052286c5011e45 0x93c38948158eee)) (q (w 0x1c4e3c48c90849f 0x149a096c7850259 0x1d9c4ae45278eea 0x25b6358896c92bb) (w 0x3a6a4e4c7b11391 0x191c28649ef900e 0xa1c1e0897c8a1b 0x3dfc4ea4a198316)))))) (q (q (q (q (q (w 0x6f45f883969447 0x289e5888ac90382 0x6dc6ba8745072d 0x16762ce8f9a836f) (w 0x346a51cc0d71f4d 0x33340a680490086 0xcc0678a9a949b 0x1f041bd837d07fe)) (q (w 0x293e20b90271792 0x22f61d588bd0c39 0x2f9252bc2530701 0x8bc3264a6b877e) (w 0x4d45854a9b8df6 0x29ac1bd837d105e 0x1e2476d4a9d877e 0x30c78e4aa1877e))) (q (q (w 0x17c22e40c3837a 0x4c42db8ffc80bf 0x6f64e78a6d14f6 0x11761ed83c3137d) (w 0x1db422e81bd1451 0x6f601387710ede 0xa2c7bf85c100bd 0xaf46fe83a11532)) (q (w 0x3ffc2da83c11542 0x1fb453e8a2b0262 0x1db43b881bd13a2 0x1f7423180270ec6) (w 0x1aac3528a5480bf 0x11761158af8837b 0x1f74231876d0e15 0x2a142db8ffe8b83)))) (q (q (q (w 0x170401c821314c2 0xa4c02f87dd08c6 0x1fb401c45b7939e 0x1c2a01cc7dd0b62) (w 0x29f401c8fff0fda 0x273c2db8a650b82 0x17c3ee84630526 0x29843b6805a8073)) (q (w 0x84c3ee89f90b3a 0x273c01c805f08c6 0x16c43f6816480b7 0x16c5328a0300a6) (w 0x1f742318039139e 0x1dc4385403980be 0x1f742318a2100a7 0x22c02f89cf0072))) (q (q (w 0x14c515405b939e 0x118c01c89cf00b6 0x10450740398fba 0x16e1ac81f280a7) (w 0x17e212811b13dd 0x38fa045c49309c1 0x2b9a0b2c4250236 0x33dc75441f39f3a)) (q (w 0x2cc4270421380be 0x1244378901057e 0x9c3b88a288b3b 0x1cc4de8c668b6f) (w 0x5763b8815c8b83 0x1d8e7ce8d9f0eb5 0x4dc06685d90f96 0x13242598b1b1c32))))) (q (q (q (q (w 0x1d8a3e5c77f0a92 0x4dc09a85d90bc6 0x1dfc2a48b1b1c32 0x178e319864a826f) (w 0x1df458486410f95 0x34f2325c5490b5e 0x89c6a181d90b86 0x389c2288d55199e)) (q (w 0x1dfc57283c31a6e 0x11460138a6283b3 0x4fc3ee81d914e2 0x35541138af883b3) (w 0x1dfc1e18d371c4e 0x12408d82128ec7 0x25944008a0114da 0x4fc3b18a2914e2))) (q (q (w 0x144a109c1d90fba 0x1f543eb85ff13a6 0x7641098b271e76 0x11420ecca590f82) (w 0x38a467d42139fa6 0x4f44f4445186a6 0x29b209ec3b514da 0xed44038a291baa)) (q (w 0x84c09e81091c4e 0xe40ec8a3b1402 0x24c453d413d84f6 0x1d8c4208a2914da) (w 0x131c09f87dd0426 0xe409e8a0114b2 0x36c41c8c46827b 0x1cec39e8e271dce)))) (q (q (q (w 0xed401385b7091e 0x296453a8a6303fa 0x1f426441d99e86 0x34dc1c08e9915f2) (w 0x314203ec77d0a92 0x1524584807d08ba 0x4fc3ee81d90b5e 0x3e642ce407d8efa)) (q (w 0x21dc73b88e5021e 0x1df402489e90812 0x7f42a48807076a 0x76452c85af1786) (w 0x9ec03e8a3b1e86 0x1f65008039027a 0x29ec760864105c1 0x9c2db876d0786))) (q (q (w 0x3b044de41d994c6 0xf0c4f48e2708bb 0x298c1da85b70a16 0x201c52c81d91476) (w 0xe409e807d0efa 0x3a6432084c883b3 0x15243be864b1612 0x4dc74384c88a17)) (q (w 0x28a209bc5af0786 0xa1c10b88e102ba 0x132435e864116de 0x28ec3da81371d32) (w 0x1f745e188070a16 0xe41da827b027e 0x1df403e81d90b5e 0x100a03eca01027a)))))))) (q (q (q (q (q (q (q (w 0x55453d41378de6 0x298c01385b70eda 0x2be41be413d80fa 0x9ee1ec8f4903b3) (w 0x1f5a03ec07d027a 0x2a0209ec37d0aee 0xea4729407d80fa 0x46c143ccf7191a)) (q (w 0x20ec4a643a9884a 0x28a40b28a6c8a17 0x144e1da8a0082cb 0x167652885b90425) (w 0x32ca2dbc5b714c5 0x35540468345199e 0x7ca325c3c30efe 0x279a0f9c7590c92))) (q (q (w 0x1d1402f473d8532 0x33dc1c983970e7a 0xac0148df480bf 0x13bc27480b300ba) (w 0x3b4431740298952 0x934007402b8a12 0x25a419185a480bb 0x2ce4b18d190c16)) (q (w 0x29ea191c4a30a05 0x349453180270eda 0x16dc03e82130786 0x35543258d488427) (w 0xf0c69b8e271a7a 0x2a6c58444e98efe 0x3c7c22f83ff0f3e 0x117e20b8a4f204e)))) (q (q (q (w 0xa20b2c96502c9 0x409a014c5b90d92 0x592277c417130a 0x1f410985b909d2) (w 0x3eba0b2c039027e 0xb8c57c800f155a 0x15342068a0719fa 0x3c7c22f89d907fe)) (q (w 0x16e420b8425204e 0x3d822d2c07d0426 0x29b453d811b19ee 0x29c44b285a51452) (w 0xa43ee85b909d2 0x4fc03e82130996 0x1720b2c1650072 0x13bc5148a7b05ae))) (q (q (w 0x128c25587d903fa 0x15fc2c289a50a9a 0x18140848add13fe 0x13a44b28f4502ca) (w 0x84c26580290b72 0x201c01c813f00fa 0x201c30983a88053 0x29c44fd89f102cb)) (q (w 0x2ff465542d78fba 0xea62dc81f31ef6 0x2ab432386f91955 0x3c7c1ff82bb0752) (w 0x1f43ee8417204e 0x46c02f43a98426 0xea45148a6d0c26 0x29c416b8029100e))))) (q (q (q (q (w 0x4fc3ee84e912ca 0x1f410985b90072 0x1f3461985028053 0x8ac3ad87bd0f7e) (w 0x34dc7138af90a92 0x1df403e85b91692 0x29ea02fc2130052 0x117c53a8a290166)) (q (w 0x259440385490efa 0x1f7474c84c50976 0x16e4014805f027e 0x2ce01c821300fa) (w 0xde43e880f90959 0x34e44d384a70966 0x13142dc85490166 0x84c3ee805f1d32))) (q (q (w 0x1f40148039027e 0x1f42ce80299402 0x1dfc5dc8b3280bf 0x84e30982868167) (w 0x514510816514b9 0x1f401c813f0052 0x1f7402f8a71004e 0xe413d80288073)) (q (w 0x17e08d82128073 0xe43be85b31961 0xf92014c07d0052 0xa4540403984a6) (w 0x5961138d5480fb 0xe5c13a8273192d 0x9c4e34213872a 0x1d943ee84630e16)))) (q (q (q (w 0xb3c1bd427380fa 0xa1c07d8cb8850f 0xa1e1eb8b63105e 0x4da167c49109c1) (w 0xc6c82041378f92 0x6cc007807b1bb6 0x9a03dcb9b087e 0x2fca013c07d0eca)) (q (w 0x195a165c3750596 0x2ae40fc42d79b7e 0x2edc51641f997de 0x40c21d4c7c7140a) (w 0x30ec10e443f8ed2 0x281451689ed01ee 0xea63a787c70752 0x137c00780331a6d))) (q (q (w 0xdf471180cf045a 0xe9c1d4840107fe 0xc2400e806c845b 0x8bc3ad406d861a) (w 0x1fdc1ff85551992 0xc263e38f211c26 0x4141d4c2610701 0x41608289aa88bf)) (q (w 0x12463b487fd1cc9 0x32cc3fc859b1691 0x187c280872a8947 0x2b441a381db0d1e) (w 0xe7c65987f90fee 0x71c21f43478786 0x6e439f44ab8386 0x12ce3488842895b)))))) (q (q (q (q (q (w 0x18bc29984db1d55 0x251c48987010c32 0x214441b8b3502ae 0x254c0a78d650136) (w 0x268441c8aab16ca 0x2f5c3ca89a31332 0x1d840fe80270ed6 0x12546a689988997)) (q (w 0x1dac26587950bea 0x3dec02488490ec2 0x17b429986d902fa 0x18b43178ff713d2) (w 0x244c30c8b170a12 0x214441b884d128e 0x9c0a78d650136 0x268c41c81fd17ae))) (q (q (w 0x26844a989991556 0x5f63af876b0f2a 0x27a41f28fd5153d 0x36c072837d0702) (w 0x4fc540880902fa 0x5f65e48a2908c6 0x132e3eb86f91f3d 0x5f4689881b1e7a)) (q (w 0x28ec210842307fe 0x105c3dd80271452 0x1fdc79d84ca82fb 0x3d1c64f44cb87fe) (w 0x28045198315142e 0x3ec43cc44df9502 0x21bc58388e3029e 0x66a270c8831102)))) (q (q (q (w 0x3d1c5c544e98bee 0x285c007835308be 0x2a045008cf305d2 0x117c790850288bf) (w 0x117e1ff8fd509be 0x27a407284e109d1 0x7f4540880908be 0x117e5008bc902ce)) (q (w 0x28ec54e84cb1016 0x1eec0be878514da 0x186c4c7417d882e 0x1e0c40584a28997) (w 0x9c62d8a291502 0x1d7c70287948947 0x2e6a277c80909d3 0x285c007805d0356))) (q (q (w 0x36437d81a68357 0x6ac07b85510eb6 0x285c4e981050fb2 0x343a07bc34b06a6) (w 0x3a0453d86430e4e 0x1e3c35186ad1e8e 0x6ac3ec41a79402 0x285c09a89d3020a)) (q (w 0x69c5c5835301ee 0x137c50087830a06 0x41400740f78f1e 0xe04330822b0e2e) (w 0x1f642f581a302f6 0x186c2a78da71b52 0x137c07b85010c02 0x37bc31641a38f1e))))) (q (q (q (q (w 0x5bc06186190c3a 0x1384428819b128e 0x27a450080e503f2 0x128c5148a9d004e) (w 0x13a44f4416f8bda 0x253c4a88aab160e 0x8440b78da88337 0x155c231813f0346)) (q (w 0x2a740138c5b07ce 0x107420c84a31452 0x128c40484170836 0x5f40fe84170832) (w 0x1e14405834682df 0x5be0b78a6c82fb 0x68e7888b591a8d 0xc220d5c11b1451))) (q (q (w 0x1f5451d860113a6 0x2a0468984190fae 0x316c20b85571452 0x3943058d4e83f3) (w 0x2a0468989e90ff2 0x3e840138c5b03f2 0x2a020fcc4170b0e 0x6ae0d581f90ef2)) (q (w 0x105c0d5817d1501 0x6ae0138c5b0b0e 0x1f5c3ea86ed152d 0xe0454f83e483f3) (w 0x2fa42f680828613 0x182c30f862d03a2 0x1be41a1872a868f 0x182c0fc87fa87cf)))) (q (q (q (w 0x254c6a3862d13b2 0x24b44cc89a11556 0x14ec0fe88091e22 0x128e3af802718b6) (w 0x276a142c2851475 0x14ec2ab8a490346 0xa143af802718b6 0x316c20b84a30832)) (q (w 0xdf2142c1ab004e 0x28ec06d8fd50612 0x106408d814913d2 0x4fc51481fd1a8e) (w 0xc2629d841708c6 0x8bc1758a330a05 0x28e437c83431612 0x128e5e483ff1e42))) (q (q (w 0xc2226fc0db14ad 0x268c4cc88391556 0x1e3c14288010f2a 0xa160d587690ebe) (w 0xab46e581430f71 0x319c1198a751e8e 0x209c10c89bd0702 0xd4c4f08115142e)) (q (w 0x117c5008a3b06da 0xe841d283bf04ca 0x20e43c7853b021e 0x266455589a31152) (w 0x1d7c0fe8bd50f2a 0x316c3c288090ed2 0x18f4341445f804e 0x3a4c14c8a4d054e))))))) (q (q (q (q (q (q (w 0x2edc42687191402 0x182c06d809b0ffe 0x117c21f8c57029a 0x12ac0fe8bd50656) (w 0x24ac4d1883912c2 0x1e144048795132e 0x9c20b8c5b050a 0xa160d587690ebe)) (q (w 0x1fda153c6ed0a05 0xa9c3ea41f983f2 0x1f5c2ee82a79e76 0x68c4f4445f8fee) (w 0xa140d1c75f0a76 0x1b3c2e141ab8356 0xf3476582858f46 0x5be0d5816e8957))) (q (q (w 0x20640a780190ad1 0xd1e2f083468357 0x126418588b10ad1 0x52448c8c970482) (w 0x194c2af8239029e 0x29d47fb86371b86 0x14e42cf86a1151a 0x2d944d188391612)) (q (w 0x182c31685091332 0x1dac3ca89a112a6 0xe02270c84d0ebe 0x8bc007821d04aa) (w 0x1384468841289d3 0x31040a744e1906e 0x13840488099042a 0x28cc2948e1109d2)))) (q (q (q (w 0x1bfc6788503062a 0x182c31685ed0fb2 0x3f540c5813f0ffe 0xb145e481771e42) (w 0x254c4d1883907fe 0x1d7c3b587951342 0x36c0d5884c89c3 0x23c1c085390122)) (q (w 0x332410c8229197e 0xd0c39585031466 0x13841f241ab8df2 0x2aac0d5880b027e) (w 0x32c4d188391332 0x59c3b58795132e 0x2f240bb81f90ebe 0xc2a1a1c3ff1e42))) (q (q (w 0x8cc0e5814f1232 0xd0c1be837b01b6 0x18b42f687d90dfe 0xb147ea818b0a12) (w 0x182c4d089531166 0x266455581ab0ffe 0x265c06589a31072 0x1d7c0b3876b0f2a)) (q (w 0xffc7908bc902ee 0xdf40e7837a858b 0x118c09f829307ca 0x73c162861e839f) (w 0x20e455581ab0ffe 0x265c4d189990196 0x1084211876b0f2a 0x119c232846908c6))))) (q (q (q (q (w 0x5bc7908fd507fe 0x202c5e4817702ce 0x105c0138c5b03f2 0x202c5408a290ebe) (w 0x9c20b8c5b03f2 0x1e0c53640cb9476 0x43c80240cb8196 0xe0406d821d185a)) (q (w 0x73e4058a808357 0x105c162c78503f2 0x87403c800e8617 0x23c17382e50a06) (w 0x3f541ff813f042a 0x140a03ccbe91e42 0x28040d38d07062a 0xb5c6788848834f))) (q (q (w 0x17b42f7855f0fb2 0xe04284862d0466 0x36c0738b6512a6 0x44461689991342) (w 0x70c0e381a70f32 0xe1403c80910876 0x105c62d8a9d1e42 0x1e601384630ebe)) (q (w 0x22a415582330355 0x28040d387991346 0x2a747908fd50f0a 0x11a418580790662) (w 0x9c62d846708ca 0x1e620b816f0196 0x1e40d5c4a31f99 0x316c2ab8f2117d2)))) (q (q (q (w 0x32c3c28027082e 0xe41be40799476 0xfbc6d540398702 0x32e35b86ad0d66) (w 0x85630c82251acd 0x30b46b282191af2 0x2aac3af80db137a 0x1e644d089531332)) (q (w 0xaac09a8cb4843b 0x8741c0823300ba 0x20dc41389131296 0xdb461e80430092) (w 0x1e644d188391152 0x280450b81050196 0x9c5148a9d0f0a 0x105c51482c514da))) (q (q (w 0x107420c802718b6 0x11a403c84070836 0x1e60b7846708ca 0x155c51d81cf1491) (w 0x662082c02718b6 0x22145558953003e 0x26644d080cb1072 0x17dc3ca8a171346)) (q (w 0x27a43b5840d01ca 0x119c234875f1452 0x7e20b8bc902ce 0x66430c80931339) (w 0x17dc58b853d029e 0x10842118d4701ca 0x1d7c0138a2913d2 0x266455589a112a6)))))) (q (q (q (q (q (w 0x1e644d18839110a 0x2f2400f846702ce 0x105c03c8469020a 0x276200fca3b02de) (w 0x5bc00f84090832 0x73c22f401f80f2 0x9c62d80938f0a 0x14e46a34105882e)) (q (w 0x43c34a8aab0b56 0x1e64616872b1332 0x33cc22780cb0ffe 0x39458b8a170c16) (w 0x1e144f48a01081a 0x9c62d8a9d0ebe 0x11a40cd8467026b 0x105c0b78079020a))) (q (q (w 0x27a20ccca3b003e 0x1e40cc821d8812 0x12cc1d2419982de 0x1ffc0e98a390b52) (w 0x182c5e48ba319fa 0x103458b8a351422 0x66c0cc89e30812 0x4fc00f8785020a)) (q (w 0x5bc62d84690aae 0x7e03c8027082e 0x3b4c03cc80b08bd 0x9947b58958820b) (w 0x4541d28c75046e 0x36c1b68c57021e 0x316c0828a808333 0x6aa162c027082e)))) (q (q (q (w 0x1e145f481ab9e42 0x105c2ab83091476 0xc2e013858718b6 0x1ca400680d51ead) (w 0x35628185550e4e 0x1ec53a86ff0331 0x35430083dd0fb2 0x30f41a380430ffe)) (q (w 0x2e8c5198a010196 0x1d6c1848a171472 0x316c20b8557027e 0x254c45480270b0e) (w 0x2aac185841b1342 0x1e544d188391332 0xc2203dc75f0ed2 0x2634319807b0f0a))) (q (q (w 0xfb41f5840707d2 0x14ec23384650616 0x2aac4d18839132e 0x11a43b487951332) (w 0x5dc0d5407b8ebe 0x1ec16240d59792 0x5bc62d8105003e 0x2a0203dc027082e)) (q (w 0x105c082807b0346 0x7e00f802718b6 0xdec08280cd05b1 0x105c049407b86fa) (w 0x7c62d89650772 0x1b3c397401f804e 0x26c1a98ade8127 0x9c00f8a82820b))))) (q (q (q (q (w 0x30b45be8f1c803f 0x5be3cc89a31072 0x24320cccc3f1401 0x192c14741ab8a32) (w 0x11401f8212858b 0x3aac5cb8564807f 0x1f52022c6b1091e 0x316c3eb86011696)) (q (w 0x285a16cca75004e 0x274c0fe804908a2 0x3b92184c01f1402 0x29ec40d87f51e96) (w 0x1c5c19286ed0dde 0x28044e98a59142e 0xc24185c64f1452 0x2a0476982d9176a))) (q (q (w 0x1f5c3ea8f3b0c02 0x73c00f802718b6 0x16545a48a8085b3 0x1bbc3fa875b0c3e) (w 0x180422d8503054e 0x1f5c3ea8f3b08be 0x73c3c2802718b6 0x2d2c53a41cf85b2)) (q (w 0x11d455d8bac85b3 0x202451481fd0613 0x7f407b4343803e 0x187c40481990526) (w 0x117c22d82a70fea 0x316c3eb86010f0a 0x369a07bc343004e 0x341c0d38a7b0c82)))) (q (q (q (w 0x3c443cc8ead14da 0xa4c23a88e5160e 0x3dc400819903fa 0x7c0e7875f0686) (w 0x3de4f4802718b6 0xcda0e7c8090611 0x17d45204309858e 0x1e14229845e866f)) (q (w 0x280c5d989ea8687 0x1d6c2ca861e868f 0x140c15386ef0fea 0x181c300845b0faa) (w 0x1e8c4ea87d703f2 0x4fc62d834706d2 0xee41da83a7004e 0x7e607b89650f0a))) (q (q (w 0xee41da83a7068d 0x3de0fc880b01ee 0x2b2441c803f029d 0x2aac4968ba6807f) (w 0x22f430e873710da 0xb020fcc11b0eee 0x13ba057cb77015e 0x239458388e31556)) (q (w 0x7c40484750583 0x18c07b8a8103de 0xb842ad87d480c7 0x7e21eec3d91e92) (w 0x9c62d80e5003e 0x89c0868dd883f3 0x1164147800d0016 0xfa61e18cb30746))))))))) (q (q (q (q (q (q (q (q (w 0xfa1f5c80b00c5 0x28ec48f892906de 0x7c53a83dd18aa 0x3b4c73e80e503de) (w 0x1dd40138c5b07b2 0x39c41f58a2914b2 0xfe03180f707b2 0x24841f6c2d90fa9)) (q (w 0x3b7c30d8a591402 0x3b4c07b83eb18b6 0x10ee01f802700c6 0x29d41928f8f142d) (w 0x269c30d8a291402 0x7c62d880b1dbe 0xfc01380631da6 0x29b201fca7b0876))) (q (q (w 0x202c0fcca2903f2 0x3dc01f8063064b 0x18c1f58f3e807f 0x2dbc6af43eb807e) (w 0x239432086bd08e2 0x312c490886f14ea 0x3940f7801f1402 0x202c42b443b94b2)) (q (w 0x18c07b83eb0876 0xc9407b403f807e 0x2da01fc03f00c6 0x13fc304406180c2) (w 0x38cc2ad864d0fa6 0x186c2cd8595170a 0x2d2473e8c5b1dbe 0xf0c769818b0aae)))) (q (q (q (w 0x18c01f80271016 0x166c76f432581ee 0x239423a88011692 0xfa40878c5710de) (w 0x7c2ab813f064a 0x3dc07281ef0316 0xfc01380631da6 0xf0c692843a864b)) (q (w 0x18c01f832502aa 0x1934719432581ee 0x4ec28085e1001a 0xfa42e186c90c3e) (w 0x1e8c7658edf08b6 0x316c405817d0956 0x3dc0c58557027e 0xf0c19280271da6))) (q (q (w 0x2b4207bc063007e 0x3dc4058b491d06 0xfc0318557027e 0xda4289403f864a) (w 0xfe031803f027e 0x2a0a031cb030f2d 0x11201fc027007e 0x1e5c4cc8aab16ca)) (q (w 0x2a02022c75f0d62 0x369c30440f7976a 0x3d2479f82c30ab6 0x1f5c79e85570126) (w 0x202c0138c5b0faa 0xf641428ace8127 0x155c09f80f70126 0x2a0440580271da6))))) (q (q (q (q (w 0x1e1422980d48127 0x202c18582d881ab 0x3e9435086d3099a 0x167c2ca8381174a) (w 0x4dc3868b09034a 0xa9c28187f50dde 0x3cf47698093003e 0xd0c3eb86010faa)) (q (w 0x2a04405802718b6 0x2a04769807908aa 0x1fd207bc02718b6 0x115c07b861f054e) (w 0x1f5c3008ed300f2 0x2a040138c5b1016 0x1f5c30087d50dc6 0x9c62d803f1016))) (q (q (w 0x3cac05b40f79502 0xc5c18985370702 0x8bc5e982eb0632 0x14042ef8da70806) (w 0x1f5c79e82110c12 0x2de22a880b0faa 0x2c2432e86890da5 0x17642ed8ba50fea)) (q (w 0x4fc05b86090b86 0x3cf4049855708c6 0x3dc40587d50fae 0x316c5408ed300f2) (w 0x176476f4093804e 0x2de40588570c12 0x2dc0fc80f713d1 0x155c03c84530126)))) (q (q (q (w 0x202c3eb8f3d1da6 0x3dc0138c5b1502 0xfc10e8a3a80f3 0x1e603c80f70127) (w 0x6ba003c373000d 0xfea05bc1b30152 0x247411081710f6e 0x25144a1881d10f2)) (q (w 0x17bc0a7861901ce 0x196c5fd8a0b0bea 0x7f400f8479004e 0x251c489821481ef) (w 0x5bc42888370a7e 0x20e462389a112a6 0x26645558d651346 0x3fda0b7c75f0f32))) (q (q (w 0x245c48a881d0dd2 0x360c2fa862f0a66 0x30c0b781111b9a 0x254c4cb88c9004e) (w 0xd441b68d851342 0x311c00f8aaf08f2 0x30b43cc89a31072 0x372c24f40c383fa)) (q (w 0x20dc41388ed0f72 0x2da408c8115044a 0x30b4061853b0ed2 0x2664555875f188e) (w 0xd4441c836d1b0a 0x1e644d18aaf08f2 0x3daa061c1fd003e 0xdd463a86391b02)))))) (q (q (q (q (q (w 0x20dc42689751032 0x17bc2af82d68223 0xdd442941198bea 0x245c27d881d05a6) (w 0x141c6df85330ca6 0x18b431885630c22 0x12466e81110232 0x37c3af82a10532)) (q (w 0x4161a781048223 0x3dec26d8eab1091 0x3fdc2f685330db2 0x1864316862f0a12) (w 0x214441b89471226 0xd3c2658d65109a 0x46c50b8a6d05fa 0x53c0a48bfb022e))) (q (q (w 0x20e45558b6512a6 0x268c4cc89a1155e 0x1e43af801f175a 0x3aba0b7c027007e) (w 0x29ec66482eb0f02 0x384c601840308aa 0x2a7c53a82fd02f2 0x92415982b9142e)) (q (w 0xdf41c0823304ae 0x316c01f816f01b6 0x2eb44cc8b65004e 0x268c557847900f2) (w 0x1e400f8a29175a 0x36c0b7847882fb 0xf944d1837d155e 0x4fc514817d175a)))) (q (q (q (w 0x1e43c7801f08c6 0x1cc4de803882df 0x1e3c231813f02de 0x7f403c880900f2) (w 0x64725804e82df 0x53c6a385650cb6 0x2b2441c8aab12a6 0x265c4d189991342)) (q (w 0xb040728bad02fb 0x7c4eb8a070bee 0x1e401f8b4f0ebe 0x5f20d2c0791012) (w 0x28a45d685f70582 0xe406d89e91012 0x7c231813f034a 0x5bc03c875f0f1e))) (q (q (w 0x3e7c7bd416f83fa 0x285c77a8a3319e6 0x268c557847906a6 0x20040cc81a70f32) (w 0x2a74790878508be 0x4d206ac0d508a6 0x20040d18a6d0336 0x114c06a878508be)) (q (w 0x1e40138c5b02de 0x7f42ab801f007e 0x28ec2038a1681ab 0x55c1b684d6826b) (w 0xe54089832901ee 0xdbc5768f89072e 0x254c23c8a3b080e 0x2b244648aaf1072))))) (q (q (q (q (w 0x2f3c4cb89a31342 0x7c514876b1012 0xfc0c580d500f2 0x141c64040f783fa) (w 0x18c42b1814d038a 0x337449981110c5a 0x8cc53a83510232 0xe0463384791b0a)) (q (w 0x20e45558b6512a6 0x36c06f80e7155e 0x268c4cc89a1133e 0x32c3cc80c3132e) (w 0x28ec0cc8135080e 0x1e43af801f1012 0xfc07b838501aa 0x7e06a809303fa))) (q (q (w 0xd1a03cc4530459 0x1e451d840701a6 0x114c03d4079874e 0x102451d87bb0f36) (w 0xed41dc896500f2 0x4fc00f83a70756 0x9c541803f004e 0x182c38c8966803f)) (q (w 0xfe20b8f150fee 0x231444a89031c71 0x12f41b78c8d1186 0x29b451d803f0236) (w 0x29d41ee863514b2 0x29ec35186cf0b5e 0x1e8c73e8a63151e 0x28a41ec8f3f159e)))) (q (q (q (w 0x1f7476987bb003e 0xfe5008a811016 0x2cea03cc01f14c5 0x2a0403c803f0786) (w 0x2b0472886f480f7 0xadc3ad8e470ab6 0x1f7457c8dd91dc6 0x1e141e687a71cfe)) (q (w 0x4fc64781550f76 0x1e401f8785079a 0x202c500807b1502 0x91c57c403f9502) (w 0x140a03dc2530702 0x15c474f4093894a 0x34e5958ddc8187 0x3cf43ea89cd0fad))) (q (q (w 0x2e7a06ac80b0f76 0x3c9439140b7816e 0x44628b830c81ef 0x1d9c3ae806310f5) (w 0x4d60dc8fa880c7 0x1a120aac3bd073d 0x55e3b484bd0d56 0x395a0b7c227073d)) (q (w 0xedc4dd417d8f86 0xeec4e141998772 0x3c020ccc19913ea 0xedc0d5419b877e) (w 0x6961a98a008347 0x36ca0d1c4190345 0x1efc0c441a78832 0xcac72f41898f82))))))) (q (q (q (q (q (q (w 0x346a0d5c7e50fd6 0x6be2c7858d023e 0x38ea0fcc7c900ed 0x16bc263421189fa) (w 0xfcc19787e6842b 0x16f43d1421d8862 0x8b617483fe844b 0x3552117c0e51c61)) (q (w 0x91e1e1877f058a 0x9263ae86a51755 0x1f44028d8f0bf5 0xa161df8bd884a7) (w 0xace0fb840d08f5 0x164a15bcb7b19e1 0x15243ad42b98c26 0x142c57f42c18f0e))) (q (q (w 0x1002161c1f10236 0xcd474e42c5819e 0x9bc7b085270732 0x2244463839885a7) (w 0x5d6357817485af 0x2aac1cc87371a8d 0x8bc435886d1592 0x462185c53b0236)) (q (w 0x2aac1bb8d0b01be 0x1ad479b876116ca 0x10c74a88f68233 0x9ac0e38d1b0982) (w 0xe64646826704de 0x24dc4d188391592 0x14ec4cb892b0b22 0x9bc16b43138236)))) (q (q (q (w 0x1ed46d842d78c6a 0xc964c185028633 0xe641ca81c30245 0xd0e3dd8bda865f) (w 0x34aa1a3c3e11679 0xfd45f9816b02da 0x104271416b8f6a 0x2cd4426852d1032)) (q (w 0x4ac2d343759952 0x1904621412b8aa2 0x2de0bc80b686ef 0xdd21cfc78102f9) (w 0x264c1cc8335023a 0x18543a4863d0c76 0x9c40ab8cc30d0e 0x1adc3b4826f097a))) (q (q (w 0x29fc1378f1c82af 0x18c405182b084e3 0x84a1bac1fb0086 0x2d943288025000e) (w 0x1e4c4cb89991592 0x1a9431a876b111a 0x84e298862a800f 0x34521b4c369007d)) (q (w 0x15409643ab9a1a 0x18fa02ac3cb04fa 0x3c3471143cd88a6 0x1f045e483ff0176) (w 0x17dc43a40bb8c7e 0x7960f2862c87b3 0x1fda1eec75d19dd 0x99c7af43e98f06))))) (q (q (q (q (w 0x3cdc15882ab0086 0x20443d443eb875e 0x2e646138f7287f7 0x126402744319d7e) (w 0x186421a871c809f 0x23b447a8837102e 0x45c00c8507093e 0x18b41ec84d9013a)) (q (w 0x5242b68d6505e6 0x20e45558953029e 0x268c4cc89a11622 0x1dac0728795132e) (w 0xf662fb83b30ebe 0x10ee2fb8a3d154d 0x1b4a227c6ff16f1 0x114643487a70b7e))) (q (q (w 0x110460c81370329 0x1ea2220c37d06f6 0x29fa22cc77d0b66 0x7840a443298652) (w 0x6ec54941e1822e 0x24ac5648149095a 0x45c4d18839132e 0x1d7435987968377)) (q (w 0x11963da8b3688b7 0x1994234c3db15a9 0x127e07f838088f7 0x128e2a485b10afd) (w 0x1f5a255c5ff1de9 0x792259c7c11022 0xf8c73e41e58bee 0x136e21e83fe8997)))) (q (q (q (w 0x2804536839b1451 0x7c139439b939e 0x24dc08d8c5889c3 0x13a60fd8a7289c7) (w 0xcec61083290559 0x3422194c0490766 0x26c15644ef8092 0x19cc3c6409b9d66)) (q (w 0x142e58f8a7a89ff 0x1322289c6730da9 0x19cc36844c98ce6 0x14b63208a7a8a2f) (w 0x29ea2adc64714f5 0x1a4453d455f8d1a 0x15a63498a7a8acb 0x2a322b8c68b14f5))) (q (q (w 0x19cc545459b8ce6 0x169634b8a7a8b3b 0x29ea2d4c69d14f5 0x1a6c53d45b78d32) (w 0x16fe3508a7a8b7b 0x1caa148c6730521 0x19cc14745df8ce6 0x178635f8a7a851f)) (q (w 0x29ea2f5c6c314f5 0x1b1c53d45f58f12 0x18de3608a7a8c3b 0x29ea31cc77b14f5) (w 0x1e0453d46418f0e 0x192e35e8a7a8c8f 0x29ea141c28314f5 0x1c9c53d46498c92)))))) (q (q (q (q (q (w 0x13162628a7a8c9b 0x29ea144c28914f5 0x2e3453d428b8516 0x19966068a7a8cbb) (w 0x29ea344c6731589 0x265453d468b997e 0x1a3e6da8a7a8d1b 0x29ea348cde914f5)) (q (w 0x2e3c53d46939c92 0x1a5e7358a7a8d2b 0x29ea34ccb9d14f5 0x19cc3e2469b988a) (w 0x1a8679f8a7a8d3b 0x29ea35ecbe114f5 0x54453d450d8a1a 0x1afe4838a7a82a3))) (q (q (w 0x29ea34fc69f14f5 0x1c4c53d405180a2 0x1b0e6028a7a8d83 0x29ea15ec2bd14f5) (w 0x15bc53d46c795c6 0x19b63368a7a8adf 0x29ea368ca1314f5 0xa5453d46d3968a)) (q (w 0x1b565508a7a852b 0x29ea0f9c1f314f5 0x1ec53d415d82ba 0x1b8e3398d5680f7) (w 0x91a0bec17d14f5 0xe7c53d42478ce6 0xb061608a7a873f 0xf9a1bbc37714f5)))) (q (q (q (w 0x19cc54d43e78ce6 0x2ee33980ba8dd3 0x1fba228c67308a1 0x2f22339c7190c16) (w 0x1ab46e946f5830a 0x1c4e2d685a08e17 0x52a34dc7a10d35 0x20e40f680490756)) (q (w 0x12fc42d43ab9152 0x1c9e3af87968e3b 0x3c220b5c40b02d5 0x14947cf47298a4a) (w 0x110c3e38cf11936 0x1cae51d84439496 0xe02397c3bd03b1 0x152c0858583006e))) (q (q (w 0x1cf63798aad0a06 0x41c0da848106f9 0x2341a086f514ee 0x13f4294871505d6) (w 0x2ab400580090e7a 0xdf2005ca4b0de6 0x29dc605847d0216 0xbae0058a4b155a)) (q (w 0x18140838071056d 0xbac280800903f2 0x1da004ca4b0016 0x2e1ea8b191912) (w 0x300c500823318d1 0x15243ad864112ba 0x17c4cc8a6d16ca 0x2a043ae880310fe))))) (q (q (q (q (w 0x136c51487710016 0xecc0058a8080e3 0x2e26d8a2900e2 0x273c038c3d31679) (w 0x105c16c8ef50016 0x1bc437786f319e2 0x2e54186ff0a02 0x285c77a8cfd12dd)) (q (w 0xe92083c7c10802 0x257450041f98bea 0xdec23e83d1020e 0x200437f888d0466) (w 0x13342e2857c856f 0x163c2748d1b0a72 0x46c21a84370b26 0x30da175c61300be))) (q (q (w 0x1f0426d872f0452 0x12dc2668d1a8683 0x10dc2c984e90a42 0x17c08d82eb086a) (w 0x29b430983411452 0x20e44a982b70582 0x265c4d189a11256 0x1d7403889cf10fe)) (q (w 0x29dc40087c10c9e 0x2ab42598a810eca 0x19944a08a5885d7 0x2a0453684ff0236) (w 0x14dc03044db9452 0x60404784db094e 0x100406d808105ca 0x11fc1c08add07fe)))) (q (q (q (w 0x273c500847d0902 0xd046358ec115fa 0x200425987c100e2 0x1d6c4bb800f14ee) (w 0xfbc16c87110a96 0x2ab43e082eb14ea 0x28ec52580090016 0x3a030c72b1506)) (q (w 0xfbc16c864512ee 0x33c192408194ea 0x3c7ad800f12de 0x1d6404082b70c92) (w 0x2a0453b87c100c2 0x240058aad0966 0x2651d8a4b0e56 0xd044e783b31451))) (q (q (w 0x12cc540800900e2 0x292c395800b155a 0x1cc03b40099476 0xaba005c00d05be) (w 0x3a006c2ad05ee 0x29b2030c0ff1d7e 0x1ce25d84c5179a 0x121c19c81cd1829)) (q (w 0x60637f8be28103 0x2a0a0e6c1030945 0x292c4e7807d007e 0x1e3c1d383df07c6) (w 0xf7c73e403f8526 0x12943648668856f 0xb9615d85be85bf 0x78e20e81e308e9)))))))) (q (q (q (q (q (q (w 0x19720b5c2cb02d5 0x2d6c3cb42cb8b5a 0x3fc1d442eb8ebe 0xce635b8798864b) (w 0x127a095c4c50255 0x2cec599434184b6 0x2b0c1318e0d044e 0x26a401983d51022)) (q (w 0xa4c1b443a99e9e 0xf7e1d7807e86d3 0xf8e29d874d1181 0x1c8a20ec52d0eb5) (w 0x328c0af447f866a 0x2dcc1078ae119ae 0x16ec368420f8782 0x1d045518790893f))) (q (q (w 0x10c41844a38e72 0x38aa26dcc39055e 0xefc1bf44fd8bea 0x14a63558c2c8a43) (w 0x14de32084c51cd1 0x26aa2bec3d31111 0x134468c45c58216 0x79c1ae465d9842)) (q (w 0x18b20f3c09f1172 0x12b476346658fc6 0x23c05a81b0895b 0x10bc0ae40b58312) (w 0x18b4051860c82bb 0x8543d240a38c62 0x2c1c5e041898d2a 0x8563b884648363)))) (q (q (q (w 0x4aa18cc7710631 0x4fc1b4412b8b6a 0xa1e149828686d3 0x18a15cc76f0571) (w 0x1dcc7c340638d4e 0x78e20481e288cb 0x17a368c771144d 0xf0c059405f8eee)) (q (w 0xc2e3bb830a8167 0x128a277c6af09dd 0x6e40db44a38e62 0x6e63da821c836f) (w 0xb5a10ec80f0d35 0x1ddc0d742d78eea 0x11461ed8450835f 0xf62189c3af0625))) (q (q (w 0x1dd416943d983e2 0x1a6e262871285a7 0x1abe2f0852d17cd 0xce2377c3bb188d) (w 0x95c5c843398776 0x305c37187fa8de3 0x2f8c242848706c6 0x1d6a1b1c3d1101a)) (q (w 0xe8a2f3c5e70bd2 0x53c087809f1926 0x22a441c80430296 0x6ec169814a813f) (w 0x265c4b08ac90236 0x38320ddc9a31072 0xb4e41a83790d12 0x3941dd8e350e4d))))) (q (q (q (q (w 0x17a607c858286f3 0xcc28186030b05 0x1bce3df87bd0eae 0x1efc25782510cdd) (w 0x1bd65b587550f7a 0x3c28186030bd1 0x2dac33786f30dea 0x1efc25787570eaa)) (q (w 0x138452545e98f7a 0x1bd62f48a628de7 0x316c37a85e90de5 0x31ac1e98f308de7) (w 0xdec3ed88010de6 0x19bc28f85e90f82 0x1bce5d887550e22 0xdaa389c4e114c5))) (q (q (w 0xec403f436b811a 0x1d941d88ad300ff 0x1ce603e8a4a8e5f 0x2a2215bc811056d) (w 0x277c3b28e810776 0x1cf652d89f7138a 0x15b44ea86ef1371 0x268c4cc88391556)) (q (w 0x23647408a008e7f 0x1cf454087650e7e 0xdf45dc80db14c6 0x20046d481df0902) (w 0x3afc28f84a50fb6 0x19a424583210a06 0x1efc3de87c10eaa 0x95c5b585e918b6)))) (q (q (q (w 0x20d2252c6f304a2 0x1cbc51483bd0d12 0x2bf452c8a3b0bc2 0x1f043af86a304ae) (w 0x95c50086f318b6 0x1bd42528a810de6 0x135c13882ce8cd3 0xe5c4e7811b022e)) (q (w 0x2b2445a80b91d7e 0xab44cb89a115fa 0xec41b7842f0f2e 0x1d7c3b286a30466) (w 0x28a43a78c6e859f 0xeec156826515fa 0x1a8c4e786f30466 0x135e75f8afc872f))) (q (q (w 0x1bcc62d82cf072e 0x26fa167c355069a 0x1844e7439789ae 0x2b245ee8397106a) (w 0xa9414c8797132e 0x1a8c37982510092 0x236214ccc5b0eca 0xb3c419899f1006)) (q (w 0x316c3b286a30532 0x229c39342998ebe 0x3afc4e783bb0676 0x1bcc119829915fa) (w 0x316c3b284a50d46 0x285c37a86691502 0x1f0451d86f304ba 0xa6637982571402)))))) (q (q (q (q (w 0xa962f4871318b5 0xa6615282991495 0xa645b5875505bd 0xa963df87bd0a06) (w 0x7741b581d10905 0x3342e185ab0c42 0x1ea4264800f1d7e 0x20444d483d50a16)) (q (w 0x1eec3df874f0eae 0x97413082990bd2 0x292c3798251054a 0xa643c78c5b0052) (w 0xb02014c6f304ae 0x1eec64d41d183e6 0x1274478890a83bb 0x19042a4869a83e7))) (q (q (w 0x100423e837a8533 0xa963e08137032a 0x1d6a167c8fb128d 0x75c20042df8bea) (w 0xd7e1af84570ffe 0x8ec1a68355192d 0x12427781751a1a 0x2544315436b84de)) (q (w 0x12961d9887e872f 0x135e32084c519b1 0x10c22e1c4c50dad 0xec43c9443187a6) (w 0x3b5438b45e98ed6 0x1a6e0b68c7e8cd3 0x18e1d8826f00c5 0x308a379c40d17ad)))) (q (q (w 0x8f41a98b53114e 0x141c61846f58762 0x1cf601487d48e5f 0x20c41a8842108e5) (w 0x1bc239fce1d1d0a 0x4cc04746f187ae 0x23e09480f11d16 0x4a60798129041d)) (q (w 0x30da099ca9f1975 0x256a094c129153e 0x10640e7420f8e06 0x86429f8aa6839f) (w 0x74d8ace 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,95792025203840609213860714810982123061644787936600080),(4,130306422603834),(5,1126019766160826531),(6,732891937579010106412285345800),(15,5704785945),(19,8523522113),(20,2056421),(21,117278791586959355652866064),(22,129757943210147),(24,125357748953229),(28,9150449851755561943188),(31,16711622825),(34,5192915865128830248522170388381716),(39,32156827529101135054549941753077390396298627325972),(40,77077470577602801947582566),(41,22064925534484117701410825),(42,77075773301490041740353689),(43,905319193217540233),(44,70125113957525223174881425),(45,792320313167218020417991319569),(46,90719508267052),(47,38690312092510112016949273),(48,106113744969877),(49,36573806527533112722120745),(54,49851485795126144171606686325478227984),(56,14295769241),(57,846811742735971365320258936857),(59,9224353924389289558162),(60,14227611673),(61,959369536578330726),(62,8523808833),(63,93696437038120666986373161),(64,77378373754333815217905815),(65,66498742336049359281455145),(67,222654191878160),(68,10256772556582583205911),(69,99135754586070623149162501),(71,519990433839854038631796908179),(73,1053968221517455557),(76,1585337443886964745),(77,49183890307792841106855719423296438289),(79,71949455200238316582285150061496270865),(81,7139725125175373859131994627489824),(82,129660245848911147956273160),(87,70124745022639900491784337),(88,8560118005452542083217),(89,9187442419644069290136),(90,621512397172270817904268820620),(91,75565981135568407163469971),(93,855786745887121511),(97,8707908163813104066771),(101,95115876835369),(105,1153058957856039085),(106,140204444393645),(117,49186790657690542240796475388997074960),(122,13134568226422339960868),(123,4649079464410648657936),(128,8449581680390569140357),(130,21763063050494030152540164),(131,1067457577841885228),(136,742796667999798967797046157354),(138,26295833830209098598187012),(140,126034243319974084045209625),(144,1062952328209211555),(147,140200686051481),(148,106115154387097),(149,9076766468696171503718),(150,1148518521636069520),(151,33551602663466231474274334),(153,106114214690962),(154,10330460438842279403528),(155,130307900006554),(156,4990037328446152376214733440073880),(158,1153058958124687544),(162,1121506819476488249),(168,7010586996361904955494),(170,1107991623957405862),(171,487341180581001594229030374894275159056425),(172,107598235323386772274356229),(174,562187348620339343439843423942490817232951),(176,7969961814929762885780),(177,130873267206016255668912160),(178,609131183648982546488788975765),(181,52174774854100312709240647362082373636),(183,9076653869361651818659),(186,732891635790277062173288349721),(190,1148553160681996390),(192,17114341485),(196,77380440041898040515682406),(199,12987084340324968144917),(202,75566497671438363453071514),(204,864783497633407033),(205,100616656552069),(209,2596448046424512492314850085937193),(210,92363339210797),(211,93695551342179360338010153),(213,63473233261631437693843350127387066384),(215,6936836652629852366313405983080464),(216,15532703510497325490232),(219,7748648030109607269836689311539231),(220,7748657933629921552881087796363311),(221,7646723466753359469134773531910164),(222,1026930674324283495),(228,130869688240410236721250326),(229,90719507546152),(230,120960709206169),(231,299607181579075815394786074656),(232,9224362947534483267686),(233,117658147291287),(236,14295695522),(238,17114562753),(240,84626873656075321581182996),(241,96718788228419618752159773),(242,12987084340326578774045),(243,14610042008051426533401),(246,84626873593023827017891857),(249,32039855012065095822385156),(252,855784545655636070),(256,19344510362924130330935312),(257,95668317429913),(258,9445881489759491457181),(263,32946955232150242298314756),(264,130307430506668),(265,12987084340327048880145),(266,14093889002891697938487),(267,96718751334933120869138457),(270,5213195836635615418790359745437798),(274,1148554808472830105),(278,1126029112211103907),(279,84628017489329626034708505),(280,42207978898540510334971110010352074915),(289,3763523139639647027204),(291,616558823847733784346348396647),(292,316949224416996220593685069860),(294,11074297900),(295,125907236135075),(297,38387674710157641310904349),(300,125905424130194),(303,8707894651364685750405),(312,1744463027303781914697658664108048),(313,116556755902488),(317,16711852201),(319,10872717331),(321,100616656707686),(322,125906363687060),(323,11342651420),(324,100616522457190),(325,100617059360870),(327,783718705347706983),(328,819750800901554279),(330,855785096552456294),(332,999917329072070758),(337,792320315454636805206386778153),(338,9482693913113819185306),(339,140754267529434),(345,96718788228417968947961885),(347,1121531562514981033),(348,1540300897388118038),(349,100067035119783),(350,828762947690086502),(351,10330505479787026522132),(352,1126024166086713446),(353,21270224090760580151308210741004443673),(354,1126004372997841043),(356,99135643833548586854195208),(357,7933059333877948137574),(358,107598678076772488548032553),(359,2875719),(360,1153058959198560421),(361,5091409755430649339079610254688359),(363,20273079950280167150804101473730109462),(364,15906586724),(367,1126024165750923366),(368,1108009765697945762),(370,609138438753494299796235944038),(373,299617156656046276470695723028),(374,128655344099495),(377,1531291499445788692),(383,5760474216501333891119185895047188),(388,1022571720197425513278413840422),(389,26297272775342533426520089),(392,1212453),(393,7646760600723223946973118197997593),(394,137454323081373),(396,14093889002892771680311),(398,7220973626086137346667485489569890),(399,12618036868861838139465),(400,108312969625746),(401,1053962173867958469),(402,15369183365),(403,12987084348573386121248),(404,3300675003329830372354129167358101015073333264),(406,102815948316821),(407,51513223638715148482154902050486550546),(411,1531279404348055572),(412,13872528070707239002137),(413,732897075956465328004574511129),(414,131403519107230),(415,1121523864859893944),(416,11611086981),(417,17114800348),(419,136903493427353),(429,63476924662657902754529180989125959727),(431,631424986976139898314602946729),(432,9445602261634725028000),(433,1148524020603625575),(434,4649079464413601824814),(436,9408960966815872720921),(437,49183545469678380126444314332902924311),(438,84627943571740694122012677),(442,58492035724723064825033463455528722449),(443,1062975417483559014),(444,299617156656046271521081237529),(452,1022577162761974256911493046327),(457,11437260579666835849238),(459,1891582218548772944),(461,7896107283539995852903),(463,140203504844902),(468,5050929126724487328157731868868760),(469,589386340951765189600274884433858563047428),(483,6653284013773255429744325292130308),(486,140200283398297),(487,12349374485),(492,316949223752836863949510254617),(494,13872496543862459277368),(495,93696436957031684169343001),(497,166077403523370357879525758679668706656297),(499,16040419431),(500,9445881521099197046974),(501,312064765471603552999140463653385951556663073304682514),(502,140754267357284),(503,15906218084),(504,1783495275789672464),(507,4095636601008636149803),(509,1121531561642565816),(514,619040748813742610065285988506),(522,12987084339227469807647),(526,1126035162142490726),(531,11474127033020337782792),(533,1783460091014864912),(536,12953428121),(537,63476316190369793204402951771094458388),(541,56494542842843440487911710174056972292),(543,316949224343168704206759985174),(544,619041656651832484551779090604),(545,140203638874176),(551,586814107392799275354656374804),(552,77380440041895838472151143),(556,1153058408234557624),(557,13872496543862459138089),(558,125906430697621),(559,1153061709118619838),(560,5679210876330948822257730150629380),(562,12618036868861838114889),(564,1153058410315030681),(573,1121531562515144857),(575,1648386740300103743),(584,316949224343168704206760099896),(587,1531270607986597908),(591,8449568162990792015974),(592,11953940565911115702281),(593,38690164671705201660174372),(594,13872523567110497427481),(595,1031445275377049801),(597,130306960695340),(598,63476316190369793352242616738785730580),(599,1053968221517553861),(601,136903963189435),(602,140753327726749),(610,118210990497894),(612,13423403111),(613,9445854497301805211801),(619,8154447287659701805158),(621,3300651856152882957226847099102325376385490962),(623,11611217941),(624,116556756066369),(625,6937277358981606520289615566544916),(627,15369314457),(628,871594417187070589593834405905),(631,732891635790277066021579030553),(632,732891937394493123879929782280),(633,7140274777203162990485819206402078),(637,490950639540117548),(638,7121285486749557244006),(639,9372063017956088922215),(644,1585337443887456288),(645,1153058409173942374),(646,4990059617109146421714383445049446),(649,1117020814115668071),(651,1117020815994716263),(652,11843386222602208837688),(656,100616656683156),(657,136905036931259),(659,13208364209366676987945),(660,2596448041889454208222409592586260),(662,15369789542),(666,15053110669932885622814),(667,534855084482626399623435165798),(675,14942268070955837972498),(681,1126035161941237907),(685,15772442726),(687,128108339716198),(688,12349415468),(690,131406874599526),(692,124807925784678),(693,102762974757775526815367188),(694,12544330952411214749716),(695,1108007018932379750),(696,128108339978342),(700,140754267496677),(702,106114483167365),(717,125352446599271),(718,66527500755045),(721,968375087236694169),(722,9076870068534930620518),(724,9076843043636752203878),(731,9076870068534930358374),(734,1071984267951915110),(735,9076870065234516426854),(736,125906632155293),(737,74961998025784283379335270),(738,14295605381),(746,5679683812952524318049365980815368),(747,1022641235424445849946437165076),(750,9445881518899032973502),(751,131407344418919),(752,128108474212454),(753,107602773510669178124435557),(755,135255098613915),(756,113643749955257345633607721),(757,136904835670118),(761,89464347826477860678582277),(762,16577388646),(765,96718788228421268019716125),(774,3911137633424881598480),(782,128106594902118),(785,828762398336139292),(786,1896085819988181048),(787,973114566983039885194119266308),(795,128108473950310),(796,16712130662),(799,104466155495577),(800,16577650790),(803,17114783846),(804,15235047526),(805,136904835899494),(806,140203773485158),(810,106113879220377),(812,15906676780),(813,871606506445257733636612358161),(814,59488956659663842370159874275707002916),(815,5050896940586398461057778566004888),(817,1585336893997326367),(818,106390195064588418765283360),(820,71637267522876469729919132),(822,1031432078150107238),(825,115461234321236863430344766),(836,75866884406888206613766247),(837,1148555358027145318),(838,1148547663123529830),(839,1071984266945257574),(840,616564265600477159501667254374),(841,1153058406153920614),(842,1153058408100339814),(843,855784545454309478),(844,1062977070777794662),(845,32039338390617948640468996),(846,77380661402820878118953063),(847,1148547110884655206),(848,140754199847014),(855,1062975420436652134),(860,15369281580),(862,8191322758109136601190),(863,1126025815018365030),(864,7896035226495378194534),(865,135255702519910),(866,71637488915331101794599060),(867,609136625364764877852272533606),(869,51513264203524986388969750141889331220),(872,1022577162761704023889407107099),(873,1031433178601300070),(874,100616656568422),(881,131407545745511),(884,125359560679527),(885,126941712560545388294848554),(887,84629271813875194875027476),(888,125905424031891),(889,2596448045818167969569972865466397),(890,36573806527521016886173737),(899,200118431940652),(901,20106967047813304827172369441201922084),(905,14228119617),(910,7261909810680061145029287881261091),(914,15905620012),(915,13872496543862660702264),(916,130307833176221),(917,140203637866554),(919,3911115112127941615632),(924,12885942392),(926,17181802725),(927,980545229902249597888614555689),(934,56495496140858448863725195176966258692),(972,1693423836756508728),(973,1148520721666203798),(982,472931785319265431899316387872),(1007,16711393433),(1013,14093889002892771967038),(1021,1153061708313116862),(1034,51509349559822499632578216524083494916),(1035,213862125879372),(1036,216056316706820),(1038,218255339962372),(1039,224854490333217),(1040,220459195646028),(1041,124521868339641412000743429),(1042,224852409729028),(1043,224853215133712),(1044,126033025614159698469126149),(1045,128450877253388956818538501),(1046,299612925304997153128940077076),(1047,12349415587),(1048,217706389553168),(1049,3481897),(1050,12953510036),(1051,213858098855952),(1052,3547417),(1059,3219725),(1061,11342651525),(1062,215507366297616),(1063,126034132481866612198375459),(1064,220455168622608),(1065,128451984121095870547787811),(1066,487303957775044286251988678992109318160400),(1068,11342610578),(1070,3219733),(1071,3252501),(1072,11074052140),(1074,3252503),(1080,1693419985244266537),(1081,3514649),(1083,96718788228421268221132829),(1084,3219739),(1085,13208332683068834390054),(1086,12544330956260780974100),(1087,1693423287000793144),(1090,3547421),(1091,14499546213186808733714),(1093,128452869835063674763231274),(1094,38690090826179362685386788),(1095,126035018231867610875183154),(1097,3481929),(1099,3219749),(1102,3252519),(1105,2353026940205645760928668862193700),(1106,3449129),(1108,3547433),(1109,3219755),(1111,3416365),(1113,3547437),(1114,3514697),(1123,3547447),(1124,3383611),(1125,3416379),(1126,1540300897388240966),(1127,3547451),(1129,3219773),(1131,11806488200064943980575),(1134,12953354393),(1135,122060489269402),(1139,8117409660681015500948),(1140,21270102396309607775916314000624058400),(1141,3187015),(1143,3219781),(1148,3252551),(1149,3285319),(1153,3514711),(1154,96718788228421268019716113),(1156,4095654622005155168302),(1157,217710416576588),(1159,3219805),(1160,224307486343244),(1165,3219821),(1166,216061149134924),(1168,30528513220555479160430617),(1169,3449173),(1171,15369437337),(1173,3383639),(1175,316948316837138246792202813510),(1176,3800421132487614603289),(1179,12617996332616766644249),(1180,1343545),(1183,1010192623511919282263966466076),(1184,38690090668519285766406164),(1188,36573843380488864300204052),(1193,3514721),(1194,17181671597),(1195,636367678935053050150688849961),(1198,36573991003988744512839721),(1199,930969599633477189229926088745),(1200,3383655),(1206,299617156803692288304013049892),(1207,986391133604241540),(1208,121510733242538),(1209,732891938021731961982089986073),(1211,120409074008211),(1214,12349448345),(1217,1067470223769706644),(1220,14295572633),(1221,8191327264458147430550),(1222,124826092412252981700476978),(1224,981896881705017517),(1225,11437427216151650689062),(1229,1384601),(1234,1130524467246309524),(1236,16711688340),(1238,129659987594501263653478408),(1246,10872922261),(1248,126034354072506568654004260),(1252,316951037731956681741569605682),(1257,15906586797),(1262,12349284396),(1266,7895778456438451929117),(1279,120411020501140),(1284,129207985799332),(1285,1585337443887226897),(1286,970648358311206202707257393174),(1290,53171716242296394293606361263161925677),(1292,6863013038268764102685),(1297,824251101053517852),(1303,137453719101613),(1308,117661972979867),(1311,1507349),(1323,11611218068),(1333,968378385771602070),(1339,17181671611),(1347,7139725120943063408164640636682244),(1348,299617156656046268773308801044),(1352,12987084338677445558301),(1353,846844682090599974905636642838),(1354,103374594950225399827062815),(1356,10872889493),(1359,11342749842),(1363,3911115109376611991556),(1364,1343509),(1365,3416405),(1366,15705284821),(1367,3547457),(1368,9408947483511157735574),(1369,3481957),(1370,16624242828372074685399044),(1371,140200686051494),(1374,886400735498763035597200678959),(1375,21270102396309607775916315100404187168),(1377,1026915284316102803),(1379,58488628277434375728831376117750546448),(1380,3383607),(1382,767561209928672056132652630020),(1383,1153058410315186345),(1384,140754200363191),(1385,11474419814281224454200),(1388,71335257271255916770336908),(1389,7261870194180952373614738944606230),(1390,14295531677),(1392,106114550341785),(1396,886400735498763035597200613417),(1397,108203177889075699699343401),(1398,93696104717478324525588505),(1399,3449175),(1401,742796666782169733297973993489),(1403,137454792908957),(1404,14295515285),(1405,14295531682),(1406,15369281682),(1407,12987084358468990853152),(1410,117112149655684),(1411,3449209),(1412,135255098540219),(1414,14295695529),(1416,3383679),(1417,125906430623890),(1419,12987084340326579052573),(1420,14295695507),(1422,1121531562716471449),(1424,1148554809747972280),(1425,17181958380),(1426,38387933090666664973017104),(1428,1153038615077929004),(1430,140754267316397),(1431,8560320693827207323812),(1434,3911115109377417396240),(1437,1153058408234655928),(1439,1026932878649893029),(1440,316951037953367145274854064160),(1441,732891937394475107832152924165),(1443,124825391170226766032961571),(1444,140754200232119),(1445,15906676954),(1448,136904768684225),(1449,13872496535616122003512),(1450,1153058407294771353),(1451,770206256258523282),(1455,140754267447469),(1456,14462634679850527547410),(1457,12349284499),(1458,3416421),(1464,106114751733918),(1466,9076626847212655263888),(1467,12819243169),(1470,10330428905398147907601),(1471,9445881521096176894135),(1472,13134626772667739963428),(1473,12349448361),(1474,9076626847213192241302),(1475,8560320698775009566884),(1476,16712130759),(1477,316949223900316227203183804448),(1481,140754603049180),(1484,12349448355),(1485,11611168916),(1491,12544308438262644121620),(1492,140200686117008),(1494,13872528070708044431415),(1495,886400735498763035597200547881),(1496,2056396),(1497,12349415581),(1498,16711491741),(1499,12282306708),(1500,12349317267),(1501,49852094148566569341403767552728121356),(1503,14093889002893577216062),(1504,13872496543863465844792),(1506,140752252780588),(1508,12752216218),(1509,12550619199),(1511,13872528070710259261496),(1512,9371810715761507786807),(1513,140200551866512),(1514,2596448046424512492315399908884512),(1515,316949224343038084972145934368),(1518,11437553315291949621286),(1521,17114693825),(1526,11437553315291949621270),(1527,10330469437794794242065),(1528,14093889002891697963059),(1529,94905362591999278646181930),(1530,59153242260470949063039849106093047844),(1531,139652943298715),(1534,1144051760346538171),(1535,9408947493956786569403),(1536,25993897523213369436422148),(1537,13134626775416653520932),(1540,8560320698775009304709),(1541,12752216234),(1543,120410819035284),(1544,1053959424484868244),(1550,17181597867),(1551,1126006022265561242),(1553,732891636823294734149783724068),(1554,93695551328666912121307177),(1556,8560320698774203957381),(1557,3088665),(1558,316949223900275679411294093332),(1559,4685950428514630352912),(1561,9261256435132012273865),(1562,93696104717478324525719593),(1563,12953510052),(1565,9076653869361651851427),(1572,999917328065290387),(1573,84627500849882924891447316),(1574,1153058408234418329),(1577,126034354072502717410082821),(1581,2056318),(1582,13134568225872584286281),(1583,2048704126141286925042070294044694),(1585,968375087236694163),(1587,15369347220),(1589,15369511081),(1590,631424986976067842369496899746),(1594,107598678076773038303813667),(1595,1121531562716307640),(1596,36573843258876829008003101),(1601,9445854497299926286489),(1603,6653175107998081659955539956252680),(1604,14295695517),(1606,93694961032856553415655449),(1607,74356833941526190025367704),(1611,16624427273292065200537604),(1615,2596448042191390533248481524785184),(1620,12101532526851584761873),(1622,990910129817329812),(1627,21269412663145117332952779528645902361),(1629,106114214822036),(1632,38690090754112971480793144),(1633,1540295949854367814),(1634,8117409653533988520083),(1635,4650192679346953753542172177731869690672070694),(1637,583965419778733641545224454123686281289748),(1638,12618104419007823659030),(1643,106115691372688),(1644,9076793500193768792262),(1647,463042169349179571497212215443),(1649,117659958976631),(1650,121510733267131),(1652,1765480877145907216),(1656,130307900031163),(1657,129205368479917),(1661,732891031327367254858969456648),(1662,1126004372998037667),(1663,113643491687329512737407017),(1664,1031417784297619619),(1665,1153058409375342775),(1667,125352446599209),(1669,881516070392483148200608563220),(1670,732891937394538162075562434568),(1673,17249017982),(1675,108203214751036998446268454),(1676,13208332683067693391913),(1677,3763460089245669244944),(1678,16711622720),(1680,17249017920),(1681,314454603700608953585051533320),(1686,1153042463771328556),(1690,15369437357),(1691,16711606436),(1693,954852741670437013),(1696,14093889002891228201019),(1698,12544308434414017421332),(1699,12544308434414017421337),(1708,881448370804924729788666847273),(1709,1720444882482896955),(1710,792320315454636805206386647065),(1712,15772459228),(1714,1531287651087982612),(1720,12618117933655130808342),(1725,15237582612070249488413),(1726,141303888740479),(1732,17248559230),(1733,17248010304),(1734,792320313167218022068265541673),(1736,792320313167218022068265410585),(1738,89467041267289802433413156),(1740,7261870194180952373618037546737705),(1742,7261909810680061145035885890830374),(1743,125909316288644),(1745,6287839149721668752245907385352196),(1746,732891937394538163725098360867),(1750,6003850751135540083360996754907157),(1751,14905257468874591666192),(1755,2531773935528590787552497903237215776657238207537581604880),(1757,8782540868951955669640180626825224),(1758,9076798001593969721415),(1759,3726688208735562776580),(1762,402942841365855493884212297054180364845060),(1763,89464606297072073175277604),(1764,1032478869355459468289701797907),(1766,1585337443752861719),(1768,107598678072269438676475945),(1771,1022575349041176433238810968114),(1774,17181802683),(1776,314463067251288954506465132569),(1781,14093889002893577404503),(1782,487326889899282490291595814244302061297734),(1784,732891939128536614101915607048),(1787,14295531673),(1789,216057726263300),(1790,1107986124788408470),(1792,84626873593025476553809925),(1793,140204444418241),(1796,4685950428514630565959),(1798,7822288782596716560530),(1799,1153058408301600951),(1800,128654404575399),(1801,1126004372997906579),(1802,3173164278886158188548),(1806,96718788228420168508170271),(1807,7859258841836089974932),(1811,16711606420),(1816,84628017358724685340286996),(1819,17181745372),(1822,1049464070926041191),(1826,17181663445),(1829,767547911855336759653988171780),(1830,12618469227620675018774),(1831,1026942225304035460),(1836,12349317273),(1838,792320313167227027617514594333),(1839,4686026979260921790480),(1840,990910679707459780),(1842,12618104422856248696902),(1843,22971287808256118655918084),(1844,609131789255712101706524459157),(1846,113643749955257345633689655),(1853,38387305887873854989656080),(1856,109959283810345),(1862,32039854998550446904426512),(1863,973114566983012863045458378756),(1864,14646867932857311076356),(1865,1769961385082691605),(1867,10330847748410300375048),(1872,314470321470415540719135735824),(1874,12953395363),(1875,13171520269062503202872),(1881,2454463750953809414862041415729188),(1882,12987084358468923686941),(1883,12987084358468923293725),(1884,36573991008492344140259364),(1885,115465033918148489647759422),(1886,777463219196379063835288641562),(1887,12953264275),(1888,15369437347),(1890,141303955857534),(1897,16712130686),(1908,107598235323386772274618404),(1911,12101532526851450347528),(1912,12987084340325773451281),(1913,12987084339226262118417),(1914,15906586668),(1915,105565330546713),(1916,12544240880419002884121),(1918,140754267496621),(1919,8449581680390569533588),(1923,12544781329417523314756),(1929,2924855),(1934,25993897577256564964868112),(1939,10330428905398147923985),(1940,115457138711704186634616879),(1943,58492035724723064898820443598993276945),(1946,12544308438262509412371),(1947,126034354072502717410123781),(1949,17181917389),(1950,17114800333),(1955,136354744041577),(1958,93696104703966974746763283),(1959,16711688356),(1960,14462540114705189806110),(1962,767558489734897463723427012627),(1964,106115154288793),(1966,7261394823392441142178132672167959),(1968,93695551328666912121233430),(1970,96718788228419618752356381),(1971,12282175636),(1975,338962116041915530417128072931203161063590),(1981,15839494331),(1983,12282208409),(1985,7121298997547969519769),(1987,103367511472574634396368969),(1988,93696215524046854884311065),(1989,792320315233275876321805074477),(1994,12101960385858816737288),(2001,10330469446041131466760),(2005,77380661420849021799080155),(2009,1126035162142490787),(2011,1026930674324283433),(2013,1126035161941205139),(2014,140754267365533),(2016,125357748330601),(2019,140200686059703),(2023,75566940555442764249710789),(2024,118211795460249),(2040,316949223900316228302896824349),(2048,13872528070710259392553),(2057,36573843258874629246492701),(2059,58492035724723064898820443598993260561),(2060,15369142418),(2062,12987084340327048912969),(2067,837769594772398143),(2074,1031441425005617305),(2075,16322195845417702990692356),(2078,792320315233275868624284024861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c323b1c3d11765 0x20043ca476d87a2 0xdbc65b476f8eba 0x1b345c347778832) (w 0x1dee29685b68d9b 0x320a11fc23f1685 0x99c42743e187c2 0x20746df823706e2)) (q (w 0x12642b581588f03 0x99c40c40e981d2 0x37ec31383950226 0x2b405384ec8933) (w 0x325c47c871c814f 0x2b608d81171062 0x15ae1e2828309f9 0x37c238ec8171079))) (q (q (w 0x184c505478786b2 0x200c79787899006 0x341ae478d8c26 0x2604390400d855e) (w 0x1ec42c684c111f2 0x2c445df87eb0e86 0x200c3cc89971256 0x1c642de479f8c26)) (q (w 0x2c442c687eb0976 0x1d0c3ca89971256 0x1e8630988030e62 0x7d428780ed1045) (w 0x14bc28480670c56 0xb54383888a80cf 0x63c0c683f51776 0x1962fe80651046)))) (q (q (q (w 0x2d040c6c0a10c55 0x246c032891c85ab 0x18ba032c90f1156 0x20ac04ac095012e) (w 0xb5403285f101da 0x217440c80670936 0x16f447b871911de 0x6bc2c684bb0982)) (q (w 0x4741c787330e6a 0x2c1c5498795179e 0x233c459890312a6 0x26cc4d88b11118e) (w 0x1e845df89b7136a 0xa6c14b86b3053a 0x184c3b586a30d6e 0x99440183b100be))) (q (q (w 0x196133826b04de 0x264272850f1211 0x16f435188b50f3e 0x18ac13287190976) (w 0x1d0c2c6867f025e 0x47c5f883950666 0x24ac3f587b11526 0x26844a987b31592)) (q (w 0x2c445df87310f2a 0x19e30988030ed6 0x14c025800304f1 0x20f444f850f09ca) (w 0x20dc04381af1cbe 0x4bc351862b00ce 0x19fc45a89530b7a 0x99419989a10976))))) (q (q (q (q (w 0x1c641ca87950b1a 0x1cc43a187b30f62 0x1fac5f8811f023a 0x24ac5888a93177e) (w 0x17c309876b1592 0x25ac35d40039006 0x2802033c4c111d6 0xa43eb881318d6)) (q (w 0x262452f40978f1e 0x17b404b89fd1396 0xe543cc80650fba 0x1cc45df89b7118e) (w 0x2f3c3ca875d0e6e 0x17c3b58003132e 0x134c033405f9006 0x1d744a6805f0c56))) (q (q (w 0x240c2c6867b00ca 0x1e643098735136a 0x2efc4db88c7072a 0x265c3ca87370e62) (w 0xe401876b0006 0x40c00782551975 0x20bc4e58a5f16c6 0x40c589405f98d6)) (q (w 0x26ec4fc89fd16c6 0x40c1bf405f80be 0x270c81a8a4280cb 0x1d7c02f8a4713ea) (w 0x26ea02fc3a70eba 0x42c00789c31d4a 0x266c4fc40678206 0x25e1be8067138e)))) (q (q (q (w 0x25a076c99b138d 0xeb41d883b3074e 0xe9c58c40978006 0xc1d980ed0006) (w 0x2d8c4dd40ed812e 0xecc1d3809701da 0x270a04bc0030762 0x26e2076c9f51336)) (q (w 0x159a085c2871766 0x42c2fb812f947e 0x17c04b853b074e 0xc1d683b10766) (w 0x14ac1cb426b923e 0x21f425c84ed1246 0xdec06d8255056a 0x24742fb850506fa))) (q (q (w 0x31ac47b85bd0216 0x1ec425d84c10e32 0xe2446687eb0f66 0x1874135892b1622) (w 0x13342ab83a70c26 0xec41d9809701da 0x9ae4018003075a 0x2aac4cc8f470f21)) (q (w 0x275406d85f710fa 0x1e3c72c837d124e 0x9ac143c9bb1006 0xec41d9805f074e) (w 0x25c3b58003075a 0x2664555812e84d7 0x42c2fb8fc10f22 0x200c076828718d6)))))) (q (q (q (q (q (w 0xec41d9805f074e 0x14ec3b58003075a 0x21f202fc26b012e 0x141c72f40ed9556) (w 0x158c315862d0142 0x26644d08aab12a6 0x1c7c33b85f70f22 0x23343f5811f0216)) (q (w 0x24ac58883891ae2 0x14ec02f83a70c26 0x1dac40180030766 0x284746411f8ebe) (w 0x79449785630c5a 0x1ec438f86770bee 0x2efc3f5810b0f66 0x1cba097c53b0c26))) (q (q (w 0x158c315862d0142 0x223c3d9810b0bee 0x23341c386751392 0x26bc4da89031ae2) (w 0x265c3c886ab025e 0x184c08f891f129a 0xecc29d805f074e 0x1d7c3b588030006)) (q (w 0x25c00183b11402 0x17e1e989268007 0x35c51c806710b1 0x2f241ff86e90eb6) (w 0x19f46f540678f82 0x31ac4e140978e82 0x28ec500806709ce 0xc2178425082e)))) (q (q (q (w 0x1e3c1c2858709fe 0xe3466340678fba 0x14ec248843f012e 0xc309876b0ebe) (w 0x2c444b0899904de 0x200c1d88799132e 0x3d7466340d78d5a 0x1d1c04b858c8217)) (q (w 0x25e588892b0c26 0x163a085c10b0731 0x297a08fc74b071a 0x273c02f875d00e2) (w 0x25c08f810b1496 0x2b24495896101ae 0x1ab43cc89971332 0x1dac03383b104de))) (q (q (w 0xc21286131006 0x1e6433c8dea80cf 0x231c4cb89b10732 0x163c49a892b15de) (w 0x1dac39887350e6e 0x37aa04bc6131006 0x164c1cc87430cfe 0x24ac588811f0b1e)) (q (w 0x25c3ca89971592 0x1dac03383b30236 0x19e00186131006 0x194c53a86371401) (w 0x86c35187210db6 0x1d1c4cc8b6504f2 0x13a40438987113e 0x26844a989a31072))))) (q (q (q (q (w 0x1c642de8435086e 0x200c2c787431bd6 0xe6413280671622 0x2b241d98003023e) (w 0x265c49585930976 0x184c08d876b094a 0x1b6c187835c812f 0x1c8420882b10dce)) (q (w 0x250407180210036 0x1a8c04b8049156a 0x22dc4c387190b7a 0x21c1328deb11a6) (w 0x12ec6748d1b106e 0x13a41cc87430a86 0x254c08f858f0b26 0x2c4441c88b31152))) (q (q (w 0x268c4d08ac91256 0xecc08d84a5132e 0x109430988030ed6 0xc21a8437085e) (w 0x17f4316401b80ce 0x18ba06bc201012f 0x133c071c62b0326 0x1ac187818f1052)) (q (w 0x243c45b835d01ae 0x1e246748837156a 0x184c40180530562 0xc21a8437084a) (w 0x1e2480b406b8762 0x1aa085c6131006 0x346c39084f70dce 0x1d0c2a185411bd6)))) (q (q (q (w 0xe4421f858f0b26 0x2c444cc801b00ce 0x42c04389871166 0x268c45489a112a6) (w 0xec43ca89971256 0x10dc309876b1006 0x6aa035c003086a 0x17e472f891d1bae)) (q (w 0x18ac31782011d6a 0x184c588858909aa 0x214c3738720825f 0x16343a187471bd6) (w 0x2c440208819025e 0x184c4958087130e 0x14cc071830e8083 0x1c8427b86e701ae))) (q (q (w 0x330c3a180131bd6 0x346c0d7804d1cca 0xaac08e835d0082 0x261c0358399055a) (w 0x243c41e88b71226 0x42c6748837010e 0x19c21a8437084a 0x2c44564899f0036)) (q (w 0x254c4d188a91166 0x265c495811f1342 0xc40183b10f2a 0x2062009c76b0c26) (w 0xa841ae823b1a1a 0x150c1c880eb0083 0x184c68d81af0572 0x22dc41e8ce9084a))))))) (q (q (q (q (q (q (w 0x1ae21b8435106e 0x38e0cf8629032d 0x1284207806f09ba 0x3bc3c085891b4a) (w 0x14c00b83991032 0x234c42e88ef108e 0x21e42a081730a76 0x103c07140178a86)) (q (w 0x8ec010801d09ca 0x5c1578ab5004a 0x1c8427b86e701ae 0x15046f5804102e6) (w 0x184c3a1853b0a86 0x243c46988791062 0x21c4c38837116e 0x223c5928200802f))) (q (q (w 0x135410f862b0c5e 0x1042f982af1032 0x163c2c6811d0722 0x20dc45b806b002e) (w 0x10dc217842519d2 0x5e309811f086a 0x18ac31781f50bf9 0x18b40cb85fc80a7)) (q (w 0x1c8427b80530142 0x3bbc26088f91302 0x8ec010801d081e 0x243c40c8173004a) (w 0x7604c887911a6 0x13dc49f80251049 0x1c8477882131dde 0x7447b897f0982)))) (q (q (q (w 0x1d0c2a185411bd6 0x99c21f858f0b26 0x5c3c680990722 0x10d421b842f084a) (w 0x266400d80670006 0x22a44428b111592 0x26844a988b51346 0xec43ca89971256)) (q (w 0x5e309876b1006 0x407200ec6db0e41 0x1d0c72f81af0a2a 0x21c4c3801d1bd6) (w 0x10dc00b810b0026 0x2c440338003086a 0x26844a989a31152 0xec43ca89971256))) (q (q (w 0x4e309876b1006 0x273a00bc52d0cd5 0x961198a4b11ba 0x9941c88e4d0b79) (w 0xaa4212802480a7 0x19c351871900a6 0x2643c4876b0006 0x6c1d888030c26)) (q (w 0x265c49589a31152 0x1e544d089530026 0x14e401876b0762 0x163c1c880250551) (w 0x2640298deb0e86 0xc21286130f12 0x268c4548b110036 0x265c49589a112a6))))) (q (q (q (q (w 0x1dac40183b10f2a 0x341c01487d880a7 0x644012830f0e4a 0x18ac31785ed0326) (w 0x13dc37380d70a66 0x1d0c6f58721003a 0x244c4c38e651986 0x21c68d81af121e)) (q (w 0x1adc0298ce9106e 0x22cc4a980130d66 0x268c4d0892b1622 0x1dac1d88795132e) (w 0x10dc21286131006 0x6c0338003086a 0x760c6862c8027 0x6c012c99b139d))) (q (q (w 0xb6200dc0131402 0x14e53b8ddd19ca 0x273c2f682c313d1 0x2403887d915ee) (w 0x292c3e0861314c6 0x6c39a875f1476 0x10bc21288030ed6 0xf4c7c1401b8006)) (q (w 0x275464489f880cf 0x271c64489b880d7 0x19e4320877a80df 0x28613286a30e32) (w 0x337a06bc079139d 0x2f4c22a84570412 0x38e3e380f11c26 0x2962075c3490dc5)))) (q (q (q (w 0x19c435586430126 0x1a8c5a580170cd6 0x155c1398c5a802f 0x200c5414093803e) (w 0x176430f40f19502 0x18d43538ee88217 0x3fe07f819a825f 0x17945fb879b030d)) (q (w 0x23c06c8c4903aa 0x23e1e581310aa2 0x1324047884b001d 0x2a6414081610b6a) (w 0x2e1436a8dfd14d6 0x29b41e5878b0262 0x92c058812c811f 0x1f454140b18796))) (q (q (w 0x20dc36d8bae81b3 0x13441f883d123a 0x4c61e089dc825b 0x14620b0c35313b9) (w 0x28ec53a8f650eba 0x5ce1d6876b13d2 0x111c66b8b7100b1 0x11241b14059878a)) (q (w 0x5ae1b7816a830f 0x12cc29185250cd1 0xa41688c36831b 0x4bc1198f4e831f) (w 0x64677c89251566 0x1a620c9c4ab0fa9 0x187c636419b8c96 0x10041ff81770452)))))) (q (q (q (q (q (w 0x191436641778f8e 0x6ae77a87d8833f 0xdfc0818c8f15f1 0x15343a983bf153e) (w 0x23420241af8a92 0x9da09dc13b03a6 0x7d634086850666 0x1620e9c1d303f1)) (q (w 0x121202cc2830c3a 0xa420e40818102 0x82606688348403 0x84e35b83bb12e5) (w 0x87e3b586ad15d1 0x2662125c34b055d 0x99e35887911382 0xab2135c3731ea9))) (q (q (w 0xe0200ac0150042 0x862c18983167e 0x2e0213cc6f90b7d 0x612140c6a51d4e) (w 0x6162a68a9f15ba 0x12740118019029d 0x1b4430b81c88033 0x1b946eb4283822e)) (q (w 0xfa408587fa850f 0x187a046c08d0896 0xecc3ca410b83ae 0x2c6400741d78ed6) (w 0xe6404d80ac852f 0x20646fd8335046e 0x3d3425f88f70932 0x1dac13785271a32)))) (q (q (q (w 0xa6e359875d0766 0x7a60f484370505 0x1fd43fb844d0c3d 0x8b63e4822c8507) (w 0x160c2a68a9f15b9 0x1ed40ae429d8212 0x18146b08c1082bb 0xaa43338adc8553)) (q (w 0xa457b83150212 0xad63de85788553 0x1ef43df83230b05 0x9e468042b98eae) (w 0x3c26385130512 0x19bc25784a90962 0x15342a58afd0cd6 0x9e63ac87530a92))) (q (q (w 0x2472144cacf1401 0x1c8c07b897f0c22 0x345c3408333185e 0x2f410742c38c6a) (w 0xc140ce81a10ba6 0xb0c26786570482 0x18d435887670eba 0x18c431687030e02)) (q (w 0x268c44281f7081a 0x265c4b0899916ca 0x1e444d089531de6 0x20243b386b10eba) (w 0x8cc49c40bd8be2 0xc0c17d8b8b033b 0x2d9431a86570ca2 0x1d7440487911332))))) (q (q (q (q (w 0x9da0d0c7670d62 0xcd455e420f8662 0x1bc047806a85a3 0x14f4553406b874e) (w 0x27c2037c5630a7e 0x23c51142d58c46 0x26e40848520860b 0xb541828199138e)) (q (w 0x11cc1d383ad00de 0x12f4272862905a2 0x20fc42683c70096 0x2aac4d18aaf08c6) (w 0x25844d088b51332 0x1d9c4048791132e 0x7f40ff81eb03ee 0x27547e889f88097))) (q (q (w 0x94037c9fb1376 0xc3e2f78562860b 0xc3c18284bd1985 0x12c48e88190a8a) (w 0x1c0c0d081f703fa 0x8e417d83030e02 0x1944119823d0482 0x2d94555892b0cae)) (q (w 0x20243c889971332 0x18d435887670eba 0x6867798e7a8097 0x207c39185fd08ee) (w 0x2084488897f127a 0x7fc7334241923a 0x20241d68a9517ae 0xa1c0628590861f)))) (q (q (q (w 0x8e418790370a86 0x1c043738c03061a 0x22cc5578ac90482 0x254c4cc8b651346) (w 0x124c246848f1342 0xccc4958cc30096 0x21ec31a84bd0d02 0x20243c8899712c2)) (q (w 0xc363b386b10eba 0x21c2c881c51f0d 0x7d481b889f0a86 0x1d9c25e86810666) (w 0xc562a18286861f 0x285442688191bf6 0x2b2418783ad152a 0x24ac66189a3155e))) (q (q (w 0x258425e86810666 0x1d9c4048791132e 0x24f440f80968663 0x1c0441089110c1a) (w 0xd5c198821b1806 0x254c4cc8b65061a 0x124c246848f1342 0xccc4958cc30096)) (q (w 0x21ec31a84bd0d02 0x20243c8899712c2 0x25e3b386b10eba 0x86e17e82f71805) (w 0x1c8c2fe86651d75 0x24444bf893d103e 0x213217bc91d1042 0xeb454a8391120a)))))))) (q (q (q (q (q (q (q (w 0x164c2a18819206e 0x12f4404876708ca 0xe2c18a881c85fb 0xeb42fe84791276) (w 0x213413b8ef303fe 0xc3619988091136 0x3bcc1438373061d 0x243c40c85fd0a86)) (q (w 0x86c17e8615061a 0x268c5578ac9012e 0x1c0460182390926 0x330c43d833305ee) (w 0x123c24684bd0d02 0x254c31a89610096 0x265c4958b111342 0x20243c8899916ca))) (q (q (w 0x37443b386b10eba 0x26645b28b1105ee 0x123424789a112a6 0xccc4958cc30096) (w 0x21ec31a84bd0d02 0x20243c8899712c2 0x25e3b386b10eba 0x1c8c2fe86631669)) (q (w 0x9044bf893d06ae 0x3872120c91d1042 0xb5217bc809075a 0xe9c035c3b900d6) (w 0x18bc17ec1c7157e 0x7ac17b81f5099e 0x268c557899712c2 0x20243c889a112a6)))) (q (q (q (w 0x264052430d8ece 0xd5c0ff830f8a62 0xc3430c884d012a 0x26844a9889b1286) (w 0x2563b388090f22 0x37ec31380c7050d 0x11b4186c4cf03ea 0x1864316862b08de)) (q (w 0x209c418894b113a 0x258440c871b1592 0xbf431643159de6 0x1b418a81eb05ee) (w 0x211c48785fd1de6 0x22cc6018239012a 0x1c6c04b849316ca 0x12344cc82410dce))) (q (q (w 0x18d44cb804b091e 0x268c55789a112a6 0x1d9c358875d0f22 0x2abc12087011012) (w 0x123c4d089531346 0x1ac43c8804b091a 0x2563ae88090ece 0x1ae1d383ad00d5)) (q (w 0x71c120c8270a69 0x18aa17ec62d08f2 0x252c44e8619061a 0x119c0f5881f1062) (w 0x20642fe8ef305fa 0x1c6c4b08ac9121e 0x7ac0ff884c85fb 0x18bc26781f4861b))))) (q (q (q (q (w 0xc3a18ac1c70846 0x11e418a884d0c32 0xbf444d8943061a 0x1c6c60182390602) (w 0x254c4d18aaf0e02 0x18d44cb89611342 0x1ac5b2821b0926 0x1e444cc848d012a)) (q (w 0x1d7440487670d62 0xbf6025848f012e 0x1c8c23c85fd0341 0x20844bf830d127a) (w 0x86c03582fd123a 0x2d944d18aaf012a 0x25c24789a112a6 0x1e444cc804b091a))) (q (q (w 0x1d7440487670d62 0x6862e4862e812b 0x1c8a17ecef30a62 0x345a187c98107e2) (w 0x172c267898d0446 0xc54316862f0b9a 0x265c4b086350c22 0x20243c889a112a6)) (q (w 0xcce3b386b10eba 0x263468b822303e9 0x18b431785cb099e 0x3dc3f187e1084a) (w 0x2584187889d0666 0xbf427c8635132e 0x1d743c889a112a6 0xbf640487670d62)))) (q (q (q (w 0x11d2187c06b08f1 0x2abc17e84790436 0x1e444cc8b651346 0x1d9c358875d1012) (w 0x7f418243338096 0x123c04a806b0666 0x2eea04ac04b012e 0xa8c3d987e908ce)) (q (w 0x3dc59a8e671156 0xb0c31781eb061a 0x19fc134804709b2 0xd4c1db82ab19f6) (w 0x2c4404a823d1ba2 0x268c45488b3155e 0x26844a9899916ca 0x20243c8899712c2))) (q (q (w 0x123435887670eba 0x18aa04ac04b0926 0x9da1aec5d10b9a 0x18aa1bfc2231bf6) (w 0x33ea1c3c5cf0b96 0x14d21c4c353076e 0x18c431581eb103e 0xd7448e87b10bfa)) (q (w 0x7f45eb435d921e 0xbd41788277060a 0x1c0437580051806 0x26341c3891d110e) (w 0x26645b28b0706fe 0x13441c486830926 0x133c1ae89a31152 0x123404b80950d02)))))) (q (q (q (q (q (w 0x265c4b0804b091e 0x1e444d089530c6a 0x20243b386b10eba 0xc140358fa285e3) (w 0xe1c2a380c705eb 0x26844a989a31072 0x1d9c3ae88090f22 0x268c41c82f4818f)) (q (w 0x1d9c3ae88090f22 0x6860d0863085eb 0x88c40c80c505e9 0xbc444f80c7131a) (w 0x123c4d0895306ba 0x1a0c04b8493091a 0x1a042688389099e 0x265c4b08635012a))) (q (q (w 0x1e444d188a90096 0x1d9c358875d1012 0x2f5c70e8f50818f 0x2132111c30d1012) (w 0xc0418780a5062a 0x8e413b82230436 0x24f441087011806 0x18c40d085fd00d6)) (q (w 0xe24063889b061a 0x1a0434184cf09a2 0x268c4548aaf012a 0x26844a9899916ca) (w 0x20243c8899712c2 0x18d435887670eba 0x25c025848d091e 0x11e41db806a812b)))) (q (q (q (w 0x26fc1eb82d4814b 0x26e4302829c818f 0x37ec5b0421b938e 0x9d41c98395018a) (w 0x1bc10d808f018e 0x2142498ac900d6 0x258416880a503fa 0x2541a78635132e)) (q (w 0x12c245848f012e 0x1d743c889a3155e 0x1ae40487670d62 0x8f41db826d0555) (w 0x22a404a834f00d6 0x1d7440487911346 0x1a02035c7670d62 0x11fc317806f899e))) (q (q (w 0x1a459a8e7b038e 0x25fc1078221060e 0x1c0405e891d1136 0x26645b288b31806) (w 0x12c24689a112a6 0x11dc1688bd7207a 0x10340fb89a3155e 0x1e444cb896100d6)) (q (w 0x1d9c31a875d1012 0x103463c819d0d62 0x902034c6b100d6 0x18bc4d681c70fc6) (w 0x1a0c26784d105fa 0xb440348d1710f6 0x25844d0895308ee 0x40f40258635132e))))) (q (q (q (q (w 0x1d743c889a3155e 0x20240fb87670d62 0x1862034c06b081a 0x133c199862f0fc6) (w 0x254c68b887b0d06 0x2abc81e804b1342 0x11ac03581f71346 0xd5c1a788271296)) (q (w 0x1e444cb896100d2 0x1ac43b3875d1012 0x3240cb40858c6a 0x133c34082870182) (w 0xcc421286190c5e 0x8e417c8277103a 0x221459a87011806 0x26844a9899916ca))) (q (q (w 0x209c4a5840d091a 0x2abc81e808506fe 0x213403581f71346 0xd3c1ab8831113a) (w 0x2584025849300d2 0x1d744048791132e 0x21631a86b10ece 0x18d40d082fd00dd)) (q (w 0x26844a9899712c2 0x1ac43ae88090f22 0xa1c48e406f8ece 0x65c44d80bf0182) (w 0x8e417c8277206e 0x24744bf847e812b 0x1a0404a8c030e02 0x6fc31784cf1a2e)))) (q (q (q (w 0x21446b82f7038e 0x258431a846b00de 0x26645b28885132e 0x124c24689a112a6) (w 0x268c557903d0096 0x1d9c358875d0f22 0x1ac206880903ee 0x9ca037c069069e)) (q (w 0x7d4391821903b2 0x21648e889b12fe 0x8e404a8169206d 0x345c04287011806) (w 0x22144cb89610c6a 0x7dc81e849316ca 0xee41d683a7081a 0x2abc035806f0bf6))) (q (q (w 0x1234034834f1346 0x1ac43c889990096 0x2163ae88090ece 0x256380819d1805) (w 0x133c317861706ca 0x254c4cc8b65010a 0x7dc025848d1342 0x1bc2fd8069069e)) (q (w 0x1e444d18aaf00d6 0x1d9c358875d1012 0x3bc17f8c02810b 0x217c13b80050472) (w 0x25448e890b1136 0x1a0c267862f0382 0x258431a80850d02 0x26645b28885132e))))))) (q (q (q (q (q (q (w 0x123424789a112a6 0x7dc81e804b0926 0xeb4034834f081a 0x1ac03785fb0772) (w 0x20243c889a3155e 0x163b386b10eba 0x254c00285f10829 0x1d7440487911342)) (q (w 0x1ac0fb87670d62 0x1c0411c8c02800b 0x17c42678b3503ea 0x26645b2862d0c5e) (w 0x227424689a112a6 0x1e444cb89611062 0x18d435887670eba 0x1a0c38d8618810b))) (q (q (w 0x300c11c827710f6 0x209c4a58b350e02 0x1ac43b38831113a 0x133c16140958c6a) (w 0x21404a84f90342 0x1bc2fd83ad000a 0x40f4034834f06ae 0x12c246806b03ee)) (q (w 0x25845578b6512a6 0x265c4d189991342 0x1d7435888090f22 0x2ec2b540058ece) (w 0x2dc2025c3c5087a 0x1a62438489089a 0x1d6c30485651f55 0x112c06880af0522)))) (q (q (q (w 0x117c57c800f1752 0x2dfc5f185251d4a 0x1a40ee81a90f76 0x1ae1bd8255101a) (w 0x2ea42258291015d 0x1eec5bf8ea506c6 0xdf2034c80d00d2 0x1a6034864700d6)) (q (w 0x3c9c11f8dfb19d1 0x47c49a88391152 0x46c13783991ec2 0xf8a035c6a90c26) (w 0x37b418f406f8eea 0x1dcc25e892b12c2 0x33a455a8e8e810b 0x169204ac771086e))) (q (q (w 0x90c16440978dda 0x37c08c8893046e 0x348c45f88c301ce 0x9c2052c04917da) (w 0x2f7461a82c91dde 0x1dc435a88bf11fe 0x23ec6ce40af891e 0x3004433863d04d2)) (q (w 0x7442640bd824a 0x125c29940bf9e52 0x10bc5f940c18c56 0x105c67840c586de) (w 0x326324800e818f 0x292a06fc7031211 0x46c0a540e781b2 0xf3c5dc8afc81df))))) (q (q (q (q (w 0x47e0728a7513d2 0x2832092c01b1b11 0x16da0a5c11b1d26 0x190437685bf0b86) (w 0x6dc0e441698ab6 0x185c21b8dcd0da2 0x10720cbcb111592 0x2ab20cec6470f76)) (q (w 0x9640cf41a1856a 0x15242a68b05098e 0x6a611e8248833f 0x6de13085e11851) (w 0x18d462e808512b1 0xa147d98af8837f 0xb1406441af835e 0xef405d82e104b6))) (q (q (w 0x1f0467e8c37106a 0xef469a40c9887a 0x5960b282468383 0x4ca05dc4530175) (w 0x1ffa099cb1915f2 0xffc1f38bff0216 0x25c4304410b8802 0x148c2598715062e)) (q (w 0x18220c6cf4f031a 0x100a0e4c7d71e76 0x325a0eccb090dd2 0x50400a8dbb0656) (w 0x38520a0c8a90286 0x1e5a0a1c1750be6 0x1dac08d83990e6e 0x25844cb8969118e)))) (q (q (q (w 0x209c00a8b7c83eb 0x83e47b88fd1032 0x265c4b0852714e9 0x2f8c2ff82d88437) (w 0x8865238a7903ba 0x1e6452f88091006 0x1dac10d872708b6 0x1e5a10dc6ad0762)) (q (w 0x20cc4b0899f15d6 0x1ab41d8876b1142 0x8e63938a628447 0x2b4a120c0871b5d) (w 0x46c0fa8adb15d6 0x9bc35683b10ed6 0x50415f824083eb 0x50619581171072))) (q (q (w 0x504777848b0cdd 0x13bc1b582330cb2 0xcac10784bf0092 0x45c319863d0286) (w 0x2b6c10f86871b32 0x258441c88b51e9a 0x265c4d189a11592 0x9bc35683b10ed6)) (q (w 0x273c0fa82230436 0x9045548b7c8283 0x13bc195823306d6 0x83e08b826f02ea) (w 0x29b452c81a1094d 0x231c6128399041e 0x200440489691072 0x8e43cc873715d6)))))) (q (q (q (q (q (w 0x7d411181410f2e 0xec43b589cf0436 0x292a0a0c26f0d5a 0x88452f41a180be) (w 0x1d7440488030342 0x1dac3cb87990ebe 0x6860a086ad0762 0x2b84103833d0119)) (q (w 0x7741e98487090a 0x3652046c7bb101a 0x19e32a80670466 0x292c10d805f0281) (w 0x26c195824083eb 0xec12542078556 0x18ba0afc15f0906 0x1c14036420f89e6))) (q (q (w 0x18ac28a811080db 0x119c03684f50c32 0xb6c02684d5041e 0x22b44bc883d108a) (w 0x21440438837128e 0x83c16784be80db 0x7fc023c09d008e 0xacc2f982af00da)) (q (w 0x1e1a036c80906a6 0x13546e24047808e 0x83c19784bf0002 0x251c433889911fa) (w 0x11c4288087104e 0x225c122404784de 0x11b418682ab0be6 0x1084212826f008e)))) (q (q (q (w 0x88c0a0813f00da 0x254c4d188b3155e 0x1dac34385271342 0x1d241378adb0386) (w 0x202410f863b0c7a 0x7d42108419084a 0xec435689611b32 0x11e0d089971592)) (q (w 0xabc40e80991061 0x20dc015406d8be6 0x162c036835908da 0x10840238157023a) (w 0x70c31e81f51012 0x2b6c10f86871b32 0x24ac4b088b512a6 0x6844cb89a11592))) (q (q (w 0x1ab41d8876b0446 0xb643ec402b84de 0x10645e840478052 0x9bc5ee8a8280db) (w 0x2661d889971592 0x7c431685ed03b9 0x20343fd860b139e 0x26844a9802b0e32)) (q (w 0x265c5648c25082e 0x26604c836f0762 0x1eec5228d8b07d1 0x2644e1806d0236) (w 0x2f740d3802b0e32 0x105c3b5826f0732 0xec44cb8ac9184a 0x282c6dd409986de))))) (q (q (q (q (w 0x69c6c5409d8086 0x9bc4cb8ac917ba 0x341fc41118762 0x1b9c29981710092) (w 0x244c43c84f90f6e 0x20dc42680f71176 0x18bc284809d010e 0x9bc21688a906de)) (q (w 0xab445d8040801b 0x51c043884d055e 0x1fec305800d03f6 0xac38c8f4d0222) (w 0x254c4d188a91192 0x2f7461a81a71342 0x309421684170732 0x265c1b783b11592))) (q (q (w 0x2643b586ad04de 0x2b245ee8a83139e 0x3613783b1132e 0x105c4d188a900cd) (w 0x3094036800d0d5a 0xec44cb8ac906de 0x2d1c543404184de 0xe0c0ef82331d66)) (q (w 0x36c00a826b02be 0x26844a989a31152 0xe640878c25082e 0x265c1d8836f1592) (w 0xf4c3b586ad04de 0x186400e4015801a 0x219c4328851128a 0x25246b285670112)))) (q (q (q (w 0xf4c4be8a17002a 0x2aac356875f0bee 0x30d44d089531332 0x4fc216876b0732) (w 0xdbc612806d001a 0x2b245ee804113da 0x5613783b1132e 0xdbc612807100d9)) (q (w 0x9bc5648bdd14ce 0x344cb83b1002a 0x309420b808c802b 0x265c1b783b11592) (w 0x69c5258015001a 0x1e644cb83b11592 0x1f5200ac3b10d5a 0x2d7a00ec4b51762))) (q (q (w 0x7c69040418052 0x298a033ca81139e 0x1efc7de406d84f6 0x296422c8a6c810f) (w 0x17dc0c88ba70113 0x1a8401f876101ca 0x4fc5da89e900ce 0x28a2046c78f00da)) (q (w 0x5145688a6d045e 0x64452c86cf08b2 0xfc04689291072 0x2ed44f480670d42) (w 0x19e3c7806d027e 0x940338c6b14e9 0x2e4c48f8f0680cf 0x123c31a86ff010a))))))))) (q (q (q (q (q (q (q (w 0x29d429d81bf0ec2 0x1a8c5318a5914da 0x1a4c5aa8c4d0996 0x344c14487bb044a) (w 0x1de403e803f0526 0x1e3c0738369139e 0x295a01fc0671496 0x273c00f8a630212)) (q (w 0x2392033ca4b1336 0x29d423a875d0362 0x19c50b82a9080e 0x20243b58a3b0832) (w 0x298c0fe803f1502 0x266c4e78a4b003e 0x2a7c05b8cc480cf 0x181403387c115ba))) (q (q (w 0x273c00f8a630212 0xefc5148a4b1336 0x3bd400e4067874e 0xf44033406d810e) (w 0x2165868a6280cf 0x292a033c55700ce 0x19c531801f0ec6 0x2afa033c99b139e)) (q (w 0x23653a859b0eba 0xe543f380a10f31 0x23945648b11160e 0x6c7b28a6d11c2) (w 0x19c4f483ad06de 0xfc54087651012 0x279204cc41f0f6a 0x8c44e7878b0772)))) (q (q (q (w 0x2be4081827d0c8a 0x26451483bf0a42 0x28ec03389e91506 0xfc5408a4b04ae) (w 0x1e143dd81ae8133 0x186c0b388de813b 0x29b4398801707ea 0x10243bb81d70f32)) (q (w 0x10641b7825703ee 0x239458388e11192 0x2a0440483ad1eca 0x27a404e8a29007e) (w 0xf5c032409d80ce 0x28ec04c809d139e 0x2c2032ca4b04ae 0x252400786a304fa))) (q (q (w 0xa1404780ff01b6 0x7dc20481cf1452 0x1bc403389e90bee 0xfc540801f139e) (w 0x24a41a581628133 0x3c43e80551876 0xa1404780ff01b6 0x2641d68a290f0a)) (q (w 0x273c54183d70de2 0x298c00f85f709c2 0x28ec204825700ca 0x7dc01f8a811012) (w 0x156525806713d2 0x292c531801f0049 0x23e1df8b0c80cb 0x19404781731451))))) (q (q (q (q (w 0xfc540880900aa 0xa5202aca4b00ce 0xf147e0859b00b2 0x27a4205856080b3) (w 0x31ac02a406580ce 0x1b541048e0c811f 0x19c02a8a290252 0x200c30987ac8133)) (q (w 0x3341ce85f703e2 0x318c53683c5106a 0x273c1e2806713d2 0x1ed401f8a810252) (w 0x28ec02a8ab71506 0x15451481291c1a 0x382204ec06714c6 0x1a1419b862d0e36))) (q (q (w 0x258455589530d06 0x99c4cb89991342 0x17dc0f888030f22 0x1d7c5418c370466) (w 0x15409489cf01ca 0xfc540806713d2 0x27413281870c6a 0x28a4047805914ea)) (q (w 0xfc5408a6300aa 0x2a0404c87670132 0x8440e44059807e 0x20346358be31706) (w 0x19c1e887dd18b6 0x1a740e4408f80aa 0x177a04cc80d0fae 0x13c544409d8692)))) (q (q (q (w 0x167441c8aab12a6 0xf644d189991342 0x3941d981f1094a 0x17dc3b5875f0526) (w 0x2a04401806713d2 0xc012804f807e 0x298c0478a83085e 0x28ec02c803f1502)) (q (w 0xc6419b83f6811f 0x2c4455580c50372 0x265c4cc860f1192 0x7c425283d91682) (w 0x1d7c4cd89cf01ca 0x17dc047836f0ed6 0x1ed4531806713d2 0xfc54080031006))) (q (q (w 0xe02c8a3b085e 0x1541e880651475 0x29d40228a5880cb 0x18dc30e80e50766) (w 0x20344cd8069139e 0x1dac03389e918b6 0x2a0c1e8803f1502 0x23c02c8a630006)) (q (w 0x152001c06500aa 0x212001c0030eda 0x110c5f14045803e 0x161c02740559496) (w 0x33c06881d909fe 0xdec02a8a9f1506 0x2c34531837d18d6 0x114525804b1452)))))) (q (q (q (q (q (w 0x12e00187c1007e 0x13e02583d11495 0x1c3402cc40d0119 0x34c3ea8aad142e) (w 0x1d9c03389e914ee 0xc01f8a810f82 0x28a4212881300cb 0x7bc4028a63077e)) (q (w 0x2a040278463003e 0xe9c03389e9007e 0xa027c7dd0096 0x2ab202aca8300aa) (w 0x29dc3ea8065018e 0x2a0400188090f82 0x1ba45844065807e 0x42c5ff85491696))) (q (q (w 0x1a63e083ff07ce 0x1c5c61680db1305 0x14a452c40858b36 0x95c1c086cd01b6) (w 0x19c4f481ef074e 0x1d44404801f14c6 0x2a0c3c18a6d0236 0x13c02a83bf1452)) (q (w 0x23e025803f1502 0x166c04284df1859 0x1e0c536811b011e 0xe9c67880690ea6) (w 0x298c03389e903de 0x12c1df8a29003e 0xc02a8a831012 0x1a601f8a81009e)))) (q (q (q (w 0x29b44a9834f0145 0x31e43c189a10e06 0x166c584876f111a 0x2a7c12b854d14ea) (w 0x2be420683810466 0xb8c11686fb142e 0x3dec2f68aad0db2 0x1f043b383ff00d2)) (q (w 0x19401f8a811012 0x27a40f7801f14c6 0x2a0c001805500ce 0x1a602583a7009e) (w 0xe0450b825700b1 0x1d9c03389e914ae 0x48202cc03f1502 0x285c003835f0dfe))) (q (q (w 0x29d4046875d081a 0x28a43e087670526 0x1943f987f1077e 0x2be410c8bd30122) (w 0x2024034841700b2 0x19c4f481ef1506 0x7c531804b074e 0x2a04027800300aa)) (q (w 0x15cc0234007807e 0x1c3278fb30a96 0x105c3f8805915f2 0x298c404806500d2) (w 0x2a0c02a801f03de 0x1f0402583a7009e 0x19c4f4803f1502 0x2a0a003c0250006))))) (q (q (q (q (w 0x105c3ae839f04a6 0x33c416c81d5030a 0x2ab42ff8a17026e 0x27a453b80d30faa) (w 0xee43e0800700ce 0x266c4e7801f14c6 0x96001803f1502 0x95c33685750701)) (q (w 0x2aa47184047833a 0x15242a68a6d153e 0x266c4e7806713d2 0x2be43628f7a8097) (w 0x12c361868b155a 0x29d43b789a31072 0x204c323807b008e 0xee423187c1000e))) (q (q (w 0x1dac001801f14c6 0x273c02283bf1452 0x9401f8a811336 0x1161e8837c804b) (w 0x29b40ca86410d85 0x2a7c00d80cf01a2 0x2e0c1bd804500aa 0x1f0401f8a8107a2)) (q (w 0x94525856b1452 0x2062001c003000e 0x52c47b80ef007a 0x33341b883730982) (w 0x265c495811b0626 0xe4a003c9a31072 0x967938ab5012a 0x20c201fc32d11cd)))) (q (q (q (w 0xd541a6881d026a 0x5d4686823b1ec2 0x9bc02484ef06d6 0x1f8c0e38438808b) (w 0xdbc34284bf126e 0x236c47b801f0e92 0xd5426d4047866a 0x11c1cc8117192e)) (q (w 0x3d3411d8819066a 0x12fa025c23504de 0x264c1c986850236 0x8d440c88f70096) (w 0x12e1378f4d0476 0x3d841cc8dfb008d 0x26c6e3803d015a 0x1d7c022804b055a))) (q (q (w 0x20e44b0892b0056 0x2b247a689a31152 0x9bc3568727132e 0xc2201ec3bb0ed6) (w 0x371c1a6826d05a2 0x15a4053404592c2 0x140c3df85530abe 0x36fc1b3831d00ea)) (q (w 0x175c66b82ed14b2 0x2d94245848f092a 0xe8c1d086c31556 0x2664629882d13d2) (w 0x2e406680d1132e 0x1c9c53a8a3b137a 0x7040648b9900ba 0xeec3af82ef0196))))))) (q (q (q (q (q (q (w 0x8cc2fa80031402 0x20d406d8c370066 0xef47e38a830eca 0x802023c01f1496) (w 0xc007826301a2 0x20043ea404b8066 0x1cb437b87e70dda 0x296426285bf0e32)) (q (w 0x2c445558b651a16 0xc50089971332 0x341c393404f9506 0x111451d87b5009e) (w 0x5bc53a84fd082e 0x192412882270d82 0x2a0c3b280470096 0x3f1c2fa823301b6))) (q (q (w 0x4fc1de8c37106a 0x292c0018a010776 0x10c2784047803e 0x3ae40c0804e80ab) (w 0x105c1a48da30e8a 0x3cdc564801f1496 0x1c53686410b7e 0x29d46858a5900e6)) (q (w 0x24ac4cc8aab16ca 0x268c4548055132e 0x11c514876b0e4e 0xc50083bb1a0e) (w 0x2bb46b28b34809f 0x13c6058a3b186a 0x3744416849500aa 0x285c11982270452)))) (q (q (q (w 0x1d7c3248b9906f6 0x268c45489971592 0x1c9c4cc8b651556 0xeec0238a290ed6) (w 0x28046838a6314ea 0x351a027c0db0006 0x2e455a82071c96 0xcc131800f05de)) (q (w 0x2b2400f875f0466 0x3cdc55588a9132e 0x7b40f08a751332 0x341c39389a31072) (w 0x280406d83bb0ed6 0x26f44f4837b0006 0x298c0238a29009e 0x4c536404f86fa))) (q (q (w 0x280432386411506 0x12c1be40138006 0x268a02ccec104ba 0x3a043928cff0756) (w 0xd40db866f14b2 0x1641bd40118022 0x28a43af804f0026 0x3a01aca63008e)) (q (w 0x1d6c4f480d10022 0x28041dd80db137a 0x14b4327876b0006 0x153c53640118052) (w 0x19bc2b382d909c6 0x122c49588391556 0xbac4cb89a31332 0x28041dd875f0e4e))))) (q (q (q (q (w 0x14e4327876b0006 0x179c1528956809f 0x5c0168fbd0c02 0x34ec02786a30196) (w 0xe0406d80110eb6 0xd409f80031402 0x28a400980290a5a 0x1d7c00f8a4b008e)) (q (w 0x4943ea401194c6 0x3eec2a98a6d1696 0xa4009801115fa 0x7c525875f0a5a) (w 0x4653180471452 0xdd455a8dad0049 0x17b40f48f350ace 0x1f543ec8a831002))) (q (q (w 0x292c0018a0117c6 0x22a441c8ac9003e 0xffc5fe82e48027 0x203424087d10106) (w 0x5e0018a011002 0x2a0c1ff8acd1475 0x105c00b845f183a 0x153c77a80551b46)) (q (w 0x2964003807314da 0x4c37f896d1d72 0x4fc3af875b0a72 0x24ac564801f1496) (w 0x2aac4d188a9132e 0x254c53a89991e6e 0x4468387271342 0x298c0238a290ed6)))) (q (q (q (w 0x8cc0018a010776 0x3744563404f806a 0xfac6d1832b0482 0x1d2c29f81e906ea) (w 0x4c54188010bda 0x1bfc5f187d50fb2 0x195c329848f092a 0x22a4564801f1496)) (q (w 0x280479b8b651556 0x25b400340598006 0x4c32086ff14da 0x1643198747009e) (w 0x268c4cb875f0466 0x29d44cc8f371556 0x341c39389a112a6 0x11c514876b0022))) (q (q (w 0xc50083bb14c6 0x13e55485668027 0x1d7c55587d70bda 0x28041dd87271332) (w 0x11c514876b0006 0x19423e801680cb 0x1c0398a6d0c82 0x1644b6863314b2)) (q (w 0x7c525813f0ebe 0x26644d18a75006a 0x26844a989971256 0x1dac0088d070e4e) (w 0xeec53180471452 0x1bfc00980031402 0x351c01f89e8800f 0x200424087d10106)))))) (q (q (q (q (q (w 0x292c09f80031402 0x27a200bca63003e 0x285c00b806d1a8e 0xd43af8007047a) (w 0x1c9c4cc8aab14ea 0x28a43b580111a0e 0x28041dd8a63008e 0x2df406040078006)) (q (w 0x2ac42d5860b01e2 0x29643658073021e 0x156477a8641122e 0x29b440e848f0aba) (w 0x14fc32986511ab2 0x14e43a587470a76 0x1e3c37f8c75000e 0x265c4958ac90ebe))) (q (q (w 0x2d9455589a31072 0x254c53a89991e6e 0x4468387271342 0x298c0238a290ed6) (w 0x1e0018a010776 0x182c35e85c71315 0x16411b8819017e 0x1e3c29c87430e8e)) (q (w 0x26844a98b11027e 0x94087812514da 0x1d7c3ec85ed1e6a 0x3cdc40081e91556) (w 0x2f8c5418a751332 0x265c56489a31072 0x1dac0088d070e4e 0x7c52580070faa)))) (q (q (q (w 0x298c1dd80471452 0x17b402780031402 0x1d7c00980070fb2 0x341c39389991556) (w 0x11c514876b0022 0xc50083bb14c6 0x1af433985be800f 0x130c1648a5900e6)) (q (w 0x3e2408788f714da 0x2fb402182650932 0xdbc5668bdd085e 0x1ebc3e08c5b1476) (w 0x1c3aa87570e9e 0x24ac5888f37116a 0x265c4cc89a11592 0x4453a8d070e4e))) (q (q (w 0x298c0238a290ed6 0x1e0018a010776 0x207441880f10959 0x27c02e8219008a) (w 0x36c3448033137a 0x30dc41a82d30466 0x3cdc5148dc9077a 0x28ec53a83df0c6a)) (q (w 0x1eec3e08c5b0052 0x1d7c3c7874f0f5e 0x2b2400f8a4b027e 0x22a441c89971622) (w 0x1ab439389991346 0xeec53180070ece 0x3a82008c0031402 0xbcc25688551b8e))))) (q (q (q (w 0x17b41ba8d651292 0x14443ea87d91002 0x194c32b812f0dfe 0x3f1c11980db1506) (w 0x1d7c1de8c37106a 0x2c444b0801f1496 0x268c4548839132e 0x254c4cc8b651556)) (q (w 0x1d9c35687271342 0x18d40018a010776 0x11840f381428027 0x1c7c1c080db0376) (w 0x268c45488390d5a 0x20744b08d190056 0x265c564826f1e9a 0xc50083bb0ece))) (q (q (w 0x20c407281ec802f 0x1b461a8aed13d2 0x2a0c6c58be30e56 0x8cc11b881d002e) (w 0x9bc01e80591e9a 0x18d479b80131452 0x266400f8a4b0ebe 0x268c41c89971592)) (w 0x1ab439389a112a6 0xc50083bb0ece 0x27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,169),(2,4464575992129567334445),(3,116556353552409),(4,130306422603834),(5,1126019766160826531),(6,933452733525233558235944247337),(8,138002937356313),(9,9223917029041315160089),(10,4722911475053365747753),(12,6572193983395387471616379527102489),(13,69827109249079),(14,17181802653),(15,5704785945),(16,71637267518373420261245076),(19,8523522113),(20,2056421),(22,129757943210147),(24,125357748953229),(28,9150449851755561943188),(30,36573806455457924618985497),(32,17181745325),(37,9076572794121589268582),(40,77077470577602801947582566),(41,140750240571492),(42,732891937394493123879929847825),(43,905319193217540233),(45,792320313167218020417991319569),(46,90719508267052),(47,15369511065),(48,106113744969877),(49,36573806527533112722120745),(53,51510160994870136675005333311146237977),(54,17181155372),(55,20273079950280167335402156495959638057),(56,14295769241),(59,9224353924389289558162),(60,14227611673),(62,8523808833),(63,93696437038120666986373161),(64,9445602264933326971031),(67,17181663389),(68,1153058406153240648),(69,99135754586070623149162501),(73,16845021249),(75,74357682721464103521009766),(76,77078245480471534182301799),(77,49183890307792841106855719423296438289),(78,131407344558183),(82,1416236172095646256862959857910672948180754454),(87,311299758533934692180497970326900760072611285830877192),(89,9187442419644069290136),(90,621512397172270817904268820620),(93,1148520721666203751),(94,3991994021096221471630180167693417502059151364),(97,8707908163813104066771),(101,95115876835369),(105,1153058957856039085),(106,140204444393645),(107,14228324417),(108,17046634561),(111,274855635861108085992410431533),(113,9408681745840482754707),(115,17047224440),(116,59157542118927522824338441170095153157),(117,131407545884775),(118,15385129543612051922964),(120,17047683201),(122,13134568226422339960868),(128,8449581680390569140357),(130,21763063050494030152540164),(131,1067457577841885228),(138,26295833830209098598187012),(140,126034243319974084045209625),(143,828717312722018325),(146,1157531215227183159),(147,140200686051481),(149,9076766468696171503718),(150,2194621922560513512279578899348124061279452795959368556548),(151,13134545706773861965860),(152,12282175532),(153,959372835851411618),(156,4990037328446152376214733440073880),(157,41543121482021643209554618607109070994),(158,1153058958124687544),(168,7010586996361904955494),(170,1107991623957405862),(172,107598235323386772274356229),(174,68626385329631267509746500713727852599),(176,828746448438173737),(178,41377211371461959009165342808908931175),(180,614089897011357436695872323686),(181,52174774854100312709263165360219226116),(183,9076653869361651818659),(186,732891635790277062173288349721),(187,5172623581324857596449382238298269),(190,1148553160681996390),(196,77380440041898040515682406),(198,9187505485983583264924),(199,1153049613080993975),(201,1153058958393122860),(203,71952842778573357729943499074578079775),(204,864783497633407033),(205,1121526064956866662),(207,8449568168491437334660),(209,2596448046424512492314850085937193),(210,92363339210797),(212,2596448046424033039103468092366889),(213,137453719207980),(222,1026930674324283495),(228,1153058958191788188),(229,90719507546152),(230,120960709206169),(231,299607181579075815394786074656),(232,9224362947534483267686),(233,64684541936380672153419878),(238,17114562753),(241,96718788228419618752159773),(242,12987084340326578774045),(244,1072180900334952999337268076569),(249,32039855012065095822385156),(252,855784545655636070),(256,135255299866726),(257,95668317429913),(258,9445881489759491457181),(264,130307430506668),(265,89464975092333711976595481),(266,14093889002891697938487),(267,96718751334933120869138457),(270,5213195836635615418790359745437798),(287,732891939054749630109824786437),(288,2361403943108284235792),(292,316949224416996220593685069860),(294,11074297900),(295,125907236135075),(303,8707894651364685750405),(316,74962108710751226557817000),(319,10872717331),(320,299617157098849209478378094628),(321,633902378359595186577863262401),(323,124825944829290444594233394),(325,100617059360870),(327,783718705347706983),(331,117110337716356),(332,999917329072070758),(333,3992255389855853776679693947777307056346963972),(337,792320315454636805206386778153),(339,140754267529434),(345,96718788228417968947961885),(346,17181794533),(347,1121531562514981033),(348,1130524467044884628),(349,100067035119783),(350,828762947690086502),(352,1126024166086713446),(357,7933059333877948137574),(358,107598678076772488548032553),(363,20273079950280167150804101473730109462),(367,1126024165750923366),(389,26297272775342533426520089),(392,1212453),(400,108312969625746),(401,1053962173867958469),(402,15369183365),(403,12987084348573386121248),(404,3300675003329830372354129167358101015073333264),(411,1531279404348055572),(412,13872528070707239002137),(413,732897075956465328004574511129),(415,1121523864859893944),(416,11611086981),(417,17114800348),(419,136903493427353),(429,63476924662657902754529180989125959727),(432,9445602261634725028000),(438,84627943571740694122012677),(443,1062975417483559014),(444,299617156656046271521081237529),(461,7896107283539995852903),(468,5050929126724487328157731868868760),(486,140200283398297),(492,316949223752836863949510254617),(494,13872496543862459277368),(495,93696436957031684169343001),(496,9445854497299926360217),(502,140754267357284),(503,15906218084),(504,1783495275789672464),(509,1121531561642565816),(531,11474127033020337782792),(533,1783460091014864912),(536,12953428121),(537,63476316190369793204402951771094458388),(541,56494542842843440487911710174056972292),(544,619041656651832484551779090604),(551,586814107392799275354656374804),(552,77380440041895838472151143),(557,13872496543862459138089),(558,125906430697621),(564,1153058410315030681),(573,1121531562515144857),(591,8449568162990792015974),(593,38690164671705201660174372),(595,1031445275377049801),(599,1053968221517553861),(610,118210990497894),(612,13423403111),(619,8154447287659701805158),(624,116556756066369),(637,490950639540117548),(645,1153058409173942374),(646,4990059617109146421714383445049446),(649,1117020814115668071),(651,1117020815994716263),(662,15369789542),(667,534855084482626399623435165798),(681,1126035161941237907),(685,15772442726),(694,12544330952411214749716),(695,1108007018932379750),(696,128108339978342),(702,106114483167365),(721,968375087236694169),(722,9076870068534930620518),(724,9076843043636752203878),(731,9076870068534930358374),(735,9076870065234516426854),(736,125906632155293),(738,14295605381),(746,5679683812952524318049365980815368),(750,9445881518899032973502),(753,107602773510669178124435557),(756,113643749955257345633607721),(757,136904835670118),(762,16577388646),(765,96718788228421268019716125),(786,1896085819988181048),(795,128108473950310),(796,16712130662),(799,104466155495577),(800,16577650790),(803,17114783846),(804,15235047526),(805,136904835899494),(806,140203773485158),(812,15906676780),(813,871606506445257733636612358161),(814,59488956659663842370159874275707002916),(815,5050896940586398461057778566004888),(822,1031432078150107238),(837,1148555358027145318),(838,1148547663123529830),(839,1071984266945257574),(840,616564265600477159501667254374),(842,1153058408100339814),(843,855784545454309478),(845,32039338390617948640468996),(847,1148547110884655206),(855,1062975420436652134),(860,15369281580),(863,1126025815018365030),(864,7896035226495378194534),(865,135255702519910),(867,609136625364764877852272533606),(873,1031433178601300070),(884,125359560679527),(887,84629271813875194875027476),(889,2596448045818167969569972865466397),(890,36573806527521016886173737),(901,20106967047813304827172369441201922084),(905,14228119617),(910,145692404957260),(914,15905620012),(915,13872496543862660702264),(916,130307833176221),(924,12885942392),(926,17181802725),(927,980545229902249597888614555689),(934,56495496140858448863725195176966258692),(960,69294061646992481159010215037780508676),(972,1693423836756508728),(1007,16711393433),(1034,51509349559822499632578216524083494916),(1036,216056316706820),(1038,218255339962372),(1043,224853215133712),(1050,12953510036),(1052,3547417),(1062,215507366297616),(1072,11074052140),(1080,1693419985244266537),(1081,3514649),(1083,96718788228421268221132829),(1087,1693423287000793144),(1094,38690090826179362685386788),(1105,2353026940205645760928668862193700),(1106,3449129),(1108,3547433),(1111,3416365),(1113,3547437),(1114,3514697),(1124,3383611),(1125,3416379),(1140,21270102396309607775916314000624058400),(1154,96718788228421268019716113),(1157,217710416576588),(1168,30528513220555479160430617),(1173,3383639),(1176,3800421132487614603289),(1188,36573843380488864300204052),(1193,3514721),(1194,17181671597),(1198,36573991003988744512839721),(1199,930969599633477189229926088745),(1200,3383655),(1207,986391133604241540),(1211,120409074008211),(1214,12349448345),(1217,1067470223769706644),(1220,14295572633),(1222,124826092412252981700476978),(1224,981896881705017517),(1234,1130524467246309524),(1236,16711688340),(1246,10872922261),(1248,126034354072506568654004260),(1257,15906586797),(1262,12349284396),(1279,120411020501140),(1284,129207985799332),(1292,6863013038268764102685),(1303,137453719101613),(1339,17181671611),(1352,12987084338677445558301),(1354,103374594950225399827062815),(1365,3416405),(1366,15705284821),(1367,3547457),(1369,3481957),(1370,16624242828372074685399044),(1375,21270102396309607775916315100404187168),(1377,1026915284316102803),(1380,3383607),(1384,140754200363191),(1388,71335257271255916770336908),(1401,742796666782169733297973993489),(1404,14295515285),(1405,14295531682),(1406,15369281682),(1407,12987084358468990853152),(1410,117112149655684),(1411,3449209),(1412,135255098540219),(1416,3383679),(1417,125906430623890),(1419,12987084340326579052573),(1420,14295695507),(1422,1121531562716471449),(1424,1148554809747972280),(1425,17181958380),(1428,1153038615077929004),(1430,140754267316397),(1431,8560320693827207323812),(1437,1153058408234655928),(1444,140754200232119),(1445,15906676954),(1448,136904768684225),(1449,13872496535616122003512),(1451,770206256258523282),(1455,140754267447469),(1458,3416421),(1466,9076626847212655263888),(1467,12819243169),(1472,13134626772667739963428),(1476,16712130759),(1477,316949223900316227203183804448),(1484,12349448355),(1485,11611168916),(1494,13872528070708044431415),(1496,2056396),(1499,12282306708),(1500,12349317267),(1504,13872496543863465844792),(1506,140752252780588),(1508,12752216218),(1509,12550619199),(1514,2596448046424512492315399908884512),(1521,17114693825),(1526,11437553315291949621270),(1527,10330469437794794242065),(1530,59153242260470949063039849106093047844),(1540,8560320698775009304709),(1543,120410819035284),(1544,1053959424484868244),(1551,1126006022265561242),(1553,732891636823294734149783724068),(1554,93695551328666912121307177),(1557,3088665),(1558,316949223900275679411294093332),(1561,9261256435132012273865),(1563,12953510052),(1573,84627500849882924891447316),(1574,1153058408234418329),(1577,126034354072502717410082821),(1581,2056318),(1583,2048704126141286925042070294044694),(1587,15369347220),(1594,107598678076773038303813667),(1595,1121531562716307640),(1596,36573843258876829008003101),(1603,6653175107998081659955539956252680),(1606,93694961032856553415655449),(1615,2596448042191390533248481524785184),(1620,12101532526851584761873),(1622,990910129817329812),(1632,38690090754112971480793144),(1637,583965419778733641545224454123686281289748),(1643,106115691372688),(1644,9076793500193768792262),(1649,117659958976631),(1656,130307900031163),(1657,129205368479917),(1662,1126004372998037667),(1665,1153058409375342775),(1667,125352446599209),(1673,17249017982),(1676,13208332683067693391913),(1678,16711622720),(1680,17249017920),(1686,1153042463771328556),(1691,16711606436),(1693,954852741670437013),(1696,14093889002891228201019),(1698,12544308434414017421332),(1708,881448370804924729788666847273),(1709,1720444882482896955),(1710,792320315454636805206386647065),(1714,1531287651087982612),(1725,15237582612070249488413),(1726,141303888740479),(1732,17248559230),(1733,17248010304),(1734,792320313167218022068265541673),(1736,792320313167218022068265410585),(1743,125909316288644),(1755,2531773935528590787552497903237215776657238207537581604880),(1758,9076798001593969721415),(1759,3726688208735562776580),(1768,107598678072269438676475945),(1776,314463067251288954506465132569),(1787,14295531673),(1789,216057726263300),(1792,84626873593025476553809925),(1793,140204444418241),(1798,7822288782596716560530),(1799,1153058408301600951),(1800,128654404575399),(1807,7859258841836089974932),(1811,16711606420),(1819,17181745372),(1822,1049464070926041191),(1826,17181663445),(1831,1026942225304035460),(1836,12349317273),(1838,792320313167227027617514594333),(1840,990910679707459780),(1844,609131789255712101706524459157),(1846,113643749955257345633689655),(1856,109959283810345),(1864,14646867932857311076356),(1867,10330847748410300375048),(1874,12953395363),(1881,2454463750953809414862041415729188),(1883,12987084358468923293725),(1884,36573991008492344140259364),(1886,777463219196379063835288641562),(1887,12953264275),(1888,15369437347),(1890,141303955857534),(1897,16712130686),(1912,12987084340325773451281),(1914,15906586668),(1915,105565330546713),(1918,140754267496621),(1919,8449581680390569533588),(1929,2924855),(1934,25993897577256564964868112),(1940,115457138711704186634616879),(1949,17181917389),(1950,17114800333),(1955,136354744041577),(1964,106115154288793),(1968,93695551328666912121233430),(1970,96718788228419618752356381),(1971,12282175636),(1975,338962116041915530417128072931203161063590),(1981,15839494331),(1983,12282208409),(1989,792320315233275876321805074477),(1994,12101960385858816737288),(2009,1126035162142490787),(2011,1026930674324283433),(2013,1126035161941205139),(2016,125357748330601),(2019,140200686059703),(2023,75566940555442764249710789),(2040,316949223900316228302896824349),(2048,13872528070710259392553),(2057,36573843258874629246492701),(2060,15369142418),(2067,837769594772398143),(2078,792320315233275868624284024861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf6451d85c113d1 0x2d7c4008125001a 0x292c09f803d142e 0x1d9c3568727003e) (w 0x29d40018a010776 0x5241b680bc801b 0x17dc1bc81f11292 0x2c444b088010866)) (q (w 0x1c9c4d18839132e 0x5e1dd87670d5a 0x25242a9878b14d9 0x3cec2f686090cc2) (w 0x28ec00b87d70faa 0x2e406789e9183e 0x3b0457e8a83137a 0x30dc41a8fc7023e))) (q (q (w 0x29d40068a29077a 0x1c35680110026 0x280400f83bb1496 0x31e2003ca630006) (w 0x27a40b089dd081a 0xedc3568f7f0782 0x273c53a805f1496 0x360018a01000e)) (q (w 0x1ca40d282b313d1 0x1cf453b82b50e4a 0x544d18a3b155e 0x1d9c3af88091782) (w 0xc50083b714ea 0x3c245824e8023 0x319c06d80f30ada 0x28040fb903d142e)))) (q (q (q (w 0xc9402f8a4b0006 0xe04119870a8027 0x27a42e080fb142e 0x292c1db87670026) (w 0x2abc00a8a3b00be 0x17a44cc8aab1346 0xc50086ad0ebe 0x3451480111002)) (q (w 0x298c53a805f1496 0x792006c007139e 0x1cfc0918413038a 0x37ec40e886311aa) (w 0x30947b0837106e6 0x1ba47dd800e8023 0x4420b83ff19fa 0xc5008a6d0f06))) (q (q (w 0x28ec50b83410126 0x15c2764011939e 0x393c281817f0a36 0xb8c16e800f12de) (w 0x41c1ff8cfd0fb2 0x298c04984171796 0x104c39f4013942e 0x162c40e8b1711aa)) (q (w 0x30947b0837106e6 0x440318a590026 0x12ec51d8a170682 0x273c68c80150dea) (w 0x25845648517000e 0x254c4d18aaf132e 0x26645b281591342 0x1d7c40087670f22))))) (q (q (q (q (w 0xedc3568a630c6a 0x118c40980031402 0x4e3c7800d0c9e 0x27a40b08a1918f1) (w 0x5e7bf83c10176 0xedc40980131452 0x1c4e7878f08c6 0x4e0018a010d5a)) (q (w 0x37446b283370e99 0x277406d80610bee 0x28047ac883513d2 0x4b2012c3d30006) (w 0x17dc6b28337032e 0x6a432e82ad0136 0x8cc4f480db059a 0xdec72c837d13ba))) (q (q (w 0x9451483b104de 0x4c5258d8b07a6 0x2aac5b2895302b2 0x26644d089611152) (w 0x20043c889971346 0x1c4e78a630ebe 0x1d9c0018a010d5a 0x132009c00d0c6a)) (q (w 0x26c2888d650e3a 0x36c0978b81055a 0xdf411e8dd1059a 0x9bc4e783d313ba) (w 0x56455589a31152 0xec43cb899916ca 0x1ab431a87670ebe 0x29b2015c0031402)))) (q (q (q (w 0x1e442d1899901da 0x18407885f7044e 0x20d409389e901b6 0xac5148f59186e) (w 0x273c3af878f07a6 0x1d9c0018a010d5a 0xedc35680168057 0x223200bc0031402)) (q (w 0x252437f80db0622 0x2f140088b230bda 0x5c51486f5002a 0x2abc5b2895302b2) (w 0x268c4cc89a11592 0x2d4c4048a83132e 0xac52584e1076e 0x1ab400389cf14c6))) (q (q (w 0x18d432780031402 0x1bca006c013001a 0xf044f48a2903ee 0x2bf41c0837b01f6) (w 0xc0d2880912ee 0x1445364011942e 0x2f547408a290ed2 0x1d7c0fb8c79039e)) (q (w 0x20240018a01076e 0x27a407d83808027 0x191c2a98afd0026 0x28ec27084071506) (w 0x1d7c2968b4b0022 0x24c0068007139e 0x285c00181a514c6 0x1c5c28e84ea8023)))))) (q (q (q (q (q (w 0x155428685b5098a 0x28ec58483811586 0x3dfc52c8a291f16 0x18cc245848f01f6) (w 0x3d44f482650076 0xacc15582b11ab2 0x191c55788a916ca 0x1e6454189a31332)) (q (w 0x341c2708211047a 0x20240d2801114ea 0x1d7c0018a01076e 0x298c0068007139e) (w 0x1da008ca170dfe 0xdec72c837d16ae 0x4e75f83d30f82 0x2d942b387471ab1))) (q (q (w 0x1eec0e440179556 0x2a0a015c80101e2 0x40045148765024e 0xd60018a010bd2) (w 0x1a6c514842b1d79 0x1d2424a8025103a 0x374407a80e901c2 0x5c5798c751ab2)) (q (w 0x23244598aab16ca 0xd44cb89a31332 0x17dc205802b0946 0x298c3af878f13d2) (w 0x17c53a823d1a0e 0xc5008007139e 0x8440098a3b1cb2 0x44525805f07a6)))) (q (q (q (w 0x1bfc00389cf142e 0x154c2f183808023 0x35144f4401381e6 0x1a2c06d80fb0a72) (w 0x5e02e800f0702 0x2aac5b280130682 0x1e6454189990c8e 0x292c1db880909c2)) (q (w 0xfbc4e987bf0862 0x1bfc00882ef0196 0x273c3af80031402 0x46531800d000e) (w 0xdbc20c865b1029 0x196c1c5809a8027 0x26343c089170a66 0x194c27d86df0dc2))) (q (q (w 0x7dc54886311b7e 0x4c51d80e313d2 0x33045fa8a950046 0x4ac536853b1292) (w 0x29d411989c114b2 0x2e40798c670702 0x2d944a98341002e 0x24ac55788a91556)) (q (w 0x26644d086471592 0x204c2f689971346 0x1f543ec87990ed6 0xf0404988091452) (w 0x10c44be8a4b074e 0xc50082ef0196 0x5da009c75f0f1e 0x2ad200bc7ff0b3e))))) (q (q (q (q (w 0x6b40f5802f04fe 0x105c1fe890508f2 0x1a8c0118eb3002e 0x1a7c2db85670ac6) (w 0xb9c15d85390406 0x193434686c305d2 0xe0428182330ab6 0x27a407d86010c0e)) (q (w 0x26645578aab0566 0xe143b58bad1346 0x202450083b70ebe 0x4c50b8003034a) (w 0x204c32387d90bda 0x1e3c23180930faa 0x5c1e68a28802f 0x118c04987d51026))) (q (q (w 0x12c1bd40178f1e 0x8e1e08f6702a2 0x1a3a012c76b0345 0x12c3f98c790d46) (w 0x3d9c01189e906f6 0x945148f7f0782 0x191c00b8a3b080e 0x20240d287d51026)) (q (w 0x28042318093076e 0x285c3af878f0006 0x86421d40178026 0x314c19b8d6513d2) (w 0x280406d80fb00c2 0x37441be8aab0006 0x3c401a899916ca 0xf4c5f18a751a0e)))) (q (q (q (w 0x285c00b8a4b00be 0xc50080110026 0x1c4e7875f0f1e 0x2962003ca63001a) (w 0x46c16b400d8bd6 0x38f42d98a6d0a76 0xc50083af14ea 0x11745dc8b128023)) (q (w 0x5e56c8a168027 0x285a011c2ef0e2d 0x1c3c50b4025862e 0xbe18d8a168057) (w 0x285a01ac2e3142d 0x33cc50b403b9736 0xfe4c88a16807b 0x3842021c955142d))) (q (q (w 0x33f450b404585de 0x12e6338a16808f 0x285a026c0d5142d 0x2cb450b404f81a6) (w 0xe601c8a1680a3 0x285a02bc2ef1585 0xbbc22040599dfa 0x18e5cc8a1680bb)) (q (w 0xea2032c361142d 0x2c50b406785de 0x1a62e28a168017 0x285a039c57d142d) (w 0x28bc50b407584be 0x1ee177821080ef 0x285a041c2ef0275 0x17402940418082))))))) (q (q (q (q (q (q (w 0x1f5471b80410c9e 0x9bc18540418052 0x1df45148a6d075e 0xc5008c771a06) (w 0xebc21383de80a7 0x197c52c8a290092 0x10451d80530d92 0x72407281f10bb6)) (q (w 0x142c71b8029139e 0x34740018a0100be 0x2a043ee80e7004e 0x1060c58557000e) (w 0xebc4908de10111 0x37a029c0031402 0xa1c1f980f5058e 0x1fbc4648d7b1566))) (q (q (w 0x158c4d7891f124a 0x1bc35a848f1382 0x1dc43da87610bee 0x102c11e842f06de) (w 0x72202ec6130a76 0xf843a787d500f6 0x2774536805d14b2 0x10bc02989cf189a)) (q (w 0x34740018a0106de 0x63451d8a75004e 0x1f74073818b0082 0x14e2ab80071502) (w 0x54c03084510579 0x1dfc41a8e0f0006 0x2964227801680bb 0x2a414785eb0d86)))) (q (q (q (w 0xe845bb8b75068a 0x33406880650746 0x1747068d3b00ce 0x20d43bf823301b6) (w 0x14c5148d031a6e 0x17dc0208a75031a 0x34740018a010316 0x2a043ee80e7004e)) (q (w 0x2d200bc557000e 0x12243ad80ab0f9e 0xe8c059820d0b32 0x8ac66b8445088e) (w 0x1dfc4de816f044e 0x20d47bf8e0f1a6e 0x2ba020cbb9003a 0x4640528113022e))) (q (q (w 0x37842f58a590092 0x28ec1b7842f0022 0x1d843ad8b090f5e 0xc50083af14ea) (w 0x34741bd822b07f6 0x2a043ee80e7004e 0x3dba008c557000e 0x1d5c2aa8597054e)) (q (w 0xdec113822b0022 0x29d411e80871772 0xc500806d0026 0x5c4f480411452) (w 0x1e9c3ee80e707f6 0x1c54080271a3a 0x26f44d440118aae 0x39c00b89e90022))))) (q (q (q (q (w 0x155c0038a810fba 0x1ac78982cc8023 0x443be863914da 0x1b40018a01075e) (w 0x29d43b0801d0dfe 0x10451487710026 0x9c68e801713d2 0x1c54087dd01ce)) (q (w 0x39644e740118aae 0x348400b89e90022 0x1c54080271a3a 0x3ac3fa40118aae) (w 0x1ec2ec85dd0a16 0xd0c79e87d50c12 0x1c54083db002f 0xf6c3ef89dd0aae))) (q (q (w 0x3b4c6898c5b1506 0x155c0038a810022 0x264490800c803b 0x2f8c036872513d2) (w 0x3f1c51483af1642 0x2a0400f8d1d1496 0xc5008557000e 0x228c2ca817c801b)) (q (w 0x1d8411e82830fea 0x1ca453a834b0dda 0x5c0098205010e 0x1bfc51483af001a) (w 0x2f8c7018fc703ba 0x273c00f8a4b1a3a 0x316c6898ed3003a 0xc50080111506)))) (q (q (q (w 0x362ab80071502 0x162008c24d0641 0x218458240138f7a 0x2c1200bc03b0702) (w 0x2e3ab80690016 0x763c7804d01b1 0x20440098aad0085 0x160a00ec01d1496)) (q (w 0x345314027802e 0x19ba00ec01d0083 0x2802026c6b90cb2 0x380408a40538006) (w 0xa6c137823e80b3 0x12a02ec6b30776 0x1524165404b81f2 0x2e2a5800a80c3))) (q (q (w 0x2be2032c6b10f21 0xe41f2806780c6 0x1afc604819e8073 0x1ae36986370a5a) (w 0x3bfa036c0fd13d1 0x27a2037c5490b5a 0xd4c52540858212 0x28a40928a6c810f)) (q (w 0x1a9435689fc8113 0x152c3df82de811b 0x24630089e8811f 0x18a049c2bb0df9) (w 0x6d44f4409587a6 0x26e00b857e8133 0x8cc1508e970701 0x55404083a0813f)))))) (q (q (q (q (q (w 0x180c03b4081877a 0xd4420d847080ef 0x28e402807c8143 0x2a02052c3b700a5) (w 0xc7a340a7803a 0x2ae5c481888153 0x3572056c0a30545 0xeec19d40af8146)) (q (w 0x2ce3b382488163 0x116a05ac0030735 0x1d7403240b78776 0x2e63ce821c80cb) (w 0x5a205dc75d0501 0x10d41ad40bd8e1a 0xe600e8038817f 0x5aa060c6b70651))) (q (q (w 0xa7c04f40c58816 0x31e3e38a82813f 0x2a0a064c7851505 0x1f0c54140cb8f06) (w 0x33e3238a82819b 0x2a0a068c4531505 0x1fc454140d38892 0x3662258a8281ab)) (q (w 0x2a0a06fc44d1505 0x1fdc54140e18c9a 0x3963fc8a8281c7 0x1cb2073c7f51505) (w 0x1f7431040e98fba 0x3b60bc89e881d7 0x27a2077c17b13d1 0x18144f440f18c0e)))) (q (q (q (w 0x3de10589e881e7 0x43207dc1b313d1 0x62c30440fd8316 0x39c04e80e481ff) (w 0xf0c3bf8164813b 0x3aa072ce271a6e 0x4262d3810783b6 0x4e2085c1931a59)) (q (w 0x4363be85af1692 0x14dc0ed89ff01d5 0x3ae2a480610532 0x18e432580970335) (w 0x3c607887da812f 0x41e03081070531 0x3f2088c6490eb5 0xdec1be80570066))) (q (q (w 0x15e2d680ea8067 0x270c4df83ad13a1 0xc404c40eb9dee 0x2140f786ee81fb) (w 0x122c059411581b6 0x195c36e87088167 0x2ca00cc01901ea 0x2ce1c085810466)) (q (w 0x4660158d7d0fa9 0x26c30185030f7a 0x27fc03e878f08c6 0x26e38985bb0206) (w 0x1cdc3ae8c2513f9 0x10344708abf1592 0x3cc04681f70bf6 0x6c53681cd020e))))) (q (q (q (q (w 0x27fc03e87650146 0x26c38985bb0206 0x35f453b408d884a 0x2b40798a1b023b) (w 0x1e4c4d18aaf0566 0x28941a9875d0d66 0x28c2318f6713e2 0x40c03e87650f1e)) (q (w 0x236046809b0e26 0x2f1204dc75d12bd 0x1e2c66585ed1afa 0x1e3c05184630072) (w 0x15244e781fd00fa 0x3c740008104815b 0xd5c1a78429084a 0x52405682b30bf6))) (q (q (w 0x2cc06d8085029e 0x133405185ad0a92 0x20e455789a103fa 0x1f43ae887f1346) (w 0x2343898a6d139e 0x135c083400194ea 0xe2056c5ad03a2 0x40f42ad800b05be)) (q (w 0x180c2ff80f30a06 0x2e051807d08c6 0x2c059cd7d0fad 0x405689fb146a) (w 0x7f4389878f08c6 0x1d7443f89a3155e 0x2344e7807d14ea 0x2bc07980b28003)))) (q (q (q (w 0x1c4c3c784630002 0x1d7443f89a3155e 0x2344e7807d14ea 0x28d405780848003) (w 0xc8c3018c330b06 0x1f043de87bf0a06 0x2abc38980010eae 0x29d43ae887f1346)) (q (w 0x604689cf00fa 0x5245f7821900b1 0x27cc06d8af9010a 0x1ebc3e082b91e52) (w 0x2cc03e87650146 0x184c6ad8aff0bda 0x2c4441c89530002 0x7f44cb89a31342))) (q (q (w 0x1e3c051846310fe 0x1d7404689cf0e26 0x14a000c07d14ea 0xdf2005c1ef207a) (w 0x2146564059810a 0xc000408d81e6 0x118c08e90268003 0x2b6079807d0f1e)) (q (w 0x1d4c2a480830749 0x8a46788021008a 0xffc7bd80ed004a 0x3d9c07987c11792) (w 0x2b451d80850702 0x9620f84170e26 0x7e41f882691039 0x9941ac80dd021e)))))))) (q (q (q (q (q (q (q (w 0x84c05886ef029a 0x273c0f780491c02 0x1f41c08f670466 0x4544e74083882e) (w 0x20c056c07d0206 0x26c4d188391152 0x28c51889f3146e 0x107c389807d0eca)) (q (w 0x25bc2814083804a 0x218401e8077015f 0x1f041ff82291792 0x28c557800a81db) (w 0xce44fe400b80fa 0x28c00589a307ba 0x3b452c807d0eca 0x18fc4e787130702))) (q (q (w 0x2e01284170106 0x1a5a076cfb7193d 0x1ac40028c2d021e 0x103407689f713fa) (w 0x2c06d8af9008e 0x1f0431f89cf03de 0x1c4c051807d0106 0x2ba002c025082e)) (q (w 0x40f44308077006a 0x2b41c0822903ee 0x26c4d18aaf1072 0x28943e08bc907fe) (w 0x1450f89f1204e 0x105c2128003004a 0x1c4c03e87650146 0x46428140058002)))) (q (q (q (w 0x1f43c78af9181e 0x1f0403b8001096e 0x2e231871300d2 0x268c52c88390159) (w 0x28c005803b0f32 0x1f40008fb70e26 0x397431288e48017 0x1f40518fb70016)) (q (w 0x1e62005c0050002 0x14a012c0a31f82 0x3fc4594400b8016 0x28c2318fc11afa) (w 0xd603e878f0e26 0x2394583802500f9 0x2c05180350bf6 0x10a005c0050002))) (q (q (w 0x118c10b84071afa 0x1c4c079807d0f1e 0x1d5401087d8804b 0x2edc2a48a2502ba) (w 0x6f44fe8a690c82 0x1e6443880650d46 0x23945888b071a82 0x1f43b280a311c2)) (q (w 0x56c1c140218e26 0xc425b8099006e 0x2142c1857f1306 0xd43ab80b2806b) (w 0x3cc03e878f08c6 0x56c07e40358e26 0x1d5c4d2837d0b06 0x944e780350fb2))))) (q (q (q (q (w 0x2140798a3b0042 0x7344e740218e26 0x2abc6a0802514a6 0x1e544cb89a31622) (w 0x8452a8a310eba 0x3cc03e87650146 0x1e3c231811d0e26 0x2c38980f300fa)) (q (w 0x1f40528001000a 0xc0c17d88e88003 0x1a9431a80bb0ca2 0x122c0a4810f00c2) (w 0x16b46568e6101b6 0x1b44ff81aa800b 0x33404985be8017 0x8a010c0cf01c2))) (q (q (w 0x344c54040238dda 0x3040458ab4804b 0x45c08d83b3055a 0x1e6201ac0490226) (w 0x38a01bce011856 0x3bc07d4043882e 0xcc2bb83fa80c3 0x1f543ed874f1352)) (q (w 0x7640883d5003a 0x202019c07b01fd 0x902032c0d30192 0x20655a82af017e) (w 0xf2041ce4507d9 0x344023403d81a2 0x1d643638380808f 0x1b5c26380310b06)))) (q (q (q (w 0x28a46468a6c8117 0x2a63c780a88127 0x8e3ea8f3b0045 0x1d6a056c0c707fd) (w 0x2be3198635019e 0x1acc02480350299 0x1d1c0b68db6806b 0x31d432988190e76)) (q (w 0x265c3ae84a31d72 0x78c426899916ca 0x268c55784091b1a 0x84a059c6b30f32) (w 0xc9a05dc0490baa 0x2cc05d80190bf2 0x7f401b875d003e 0x2d944d188a91072))) (q (q (w 0x1e644d089531332 0x6640486b3076a 0x1f543eb80911de9 0x155c00380a6806f) (w 0x4403085028123 0x1f641c0802b005e 0x1dc0798085004e 0x35432e856e8023)) (q (w 0x387c2c0803f14b2 0x195c2458c0f004e 0x13c6fb80af0466 0x22a45b28f651476) (w 0x268c4cc8961155e 0x5c5148e6d132e 0x444e781031ece 0x1d7440486b300ee)))))) (q (q (q (q (q (w 0x24453180a7014a 0xae5258c5b14ea 0xbe3eb80f30081 0x26201fcc5b004a) (w 0x16142dd815b0116 0x2d9402c80f50916 0x22343c980cf1332 0x7347b386ff19c6)) (q (w 0x3cc04289cf0fb2 0x1d7440486b3000e 0x316c01f878f014a 0x29d4015823d1496) (w 0x1f5401987d6809f 0x3b4c23440339e76 0x944e780411502 0x294359901280c3))) (q (q (w 0x292c015804f00c2 0x1140e9402b94ea 0x34467880ad1792 0xb042b880aa808b) (w 0x317c08d8a6d021a 0x4fc53a869514b2 0x8c0218470809f 0x13c61188a511ca)) (q (w 0x8f41a983b503fa 0x29d462d802500a2 0xf0c09e40439da6 0x940218a291692) (w 0x1442068a8118b6 0x7c5318025007e 0xfe0158c5b1496 0x27c479897b0031)))) (q (q (q (w 0x31e402d8827082e 0x10240508d9110ee 0x1e644d18839155e 0x660fe86b31012) (w 0x3c28181831791 0x1a401e804701a2 0x1dc06480191476 0x7c53180390022)) (q (w 0x66462d8a751496 0x46015813f007e 0x1402c804507c9 0x257452c873b1476) (w 0x2d9437f80b11ab2 0x101c3ec88391152 0x2e2c07989a31332 0xd4c8098a630f32))) (q (q (w 0x292c00f81fd1012 0x1acc0cc8011047a 0x4fc01f878f0eba 0x14c62d8a750056) (w 0xee44e740058006 0x10403880048023 0x1ea42dc8e3c8033 0x2a0468e8ed30f4e)) (q (w 0xbc019800508c6 0x362462d80530526 0x2dc4e7401f800a 0x14c1668b651332) (w 0x1bfc00f875d0ece 0x29d46c48c5b0faa 0xe0a00cc019000a 0x16bc30f401f95f2))))) (q (q (q (q (w 0x37c1ea87a914c6 0x39c03d8a81001a 0x316c3ea802301c6 0x6406780051b12) (w 0x2f4088828c8057 0x37c06c861f0a92 0x2ab403280e301ce 0x1f543eb8e450046)) (q (w 0x140038d8918b6 0x14c1498019019e 0x27200cc02b0f1e 0x6405340238bb2) (w 0x362400c80508057 0xac0038c5b000a 0x660428834800b 0x292c54083470081))) (q (q (w 0x298a015c00500fa 0x2a041ea800d00b2 0xbe002807d1496 0x21cc5798e010189) (w 0x22fc46288af1196 0xebc1b7842f0126 0xce2058053070a 0x20d407286c115f1)) (q (w 0x1bfc00480331452 0x348400e8a631676 0x2a041ea8003001a 0x8f4002807d1496) (w 0xbc0f88a7500a6 0x321a00ec02b139e 0x3a42015c0490182 0x7cc1098c4b04d2)))) (q (q (q (w 0xb345c087031216 0x3804359875d1ba2 0x22a45b289531d6e 0x268c4cc89a11072) (w 0x1d943ae86a50f22 0x8f40f880051006 0x1a017c3bb14ea 0x4525801d00e2)) (q (w 0xac52c4033800a 0x7a4536808d0a92 0x3cc41a8a290036 0xeec0038803010a) (w 0x2962015c8a900a6 0xd401cca6d00ae 0x20e41dd83850036 0x268445a89a31152))) (q (q (w 0x29d402989cf016e 0xaf201ac0050eca 0x36c57c8149021e 0xd451483bd106a) (w 0x15401581f1005e 0x268441c88a9116a 0x2dc1dd89971346 0x45258033139e)) (q (w 0x8f405480050eca 0x1c2ab8a7500a6 0x4cc510401d803a 0x29a015c3d11d4a) (w 0x4242d0402f803a 0xec44df403399b2 0xef403340358776 0x3c4281403d906a))))))) (q (q (q (q (q (q (w 0x4c01b87bf1dea 0xde003802e8027 0xae4005403f8aae 0x2e03680f30b76) (w 0x2640058031004d 0x3cc00e80f700da 0x28ea005c037139e 0x118c07980091ef6)) (q (w 0x16ac0248f948063 0x182c0878a590916 0x2343208085004e 0x85403f8bed0a92) (w 0x200c51480130112 0x2b24359813f006a 0x268445a89971622 0x2c53a8053016e))) (q (q (w 0x7407980050eca 0x4a005c0070062 0x2c00e8a811022 0x2e01f8a630032) (w 0x3cc0008d7d1a59 0x2c531801d000a 0x2c39c878f007e 0x18c00f400b800a)) (q (w 0x4e1d38b190396 0x1200cc02b13e1 0x28a4002801b0072 0x32a43058dbc803f) (w 0x29b404086411de2 0x2c4456486b3003a 0x26844a988b51152 0x43c62580dd1c02)))) (q (q (q (w 0x7c441c8049029a 0x268c0f4801b0016 0x200c53a809b132e 0x5c51480050eca) (w 0x7400f8c4b01b6 0x26c00589a31072 0x143b2880314ea 0x29d400d805c802f)) (q (w 0x27c109401f800a 0x28a4137801f02ea 0x2b2400581f1002e 0x22a441c899712c2) (w 0x29d4029809b1346 0x273c00287651006 0x271a005c03f14c6 0x3ac00c80130766))) (q (q (w 0xfc00e800b006a 0x292c00e803d0f1e 0xa5a005c03f14c6 0x7404a83d300e6) (w 0x35f408540138016 0x7342c0851f1762 0x6c52285490b62 0x740098a1d0206)) (q (w 0x4e00580050f1e 0x2c009801d0261 0x12005c03f14c6 0x6017800b0002) (w 0x40c24f40058c9e 0x84257400b8002 0x4e000852d0cde 0x200bc6c90001))))) (q (q (q (q (w 0x95c00040198952 0x7e3378000803b 0x2013c6670001 0x1c34000402b8e22) (w 0xc66048000805f 0x201bcb4b0001 0x196400040399d82 0xfe2538000807b)) (q (w 0x2021c4af0001 0x2cbc00040458202 0x1265048000808f 0x2027cafd0001) (w 0x30c000402d805a 0x1567e7800080a3 0x202bc66d0001 0x11ec000405b8c96))) (q (q (w 0x186296800080bb 0x2031c3770001 0xadc00040658c6e 0xa6014800080cf) (w 0x2036c2790001 0x1abc0004071856a 0x1de100800080e7 0x203dd0190001)) (q (w 0x1d4000407d831e 0x17e02f800080eb 0x203fc6b90001 0x3ecc000404d809a) (w 0x1be03780008103 0x2035c06b0001 0x14041404b8096 0x20e35f8000800b)))) (q (q (q (w 0x2044c0970001 0x1bdc07440019b3e 0x1842d485a50516 0x204007408b8bea) (w 0x23674080528103 0x1f64007857b0075 0x3e01e80290096 0x18401e8075003e)) (q (w 0xb04536401f80fe 0x28a400d802900c2 0x3c026403b9502 0x1da007c03d00ea) (w 0x1cc01b803d8a96 0xa46c48004809b 0xf94809805880e7 0x7c03980eb1496))) (q (q (w 0x134001808d00a6 0x154c0404003819e 0x15c01780430a96 0x194018801d00c6) (w 0xa00ec02900c2 0x20a001ca810076 0x7e014806b00da 0x23c28140318006)) (q (w 0xc4017802b00c2 0xdc00f40038006 0x15200fc061011e 0x1404376808900a2) (w 0x3b142d280b90116 0xf24681833f0f56 0xc631c805b00c2 0x1b1c34880470221)))))) (q (q (q (q (q (w 0x204401dc7a50156 0x16c03080670062 0xc601480030c72 0x344c00e8ad10075) (w 0x18e401480310e72 0x184001878f00b6 0x1200ec05f0007 0x7600e80291afa)) (q (w 0x15240228fbb0101 0xa400180610b62 0x82018c01d019e 0x4a010c061005e) (w 0x30442a6804f0056 0xf402181030b06 0xc4c48021019e 0x26242638021155a))) (q (q (w 0x7400180310016 0x18e458e400b803e 0x104001800b00b6 0x2e2a6807a8007) (w 0x29b4514801b1501 0x12c03480008027 0x13c0244001801e 0xfc0378aad01f2)) (q (w 0x2be2007c0190026 0x3c1de88350072 0x1cc003400f800e 0x3e540800f0027) (w 0x6600185010045 0x5c5a885b90081 0x39a42bf400f801e 0x1df42a485af0066)))) (q (q (q (w 0x6e0078a58802f 0x24016823315f5 0x273c00385130426 0x543cc89a31152) (w 0x1e3c00784631006 0x9bc149801b0d56 0x14c01a800300a6 0x3400b8a628013)) (q (w 0x132400480b51502 0x17c0018a29001e 0x62009c0130013 0x1f5c53780370196) (w 0x296c49880290faa 0x246c4800f13a2 0x3e001801300a6 0x1c479d80190a05))) (q (q (w 0x3c76980290fae 0x17c51480091b12 0xe457c80068013 0x2a040048835077a) (w 0x340a007c811000f 0x24003800f00fa 0x263569012800f 0x1f6400580270b05)) (q (w 0xa404280f30702 0x3e0038a4a8017 0x273c007800b00f1 0x3c00080788027) (w 0x1ab45c54015939e 0xc1dc8053010e 0x28c0f7840d000e 0x273c0098015001e))))) (q (q (w 0xa009c0070e72 0x3c00080530012 0x35c00740098016 0x4400740098012) (w 0xa400240098012 0x35c0048013004a 0x3b4c02e4005801e 0x1c002878f0e72)) (q (w 0x1ab41db9012800b 0x4005800f00a6 0x298c0028a810006 0x1a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h56 h62 h89 h90 h94 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2979 90) 121) 126)
  have good : Claims4 f s2478404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,(R (R Z3995 u56 56) u120 120),Z779,Z779⟩,(R (R Z1496 u89 89) u94 94),(R u126 Z2365 126)⟩,⟨⟨(R Z298 u69 69),Z3452,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z948,(R (R Z4162 u56 56) u120 120),Z948,Z948⟩,Z1651,Z2615⟩,⟨⟨Z481,Z3654,Z481,Z481⟩,Z1093,(R u101 Z1901 101),Z2760⟩,⟨⟨Z641,Z3821,Z641,Z641⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z2167 u122 122),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4041,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1558,(R (R Z2432 u103 103) u112 112)⟩,⟨⟨(R u7 Z343 7),Z3508,(R u7 Z343 7),(R u7 Z343 7)⟩,Z982,(R Z1737 u33 33),Z2646⟩,⟨⟨(R Z514 u3 3),Z3708,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1126 u94 94),(R u101 Z1937 101),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z678,Z3863,Z678,Z678⟩,(R Z1390 u89 89),Z2217,Z3095⟩⟩,⟨⟨⟨Z157,Z3353,Z157,Z157⟩,⟨Z883,Z4067,Z883,Z883⟩,Z1582,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z396 1),Z3575,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1021,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2677⟩,⟨⟨Z547,Z3750,Z547,Z547⟩,(R u71 Z1169 71),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z720 7),Z3944,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u90 Z1423 90),(R Z2270 u112 112),(R u126 (R u121 Z3138 121) 126)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3417,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u90 Z910 90),Z4135,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1605,Z2574⟩,⟨⟨Z447,Z3614,Z447,Z447⟩,Z1056,(R Z1842 u44 44),(R u37 Z2710 37)⟩,⟨⟨Z595,Z3784,Z595,Z595⟩,Z1210,Z2136,(R u57 Z2954 57)⟩,⟨⟨Z759,Z3971,Z759,Z759⟩,Z1439,(R u101 Z2313 101),Z3226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u48 Z3283 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4001,Z795,Z795⟩,Z1503,(R Z2377 u112 112)⟩,⟨⟨(R u71 Z320 71),Z3469,(R u71 Z320 71),(R u71 Z320 71)⟩,Z958,(R Z1658 u94 94),Z2621⟩,⟨⟨(R u90 Z485 90),Z3663,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1098,(R u37 Z1907 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R Z651 u69 69),Z3825,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1347,Z2185,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3329,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R (R Z4046 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1563,(R u48 Z2450 48)⟩,⟨⟨(R u71 Z362 71),Z3515,(R u71 Z362 71),(R u71 Z362 71)⟩,Z991,Z1752,Z2651⟩,⟨⟨Z522,Z3715,Z522,Z522⟩,(R u7 Z1135 7),(R u101 Z1941 101),Z2847⟩,⟨⟨Z691,Z3875,Z691,Z691⟩,Z1399,Z2221,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨(R u90 Z892 90),Z4074,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1586,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z405 1),Z3589,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1027,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2687⟩,⟨⟨(R Z569 u44 44),Z3756,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u71 Z1175 71),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨Z728,Z3952,Z728,Z728⟩,Z1427,(R u37 Z2278 37),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z261,Z3430,Z261,Z261⟩,⟨Z921,Z4141,Z921,Z921⟩,Z1610,(R Z2588 u122 122)⟩,⟨⟨Z458,Z3619,Z458,Z458⟩,Z1067,Z1865,(R u37 Z2719 37)⟩,⟨⟨Z600,Z3792,Z600,Z600⟩,Z1225,(R Z2141 u44 44),(R u57 Z3002 57)⟩,⟨⟨(R u48 Z765 48),(R (R Z3976 u56 56) u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,Z1448,(R u101 Z2322 101),Z3234⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 Z3303 126),Z35,Z35⟩,⟨(R Z807 u112 112),Z4009,(R Z807 u112 112),(R Z807 u112 112)⟩,(R (R Z1523 u26 26) u62 62),(R u48 Z2386 48)⟩,⟨⟨Z334,Z3483,Z334,Z334⟩,(R Z969 u67 67),Z1727,Z2633⟩,⟨⟨Z494,Z3670,Z494,Z494⟩,Z1102,(R u37 Z1911 37),(R u126 Z2796 126)⟩,⟨⟨Z667,Z3839,Z667,Z667⟩,Z1358,(R Z2194 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z859 u89 89),Z4053,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1568,(R u48 (R Z2461 u44 44) 48)⟩,⟨⟨(R u71 Z366 71),Z3530,(R u71 Z366 71),(R u71 Z366 71)⟩,Z996,Z1758,Z2661⟩,⟨⟨Z529,Z3721,Z529,Z529⟩,(R u7 Z1146 7),(R u48 Z2029 48),(R u57 Z2915 57)⟩,⟨⟨(R Z702 u94 94),Z3883,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1403,Z2253,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z180,Z3386,Z180,Z180⟩,⟨(R u90 Z899 90),Z4105,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1591,Z2562⟩,⟨⟨(R u65 Z422 65),Z3598,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1034,Z1822,(R Z2695 u120 120)⟩,⟨⟨Z575,Z3760,Z575,Z575⟩,Z1187,(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z740 71),Z3957,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u90 Z1431 90),(R u37 Z2290 37),(R u126 Z3198 126)⟩⟩,⟨⟨⟨Z284,Z3436,Z284,Z284⟩,⟨Z928,Z4146,Z928,Z928⟩,Z1627,(R Z2593 u122 122)⟩,⟨⟨Z467,Z3635,Z467,Z467⟩,Z1077,Z1869,(R u101 Z2734 101)⟩,⟨⟨(R Z621 u5 5),Z3805,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1250 57),Z2145,(R u57 Z3012 57)⟩,⟨⟨(R u48 Z771 48),Z3982,(R u48 Z771 48),(R u48 Z771 48)⟩,Z1468,(R u48 Z2333 48),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3319,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z4014,Z811,Z811⟩,Z1554,(R Z2408 u39 39)⟩,⟨⟨(R u7 Z339 7),Z3495,(R u7 Z339 7),(R u7 Z339 7)⟩,Z976,Z1732,Z2642⟩,⟨⟨Z500,Z3696,Z500,Z500⟩,Z1112,(R u101 Z1932 101),Z2806⟩,⟨⟨Z674,Z3859,Z674,Z674⟩,Z1365,Z2200,(R Z3077 u44 44)⟩⟩,⟨⟨⟨Z87,Z3339,Z87,Z87⟩,⟨Z871,Z4060,Z871,Z871⟩,Z1577,(R u57 Z2497 57)⟩,⟨⟨Z387,Z3547,Z387,Z387⟩,Z1011,(R Z1763 u97 97),(R Z2668 u56 56)⟩,⟨⟨(R Z540 u67 67),Z3743,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1161 71),Z2064,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z713 7),Z3939,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1413,Z2263,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z186,Z3401,Z186,Z186⟩,⟨Z906,(R (R Z4110 u56 56) u120 120),Z906,Z906⟩,Z1597,Z2566⟩,⟨⟨(R Z436 u89 89),Z3604,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1047 u5 5),Z1831,Z2700⟩,⟨⟨Z588,Z3775,Z588,Z588⟩,Z1199,Z2122,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z748 71),Z3963,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u90 Z1435 90),(R u101 Z2304 101),(R u126 (R (R Z3209 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨Z291,Z3443,Z291,Z291⟩,⟨(R Z940 u3 3),Z4157,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1631,Z2601⟩,⟨⟨(R u90 Z476 90),Z3645,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1088,(R u37 Z1885 37),(R u101 Z2742 101)⟩,⟨⟨Z631,Z3816,Z631,Z631⟩,(R u90 Z1328 90),Z2158,(R u121 Z3026 121)⟩,⟨⟨Z775,Z3990,Z775,Z775⟩,Z1472,(R u48 Z2344 48),Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u48 Z3270 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,Z3996,Z785,Z785⟩,(R (R Z1498 u89 89) u94 94),(R u126 Z2372 126)⟩,⟨⟨(R u7 Z305 7),Z3454,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z952,(R (R Z4164 u56 56) u120 120),Z952,Z952⟩,(R Z1653 u94 94),Z2616⟩,⟨⟨(R u90 Z482 90),Z3656,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1094,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2772⟩,⟨⟨Z644,Z3822,Z644,Z644⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z2168 u122 122),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),Z4042,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1559,(R u48 Z2437 48)⟩,⟨⟨(R u7 Z344 7),Z3509,(R u7 Z344 7),(R u7 Z344 7)⟩,Z986,Z1749,Z2647⟩,⟨⟨(R Z515 u3 3),Z3710,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1127 u94 94),(R u101 Z1938 101),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z679,Z3864,Z679,Z679⟩,(R Z1391 u89 89),Z2218,Z3097⟩⟩,⟨⟨⟨Z158,Z3359,Z158,Z158⟩,⟨(R Z885 u26 26),Z4070,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1583,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z398 1),Z3577,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1022,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2681⟩,⟨⟨Z548,Z3752,Z548,Z548⟩,(R u71 Z1171 71),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z722 7),Z3945,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u90 Z1424 90),(R Z2271 u112 112),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z247,Z3424,Z247,Z247⟩,⟨Z913,(R (R Z4136 u56 56) u120 120),Z913,Z913⟩,Z1606,Z2580⟩,⟨⟨Z451,Z3615,Z451,Z451⟩,Z1058,(R Z1843 u44 44),(R u37 Z2712 37)⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,Z1213,(R Z2138 u44 44),Z2999⟩,⟨⟨Z761,Z3972,Z761,Z761⟩,Z1440,(R u101 Z2316 101),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3291 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z4002,Z796,Z796⟩,Z1508,Z2382⟩,⟨⟨(R u71 Z321 71),Z3477,(R u71 Z321 71),(R u71 Z321 71)⟩,Z961,Z1712,Z2623⟩,⟨⟨(R u90 Z486 90),Z3665,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1099,(R u37 Z1908 37),(R (R Z2779 u56 56) u62 62)⟩,⟨⟨Z652,Z3830,Z652,Z652⟩,Z1352,Z2188,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3330,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),Z4047,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1564,(R u48 (R Z2456 u44 44) 48)⟩,⟨⟨(R u71 Z363 71),Z3519,(R u71 Z363 71),(R u71 Z363 71)⟩,Z992,Z1753,Z2655⟩,⟨⟨Z523,Z3716,Z523,Z523⟩,(R u7 Z1137 7),Z2011,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z696,Z3880,Z696,Z696⟩,Z1400,Z2222,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3382,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z894,(R (R Z4075 u56 56) u120 120),Z894,Z894⟩,Z1588,(R u121 Z2532 121)⟩,⟨⟨Z410,Z3591,Z410,Z410⟩,Z1028,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2688⟩,⟨⟨(R Z570 u44 44),Z3757,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1182,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z733 71),Z3954,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1428,(R u37 Z2281 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z264,Z3432,Z264,Z264⟩,⟨Z922,Z4142,Z922,Z922⟩,Z1611,(R Z2589 u122 122)⟩,⟨⟨(R Z461 u26 26),Z3620,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1072 u69 69),Z1866,Z2722⟩,⟨⟨Z602,Z3793,Z602,Z602⟩,(R Z1231 u120 120),Z2142,(R u57 Z3003 57)⟩,⟨⟨(R u48 Z768 48),Z3977,(R u48 Z768 48),(R u48 Z768 48)⟩,Z1449,Z2325,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3315 u112 112) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u112 112),Z4011,(R Z808 u112 112),(R Z808 u112 112)⟩,(R (R Z1525 u26 26) u62 62),(R u48 Z2388 48)⟩,⟨⟨(R u7 Z335 7),Z3485,(R u7 Z335 7),(R u7 Z335 7)⟩,Z970,Z1728,Z2636⟩,⟨⟨Z496,Z3689,Z496,Z496⟩,Z1106,(R u37 Z1912 37),(R u126 Z2797 126)⟩,⟨⟨Z668,Z3841,Z668,Z668⟩,Z1362,(R Z2195 u44 44),Z3074⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z4056,Z864,Z864⟩,Z1569,Z2488⟩,⟨⟨(R u71 Z367 71),Z3534,(R u71 Z367 71),(R u71 Z367 71)⟩,Z998,(R Z1759 u97 97),Z2662⟩,⟨⟨Z531,Z3722,Z531,Z531⟩,(R u7 Z1148 7),(R (R Z2034 u39 39) u56 56),(R u57 Z2916 57)⟩,⟨⟨(R Z703 u94 94),Z3884,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1404,Z2257,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z181,Z3388,Z181,Z181⟩,⟨(R u90 Z901 90),Z4106,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1592,Z2563⟩,⟨⟨(R u65 Z424 65),Z3599,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1041,Z1824,(R Z2696 u120 120)⟩,⟨⟨Z576,Z3762,Z576,Z576⟩,Z1193,(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z742 71),Z3959,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1432 90),(R u37 Z2291 37),(R u126 (R Z3205 u122 122) 126)⟩⟩,⟨⟨⟨Z287,Z3437,Z287,Z287⟩,⟨Z932,Z4153,Z932,Z932⟩,Z1628,Z2594⟩,⟨⟨(R u90 Z469 90),Z3641,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1078,Z1870,(R u101 Z2736 101)⟩,⟨⟨(R Z625 u5 5),Z3806,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1251 57),Z2150,(R u57 Z3013 57)⟩,⟨⟨Z772,Z3983,Z772,Z772⟩,Z1469,Z2336,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4034,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1555,Z2420⟩,⟨⟨(R u7 Z340 7),Z3500,(R u7 Z340 7),(R u7 Z340 7)⟩,Z977,(R Z1733 u33 33),Z2643⟩,⟨⟨Z503,Z3699,Z503,Z503⟩,Z1121,(R u101 Z1933 101),Z2817⟩,⟨⟨Z675,Z3860,Z675,Z675⟩,Z1366,Z2203,(R Z3078 u44 44)⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨Z876,(R (R Z4061 u56 56) u120 120),Z876,Z876⟩,Z1579,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z389 1),Z3550,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1017,Z1765,(R Z2670 u56 56)⟩,⟨⟨(R Z541 u67 67),Z3745,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1163 71),(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z714 7),Z3940,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1414,Z2264,(R u126 (R u121 Z3132 121) 126)⟩⟩,⟨⟨⟨Z187,Z3403,Z187,Z187⟩,⟨(R u90 Z907 90),Z4111,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1598,Z2567⟩,⟨⟨Z440,Z3608,Z440,Z440⟩,(R Z1049 u5 5),Z1837,(R u37 Z2703 37)⟩,⟨⟨Z591,Z3776,Z591,Z591⟩,(R Z1205 u56 56),Z2124,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u71 Z749 71),Z3964,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u90 Z1436 90),(R u101 Z2307 101),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨Z293,Z3445,Z293,Z293⟩,⟨(R Z942 u3 3),(R (R Z4158 u56 56) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,Z1632,Z2604⟩,⟨⟨(R u90 Z478 90),Z3647,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1089,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2745 101)⟩,⟨⟨Z632,Z3817,Z632,Z632⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2161,(R u121 Z3027 121)⟩,⟨⟨(R u48 Z776 48),Z3991,(R u48 Z776 48),(R u48 Z776 48)⟩,Z1473,Z2347,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z3998,Z787,Z787⟩,(R Z1499 u89 89),(R u126 Z2374 126)⟩,⟨⟨(R u7 Z314 7),Z3458,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z954,Z4166,Z954,Z954⟩,(R Z1654 u94 94),Z2618⟩,⟨⟨(R u90 Z483 90),Z3658,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1095,Z1905,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R Z647 u69 69),Z3823,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1341,(R Z2169 u122 122),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z833,Z4044,Z833,Z833⟩,Z1560,(R u48 Z2439 48)⟩,⟨⟨Z360,Z3510,Z360,Z360⟩,Z987,Z1750,Z2649⟩,⟨⟨(R Z519 u3 3),Z3712,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1128 u94 94),(R u101 Z1939 101),(R (R Z2831 u39 39) u56 56)⟩,⟨⟨Z685,Z3866,Z685,Z685⟩,(R Z1393 u89 89),Z2219,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z159,Z3372,Z159,Z159⟩,⟨(R Z889 u26 26),Z4071,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1584,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z401 1),Z3578,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1023,Z1799,Z2682⟩,⟨⟨Z549,Z3753,Z549,Z549⟩,(R u71 Z1172 71),(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z723 7),Z3948,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1425,(R Z2274 u112 112),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z258,Z3425,Z258,Z258⟩,⟨Z917,Z4137,Z917,Z917⟩,Z1608,Z2583⟩,⟨⟨Z453,Z3616,Z453,Z453⟩,Z1060,(R Z1844 u44 44),(R u37 Z2714 37)⟩,⟨⟨Z597,Z3789,Z597,Z597⟩,Z1220,(R Z2139 u44 44),(R u57 Z3000 57)⟩,⟨⟨(R u48 Z762 48),Z3974,(R u48 Z762 48),(R u48 Z762 48)⟩,Z1445,(R u101 Z2317 101),Z3232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 Z3294 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,Z4005,Z798,Z798⟩,Z1514,(R u48 Z2383 48)⟩,⟨⟨(R u71 Z330 71),Z3479,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z964 u67 67),Z1724,Z2624⟩,⟨⟨Z488,Z3666,Z488,Z488⟩,Z1100,(R u37 Z1909 37),(R u126 Z2784 126)⟩,⟨⟨Z659,Z3833,Z659,Z659⟩,Z1353,(R Z2191 u44 44),Z3050⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3331,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4049,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1565,(R u48 (R Z2458 u44 44) 48)⟩,⟨⟨(R u71 Z364 71),Z3524,(R u71 Z364 71),(R u71 Z364 71)⟩,Z994,Z1754,Z2656⟩,⟨⟨Z525,Z3718,Z525,Z525⟩,(R u7 Z1139 7),(R u48 Z2022 48),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z699 u94 94),Z3881,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1401,Z2251,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3384,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u90 Z895 90),Z4076,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1589,(R Z2537 u97 97)⟩,⟨⟨(R u65 Z415 65),Z3593,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1030,Z1818,Z2689⟩,⟨⟨(R Z571 u44 44),Z3758,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1183,(R u121 Z2100 121),(R u57 Z2929 57)⟩,⟨⟨(R u71 Z736 71),Z3955,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1429,(R u37 Z2284 37),(R u126 Z3187 126)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3433,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z924,(R (R Z4143 u56 56) u120 120),Z924,Z924⟩,Z1614,(R Z2591 u122 122)⟩,⟨⟨(R Z463 u26 26),Z3632,(R Z463 u26 26),(R Z463 u26 26)⟩,(R Z1075 u69 69),Z1867,(R u101 Z2729 101)⟩,⟨⟨Z605,Z3794,Z605,Z605⟩,(R Z1233 u120 120),(R Z2143 u44 44),(R u57 Z3010 57)⟩,⟨⟨Z769,Z3979,Z769,Z769⟩,Z1451,Z2329,Z3236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3317,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z809 u112 112),Z4012,(R Z809 u112 112),(R Z809 u112 112)⟩,(R (R Z1526 u26 26) u62 62),(R u48 Z2389 48)⟩,⟨⟨(R u7 Z336 7),Z3486,(R u7 Z336 7),(R u7 Z336 7)⟩,Z973,Z1729,Z2639⟩,⟨⟨Z497,Z3690,Z497,Z497⟩,Z1108,(R u37 Z1913 37),(R u126 Z2799 126)⟩,⟨⟨Z671,Z3854,Z671,Z671⟩,Z1363,Z2197,(R Z3075 u44 44)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z865,Z4057,Z865,Z865⟩,Z1571,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z368 71),Z3536,(R u71 Z368 71),(R u71 Z368 71)⟩,Z999,(R Z1760 u97 97),Z2663⟩,⟨⟨Z535,Z3724,Z535,Z535⟩,(R u7 Z1149 7),Z2050,(R u57 Z2917 57)⟩,⟨⟨(R Z704 u94 94),Z3885,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1411,Z2258,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z184,Z3390,Z184,Z184⟩,⟨(R u90 Z904 90),Z4108,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1594,Z2564⟩,⟨⟨(R u65 Z428 65),Z3601,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1044 u5 5),Z1825,(R Z2698 u120 120)⟩,⟨⟨Z581,Z3763,Z581,Z581⟩,Z1194,(R Z2112 u97 97),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z745 71),Z3960,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u90 Z1433 90),(R u37 Z2296 37),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨Z289,Z3439,Z289,Z289⟩,⟨Z935,(R (R Z4154 u56 56) u120 120),Z935,Z935⟩,Z1629,Z2597⟩,⟨⟨Z470,Z3642,Z470,Z470⟩,Z1081,(R u37 Z1875 37),(R u101 Z2738 101)⟩,⟨⟨Z626,Z3810,Z626,Z626⟩,(R u57 Z1253 57),Z2152,(R u57 Z3014 57)⟩,⟨⟨(R u48 Z773 48),Z3984,(R u48 Z773 48),(R u48 Z773 48)⟩,Z1470,(R u48 Z2340 48),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),Z4035,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1556,Z2427⟩,⟨⟨(R u7 Z341 7),Z3501,(R u7 Z341 7),(R u7 Z341 7)⟩,Z980,(R Z1734 u33 33),Z2644⟩,⟨⟨Z509,Z3704,Z509,Z509⟩,(R Z1123 u94 94),(R u101 Z1934 101),Z2821⟩,⟨⟨Z676,Z3861,Z676,Z676⟩,(R Z1388 u89 89),Z2205,Z3084⟩⟩,⟨⟨⟨Z155,Z3351,Z155,Z155⟩,⟨Z877,Z4062,Z877,Z877⟩,Z1580,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z392 1),Z3572,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1018,Z1773,Z2675⟩,⟨⟨(R Z545 u67 67),Z3746,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1165 71),(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z716 7),Z3941,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u90 Z1421 90),Z2265,(R u126 (R u121 Z3136 121) 126)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3413,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u90 Z908 90),Z4132,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1603,Z2568⟩,⟨⟨Z441,Z3610,Z441,Z441⟩,Z1051,(R Z1839 u44 44),(R u37 Z2706 37)⟩,⟨⟨Z592,Z3780,Z592,Z592⟩,(R Z1206 u56 56),Z2126,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z751 71),Z3965,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1437,(R u101 Z2310 101),Z3211⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3446,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z945,Z4159,Z945,Z945⟩,Z1639,Z2606⟩,⟨⟨Z479,Z3651,Z479,Z479⟩,Z1091,(R u101 Z1891 101),Z2748⟩,⟨⟨Z635,Z3818,Z635,Z635⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z2164 u122 122),(R u121 Z3028 121)⟩,⟨⟨(R u48 Z777 48),Z3993,(R u48 Z777 48),(R u48 Z777 48)⟩,Z1487,(R Z2354 u62 62),Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u48 Z3274 48),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z790,Z4000,Z790,Z790⟩,Z1502,(R u126 Z2375 126)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3467,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z956,(R Z1655 u94 94),Z2619⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,Z1097,(R u37 Z1906 37),(R (R Z2775 u56 56) u62 62)⟩,⟨⟨(R Z649 u69 69),Z3824,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1344,Z2170,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z61,Z3328,Z61,Z61⟩,⟨(R u65 Z840 65),Z4045,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,(R u48 Z2444 48)⟩,⟨⟨(R u71 Z361 71),Z3512,(R u71 Z361 71),(R u71 Z361 71)⟩,Z989,Z1751,Z2650⟩,⟨⟨Z520,Z3713,Z520,Z520⟩,Z1129,(R u101 Z1940 101),Z2843⟩,⟨⟨Z687,Z3868,Z687,Z687⟩,Z1394,Z2220,(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z160,Z3373,Z160,Z160⟩,⟨Z891,Z4073,Z891,Z891⟩,Z1585,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z402 1),Z3579,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1025,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2683⟩,⟨⟨Z551,Z3754,Z551,Z551⟩,(R u71 Z1174 71),(R Z2086 u33 33),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z725 7),Z3951,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1426,(R Z2275 u112 112),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z260,Z3427,Z260,Z260⟩,⟨Z919,Z4139,Z919,Z919⟩,Z1609,Z2586⟩,⟨⟨Z455,Z3618,Z455,Z455⟩,Z1064,Z1854,(R u37 Z2716 37)⟩,⟨⟨Z599,Z3791,Z599,Z599⟩,Z1222,(R Z2140 u44 44),(R u57 Z3001 57)⟩,⟨⟨Z764,Z3975,Z764,Z764⟩,Z1447,(R u101 Z2320 101),Z3233⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3297,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z801,Z4008,Z801,Z801⟩,(R (R Z1522 u26 26) u62 62),(R u48 Z2385 48)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3481,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z966 u67 67),Z1726,Z2627⟩,⟨⟨Z493,Z3668,Z493,Z493⟩,Z1101,(R u37 Z1910 37),(R u126 Z2788 126)⟩,⟨⟨Z664,Z3835,Z664,Z664⟩,Z1355,(R Z2193 u44 44),Z3052⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3333,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z4050,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1566,(R u48 (R Z2460 u44 44) 48)⟩,⟨⟨(R u71 Z365 71),Z3528,(R u71 Z365 71),(R u71 Z365 71)⟩,Z995,Z1755,Z2657⟩,⟨⟨Z526,Z3719,Z526,Z526⟩,(R u7 Z1145 7),(R u48 Z2026 48),(R u57 Z2914 57)⟩,⟨⟨(R Z701 u94 94),Z3882,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1402,Z2252,Z3105⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3385,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z897,Z4078,Z897,Z897⟩,Z1590,Z2541⟩,⟨⟨(R u65 Z418 65),Z3596,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1032,Z1819,Z2693⟩,⟨⟨(R Z572 u44 44),Z3759,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1184,(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z739 71),(R (R Z3956 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1430,(R u37 Z2287 37),(R u126 Z3192 126)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3434,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z926,Z4144,Z926,Z926⟩,Z1623,(R Z2592 u122 122)⟩,⟨⟨(R Z464 u26 26),Z3633,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1076,Z1868,(R u101 Z2732 101)⟩,⟨⟨Z609,Z3801,Z609,Z609⟩,(R u57 Z1248 57),Z2144,(R u57 Z3011 57)⟩,⟨⟨Z770,Z3980,Z770,Z770⟩,Z1455,(R u48 Z2330 48),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z810 u112 112),(R (R Z4013 u56 56) u120 120),(R Z810 u112 112),(R Z810 u112 112)⟩,Z1553,(R u48 Z2392 48)⟩,⟨⟨(R u7 Z338 7),Z3489,(R u7 Z338 7),(R u7 Z338 7)⟩,Z974,Z1730,Z2641⟩,⟨⟨Z499,Z3691,Z499,Z499⟩,Z1109,(R u37 Z1914 37),(R Z2802 u120 120)⟩,⟨⟨Z673,Z3858,Z673,Z673⟩,Z1364,Z2198,(R Z3076 u44 44)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3338,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z868,Z4059,Z868,Z868⟩,Z1572,(R u57 Z2493 57)⟩,⟨⟨Z386,Z3545,Z386,Z386⟩,Z1000,(R Z1761 u97 97),Z2667⟩,⟨⟨Z538,Z3733,Z538,Z538⟩,Z1151,(R (R (R Z2058 u103 103) u112 112) u120 120),(R u57 Z2918 57)⟩,⟨⟨(R u7 Z710 7),Z3886,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1412,Z2259,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z185,Z3397,Z185,Z185⟩,⟨(R u90 Z905 90),Z4109,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1595,Z2565⟩,⟨⟨(R u65 Z431 65),Z3602,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1046 u5 5),Z1830,(R Z2699 u120 120)⟩,⟨⟨Z582,Z3764,Z582,Z582⟩,Z1196,Z2117,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z746 71),Z3961,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u90 Z1434 90),Z2299,(R u126 (R (R Z3207 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨Z290,Z3441,Z290,Z290⟩,⟨(R Z938 u3 3),Z4155,(R Z938 u3 3),(R Z938 u3 3)⟩,Z1630,Z2600⟩,⟨⟨(R u90 Z472 90),Z3644,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1087,(R u37 Z1876 37),(R u101 Z2740 101)⟩,⟨⟨Z628,Z3811,Z628,Z628⟩,(R u57 Z1254 57),Z2156,(R u57 Z3015 57)⟩,⟨⟨(R u48 Z774 48),Z3987,(R u48 Z774 48),(R u48 Z774 48)⟩,Z1471,(R u48 Z2342 48),Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3323,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z821 1),Z4038,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1557,(R (R Z2430 u103 103) u112 112)⟩,⟨⟨(R u7 Z342 7),Z3505,(R u7 Z342 7),(R u7 Z342 7)⟩,Z981,(R Z1735 u33 33),Z2645⟩,⟨⟨Z512,Z3707,Z512,Z512⟩,(R Z1124 u94 94),(R u101 Z1936 101),Z2824⟩,⟨⟨Z677,Z3862,Z677,Z677⟩,(R Z1389 u89 89),Z2207,Z3085⟩⟩,⟨⟨⟨Z156,Z3352,Z156,Z156⟩,⟨Z880,Z4064,Z880,Z880⟩,Z1581,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z395 1),Z3574,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1020,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2676⟩,⟨⟨Z546,Z3749,Z546,Z546⟩,(R u71 Z1167 71),(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z719 7),Z3943,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u90 Z1422 90),Z2269,(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3415,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z909,Z4134,Z909,Z909⟩,Z1604,Z2571⟩,⟨⟨Z444,Z3613,Z444,Z444⟩,Z1054,(R Z1840 u44 44),(R u37 Z2708 37)⟩,⟨⟨Z593,Z3783,Z593,Z593⟩,Z1209,Z2135,(R u57 Z2949 57)⟩,⟨⟨Z758,Z3968,Z758,Z758⟩,Z1438,(R u101 Z2311 101),Z3225⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3449,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z947,Z4161,Z947,Z947⟩,Z1650,Z2613⟩,⟨⟨(R u90 Z480 90),Z3653,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1092,(R u101 Z1892 101),Z2753⟩,⟨⟨Z637,Z3820,Z637,Z637⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z2166 u122 122),(R u121 Z3029 121)⟩,⟨⟨(R u48 Z778 48),Z3994,(R u48 Z778 48),(R u48 Z778 48)⟩,(R (R Z1495 u89 89) u94 94),(R u126 Z2361 126),Z3263⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
