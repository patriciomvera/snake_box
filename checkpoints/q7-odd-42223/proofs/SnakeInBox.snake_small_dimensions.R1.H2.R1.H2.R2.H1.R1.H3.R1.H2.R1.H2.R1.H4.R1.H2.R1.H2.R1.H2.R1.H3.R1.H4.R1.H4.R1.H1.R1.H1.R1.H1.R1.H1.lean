import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1798905 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 52232641372183) (lf 59930162339885)) (node (node (lf 3422740499) (lf 1376296) (lf 3422740499) (lf 3422740499)) (lf 3825639465) (lf 14832853203) (lf 2023635)) (node (lf 84628054144109948558278664) (lf 11953868503918762827780) (lf 141302345490653) (lf 3162371)) (node (lf 15235063971) (lf 14832771277) (lf 62129454243881) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (lf 130304007577765) (lf 48934106603593) (lf 132507057627309)) (node (node (lf 46731190542357) (lf 125357748158536) (lf 46731190542357) (lf 46731190542357)) (lf 101716973658265) (lf 53332555767837) (lf 2039929)) (node (lf 7969822186296669536392) (lf 56630687899719) (lf 6913024035) (lf 3211529)) (node (lf 55528894341157) (lf 132505178579145) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (lf 7583703085) (lf 53332287234073) (lf 1974385)) (node (node (lf 86321931657349) (lf 126458870415456) (lf 86321931657349) (lf 86321931657349)) (lf 8389107757) (lf 139103053766813) (lf 2056315)) (node (lf 88521223397525) (lf 99135754527527676485877828) (lf 13134568226422339960868) (lf 3277079)) (node (lf 99517413499013) (lf 14698586323) (lf 132506789159081) (lf 3244369))) (node (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (lf 11363464596172608667668) (lf 136903762026697) (lf 9445818464107209818288)) (node (node (lf 47830433718291) (lf 138555109113976) (lf 47830433718291) (lf 47830433718291)) (lf 4094107697) (lf 53332690001951) (lf 141304224768221)) (node (lf 53328528793625) (lf 876635) (lf 108203214782563297027211302) (lf 3375401)) (node (lf 15503532199) (lf 12544200349672429617172) (lf 9224444023324234498218) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 103367511405016791359471638) (lf 110016824868412175078228012)) (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (lf 66524279119913) (lf 14698569883) (lf 137455464104146)) (node (lf 84628054252200188107194376) (lf 125907840344261) (lf 141302345441441) (lf 3252619)) (node (lf 29139809902627) (lf 13758931085) (lf 66528037642341) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3309943) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 66526963769431) (lf 139104127393965)) (node (node (lf 29139004465157) (lf 1638472) (lf 29139004465157) (lf 29139004465157)) (lf 1116994424494424216) (lf 68725718556749) (lf 13872496543862660726840)) (node (lf 50029859659795) (lf 127008023060679) (lf 15772475619) (lf 3326221)) (node (lf 95119098552483) (lf 132506252353737) (lf 132506789404841) (lf 3424585))) (node (node (node (lf 11342651529) (lf 3539325) (lf 11342651529) (lf 11342651529)) (lf 132503030833321) (lf 119311441764553) (lf 62129722499121)) (node (node (lf 117108257235077) (lf 126459138850916) (lf 117108257235077) (lf 117108257235077)) (lf 68723570810909) (lf 139103322218701) (lf 16980599003)) (node (lf 8117288054694580748428) (lf 128107132035271) (lf 128108474179749) (lf 3490073)) (node (lf 6641602578041397330052) (lf 14698569875) (lf 8855486620552901755048) (lf 3473749))) (node (node (node (lf 1712269) (lf 138548935098396) (lf 1712269) (lf 1712269)) (lf 846777897163456660) (lf 123709622395033) (lf 974947)) (node (lf 10268893331) (lf 175925887434784) (lf 15034212570) (lf 1153060609606910140)) (node (lf 6509830173) (lf 1925339) (lf 9076870068535266394278) (lf 3506473)) (node (lf 22542605918217) (lf 121510330785941) (lf 62129722712109) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 1342130966160039970) (lf 9076798002144061571270) (lf 139104127639781)) (node (node (lf 15944596496403) (lf 123157382692916) (lf 15944596496403) (lf 15944596496403)) (lf 8120639513) (lf 53332555817045) (lf 7986798679)) (node (lf 88520954912905) (lf 125907571875973) (lf 9445746397716005126304) (lf 3326211)) (node (lf 55528894275619) (lf 1712209) (lf 66527500738601) (lf 3473729))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 66526426882073) (lf 62129856929839)) (node (node (lf 83418980732527781374738436) (lf 136353669906516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1400987) (lf 105180088500219139439820828) (lf 141303956185273)) (node (lf 14698127515) (lf 1646665) (lf 1876069) (lf 3260687)) (node (lf 125905692565667) (lf 1728595) (lf 136905372803301) (lf 3162443))) (node (node (node (lf 900812294652502148) (lf 123155503644696) (lf 900812294652502148) (lf 900812294652502148)) (lf 3557187603) (lf 136904298930391) (lf 13577312604388730732592)) (node (node (lf 117110136348821) (lf 1867876) (lf 117110136348821) (lf 117110136348821)) (lf 16980091061) (lf 121510330736797) (lf 2072701)) (node (lf 8117414157133615890572) (lf 128106595131529) (lf 8707908163813707907236) (lf 3522845)) (node (lf 1368103) (lf 51133264076869) (lf 7315742763) (lf 3408215))) (node (node (node (lf 1450145) (lf 109962437656616) (lf 1450145) (lf 1450145)) (lf 103366241058964) (lf 8265118743802991411352) (lf 1007699)) (node (lf 117657945956498) (lf 1613893) (lf 53332690051153) (lf 141304224751857)) (node (lf 15100813469) (lf 7315529805) (lf 9076870067985174806694) (lf 3391789)) (node (lf 89464347826477860678582308) (lf 121510330671253) (lf 68727060930661) (lf 3490145)))) (node (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (lf 15771984035) (lf 9076798002144061472918) (lf 132507057823949)) (node (node (lf 46731190509587) (lf 136351522422836) (lf 46731190509587) (lf 46731190509587)) (lf 16711622837) (lf 51133398294557) (lf 2040055)) (node (lf 119309428072601) (lf 954875284611965060) (lf 6913040483) (lf 3482023)) (node (lf 29139809902597) (lf 1513262256791060552) (lf 62129453998121) (lf 3178821))) (node (node (node (lf 1188989885655097348) (lf 3187075) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 62125695688745) (lf 66526426865737) (lf 132507192090855)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 4094074925) (lf 139103322218715) (lf 1153058410315186360)) (node (lf 51131384602653) (lf 57729796874309) (lf 13134568226422340206660) (lf 3178773)) (node (lf 125905692598437) (lf 6107619411) (lf 136904835899561) (lf 3293515))) (node (node (node (lf 10537246853) (lf 136349643374616) (lf 10537246853) (lf 10537246853)) (lf 11363464596172608782372) (lf 136903762043033) (lf 132507057856721)) (node (node (lf 7822230218758660702340) (lf 1884262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996946589) (lf 9298167940976811278492) (lf 1711436586065690684)) (node (lf 1318945) (lf 8560262138234951729288) (lf 1892455) (lf 3211559)) (node (lf 1324083581899038754) (lf 12544200349672429731908) (lf 16040960235) (lf 3539287))) (node (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (lf 12416508055) (lf 1794139) (lf 679987)) (node (lf 18143619751945) (lf 46734143692805) (lf 12986944728738600517664) (lf 141304157634800)) (node (lf 2886000675) (lf 5167947789) (lf 57731273498697) (lf 3211569)) (node (lf 89464347826477860678565896) (lf 990909030104334484) (lf 68727060930605) (lf 3391845))))) (node (node (node (node (node (lf 141839281831940) (lf 3359079) (lf 141839281831940) (lf 141839281831940)) (lf 8560118009301034123428) (lf 65427317907479) (lf 68726792233005)) (node (node (lf 82814444134824463330082835) (lf 98967589650476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825639449) (lf 14832853147) (lf 2056419)) (node (lf 84628054252200188107210772) (lf 11953940561512800755716) (lf 141302345490641) (lf 3187075)) (node (lf 1017906985415508131) (lf 15906513101) (lf 66527500755017) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (lf 6936768500368374268044) (lf 66526426882133) (lf 139104127590605)) (node (node (lf 29138736029701) (lf 126457259802696) (lf 29138736029701) (lf 29138736029701)) (lf 136901614280873) (lf 68725987057741) (lf 1693419988264484952)) (node (lf 7969822190145161576584) (lf 179226167279687) (lf 15504023779) (lf 3227913)) (node (lf 55528894275589) (lf 132506252353741) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (lf 7583703081) (lf 66526963769369) (lf 62129856946257)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 8389107741) (lf 123709890928845) (lf 8389615723)) (node (lf 121506840682651) (lf 99135754527523827993837576) (lf 128108474425541) (lf 3408153)) (node (lf 125906229502117) (lf 14295916691) (lf 136904835670185) (lf 3375445))) (node (node (node (lf 18119770142) (lf 98966515908636) (lf 18119770142) (lf 18119770142)) (lf 103916265447589) (lf 119311307448473) (lf 9445818464106941382832)) (node (node (lf 47830836387863) (lf 2031736) (lf 47830836387863) (lf 47830836387863)) (lf 3825606689) (lf 1576312652513886238) (lf 141304224653533)) (node (lf 6509830175) (lf 181426532859980) (lf 128108608413863) (lf 3408169)) (node (lf 15503515811) (lf 121510599237843) (lf 1941613) (lf 3277151)))) (node (node (node (node (lf 10872832132) (lf 3359083) (lf 10872832132) (lf 10872832132)) (lf 8560118009301034107016) (lf 103367511432038939215052822) (lf 132507057873125)) (node (node (lf 14161207443) (lf 131952938975276) (lf 14161207443) (lf 14161207443)) (lf 66524279119897) (lf 16846119067) (lf 2023543)) (node (lf 84122774184073) (lf 112713432342661) (lf 9445746397716005191888) (lf 3260675)) (node (lf 55528088969251) (lf 15906611405) (lf 62129454227529) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 53332287348761) (lf 9298240007368016167116)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 1548459) (lf 51132995575837) (lf 1693419987324829752)) (node (lf 1270064574955216914) (lf 14362935495) (lf 15504007331) (lf 3162383)) (node (lf 99517145063587) (lf 15101206729) (lf 136904835915977) (lf 3457353))) (node (node (node (lf 13490135177) (lf 3383707) (lf 13490135177) (lf 13490135177)) (lf 16174686381) (lf 136903762043093) (lf 13577312605488510992464)) (node (node (lf 117110136316053) (lf 131956697071716) (lf 117110136316053) (lf 117110136316053)) (lf 68723570745373) (lf 123709890863261) (lf 2072827)) (node (lf 8117414157133615939732) (lf 119310502125705) (lf 130307497435301) (lf 3522841)) (node (lf 8412490009117514285188) (lf 981902380739747986) (lf 1925227) (lf 3490133))) (node (node (node (lf 1319049) (lf 1277980) (lf 1319049) (lf 1319049)) (lf 103366442524836) (lf 136904298930329) (lf 974931)) (node (lf 118207768879251) (lf 175925887369248) (lf 15034212566) (lf 1153060609606779068)) (node (lf 6509830169) (lf 15705260236) (lf 8781695141208057757862) (lf 3522857)) (node (lf 26940786647049) (lf 117112149942421) (lf 68726792478821) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 11611234467) (lf 8191327264458147414166) (lf 130307900350637)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 66524279021593) (lf 68725987057755) (lf 1684412239321022550)) (node (lf 101715631349909) (lf 125908377247941) (lf 9445746397715736690848) (lf 3350935)) (node (lf 29140078370853) (lf 53331750395977) (lf 57731139051561) (lf 3506497))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (lf 3288719405) (lf 53332287332425) (lf 62129856897071)) (node (node (lf 83418980840616371454885892) (lf 1736788) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 2056347) (lf 105181121531399715726917660) (lf 141303956054201)) (node (lf 119857237680274) (lf 44535120453701) (lf 59930430971973) (lf 3293455)) (node (lf 125906229436579) (lf 5839167571) (lf 132506789388489) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 125354526933016) (lf 42334217805837) (lf 42334217805837)) (lf 1482805) (lf 123709622509721) (lf 141303419363565)) (node (node (lf 117110136283269) (lf 131956831289446) (lf 117110136283269) (lf 117110136283269)) (lf 12684992669) (lf 139103053717661) (lf 68727732019293)) (node (lf 2214846487) (lf 8560262142083443769540) (lf 1044961022799544484) (lf 3457315)) (node (lf 25841275035683) (lf 51133264076821) (lf 7449960547) (lf 3424599))) (node (node (node (lf 1712289) (lf 116559507521576) (lf 1712289) (lf 1712289)) (lf 1515687) (lf 9150562459341049888920) (lf 1007667)) (node (lf 1253401) (lf 46734412161093) (lf 53332690051105) (lf 141304224751841)) (node (lf 15100813465) (lf 5436448781) (lf 1908841) (lf 3457325)) (node (lf 89464347790445215167578120) (lf 990910679573217476) (lf 62129722662989) (lf 3514795)))) (node (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 9076798001593970114710) (lf 132507057823917)) (node (node (lf 46732801122323) (lf 1474612) (lf 46732801122323) (lf 46732801122323)) (lf 12416524441) (lf 68725718605853) (lf 16577781975)) (node (lf 6789122479188201341064) (lf 1026932878649892996) (lf 7181475939) (lf 3514795)) (node (lf 55528894308389) (lf 1513271052884082760) (lf 66527500509225) (lf 3195205))) (node (node (node (lf 1188989886728839172) (lf 3219847) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 7583703087) (lf 48933972287513) (lf 16108085482)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 4094074909) (lf 123709890977949) (lf 1153058410315055288)) (node (lf 85837127663781805736280084) (lf 44535120437257) (lf 13134568226422340206628) (lf 3227925)) (node (lf 99517145063557) (lf 5839151123) (lf 128108474212521) (lf 3342667))) (node (node (node (lf 11611119757) (lf 138548666662936) (lf 11611119757) (lf 11611119757)) (lf 11363464596172608782356) (lf 123709622493385) (lf 141303419347153)) (node (node (lf 7822230220957683957892) (lf 136355548954736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100905971885) (lf 1826911) (lf 1711436586065559612)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 108203214782563847118798918) (lf 3227943)) (node (lf 1324114368627269666) (lf 12544200349672429731860) (lf 16040943843) (lf 3195229))) (node (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 1368215) (lf 6376104027) (lf 13651140118577370775602)) (node (lf 48930482233365) (lf 55530236715013) (lf 12986944728738600452128) (lf 141304157634784)) (node (lf 87650737709102135901454371) (lf 7315628109) (lf 57731273498665) (lf 3244337)) (node (lf 101716705222823) (lf 990910679573102740) (lf 62129722466349) (lf 3424613))))) (node (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 103367511432038939215151174) (lf 110016382146554406048989228)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (lf 8120639541) (lf 14967070931) (lf 2056403)) (node (lf 84628054252196339615170568) (lf 11953940565911115702276) (lf 141302345490593) (lf 3195139)) (node (lf 1351717) (lf 14832738501) (lf 66527500754985) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 48934106603545) (lf 139104127590573)) (node (node (lf 46730922074117) (lf 131954818023496) (lf 46730922074117) (lf 46730922074117)) (lf 136901614280857) (lf 53332555702301) (lf 1693419988264484920)) (node (lf 7969822190145161560200) (lf 179227241021511) (lf 15772459235) (lf 3293449)) (node (lf 88255274378863047984037892) (lf 15101206733) (lf 136905372803303) (lf 3375433))) (node (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (lf 11216124826914795126824) (lf 66526426767385) (lf 62129856946225)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 33538661785629) (lf 139103322218709) (lf 8389615707)) (node (lf 121506572230805) (lf 99135754527527676485877768) (lf 130307766132933) (lf 3424537)) (node (lf 125905692565637) (lf 14698602707) (lf 9150666052579048063176) (lf 3391829))) (node (node (node (lf 1155209) (lf 117658213859356) (lf 1155209) (lf 1155209)) (lf 101716973625493) (lf 136903762026649) (lf 9445818463007429755056)) (node (node (lf 1252017190694215698) (lf 2064508) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1441184869865881632) (lf 1576312102422495262) (lf 141304224522429)) (node (lf 2214830105) (lf 1794253) (lf 131407143526599) (lf 3424553)) (node (lf 126455112851618) (lf 119311307530437) (lf 62129722712165) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 58827026571307) (lf 119311441748167) (lf 139104396091627)) (node (node (lf 945840594210685075) (lf 1409068) (lf 945840594210685075) (lf 945840594210685075)) (lf 3825541145) (lf 9224371956933029675162) (lf 8121147495)) (node (lf 119307280507029) (lf 125908377215173) (lf 8302034753247350751392) (lf 3285391)) (node (lf 29140078338083) (lf 14832738445) (lf 62129454227497) (lf 3408193))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 66526426882121) (lf 1957999)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 2056381) (lf 68725718556701) (lf 141303956299993)) (node (lf 10537361555) (lf 15436677319) (lf 15772442787) (lf 3211535)) (node (lf 125905424130211) (lf 16174948553) (lf 136904835915945) (lf 3490121))) (node (node (node (lf 13490266249) (lf 92369177608216) (lf 13490266249) (lf 13490266249)) (lf 16174686377) (lf 119311441764505) (lf 13577312605488510992432)) (node (node (lf 99516339626117) (lf 136354743648356) (lf 99516339626117) (lf 99516339626117)) (lf 12685058221) (lf 139103322218653) (lf 2056427)) (node (lf 8117414157133615939724) (lf 128106595147913) (lf 1062977070778040516) (lf 3195163)) (node (lf 8412526037914533249156) (lf 1744981) (lf 7449976939) (lf 3539285))) (node (node (node (lf 1450121) (lf 94569274638376) (lf 1450121) (lf 1450121)) (lf 103366442524820) (lf 136903761928345) (lf 974899)) (node (lf 14429659287) (lf 175925618933792) (lf 14967062742) (lf 1139548160517701820)) (node (lf 10805813401) (lf 5436448837) (lf 9076843046387410583718) (lf 3162411)) (node (lf 57727649128457) (lf 121510599237829) (lf 59930565189677) (lf 3440993)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 129204227498147) (lf 9076798002144061571222) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 126455917625396) (lf 46730922074131) (lf 46730922074131)) (lf 12416622761) (lf 53332555816989) (lf 16712130791)) (node (lf 119307280490633) (lf 117111747289221) (lf 9445746396616225063072) (lf 3416479)) (node (lf 24741763391493) (lf 62128917192781) (lf 66528037642313) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688749) (lf 66526963769429) (lf 1648379043718709294)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 137451571331226) (lf 105181121517887267174711324) (lf 136904835801273)) (node (lf 1286173) (lf 40136939708425) (lf 59930430971941) (lf 3326223)) (node (lf 99517413531813) (lf 6107603027) (lf 132506789388457) (lf 3244363))) (node (node (node (lf 1207006483456303108) (lf 126454038577176) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 33538930286613) (lf 136903762043081) (lf 141303419363505)) (node (node (lf 6641530511650192507012) (lf 136354877866086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16980091053) (lf 139103053652125) (lf 68726792364093)) (node (lf 6375612447) (lf 7969930299079227113608) (lf 1062975421309026468) (lf 3178789)) (node (lf 56627600613411) (lf 48933972254741) (lf 7449960491) (lf 3473751))) (node (node (node (lf 1712305) (lf 117659019165736) (lf 1712305) (lf 1712305)) (lf 1515671) (lf 9150593986187843141784) (lf 811091)) (node (lf 18143619768341) (lf 55530505183301) (lf 12986944728738600517712) (lf 141304224686305)) (node (lf 1335331) (lf 6241755205) (lf 62129454243941) (lf 3522861)) (node (lf 89464347826474012186542088) (lf 990910679573217428) (lf 62129722662957) (lf 3539297)))) (node (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307651620) (lf 1777753) (lf 139104396091597)) (node (node (lf 15944596496389) (lf 116561655005256) (lf 15944596496389) (lf 15944596496389)) (lf 16711622825) (lf 53332555767885) (lf 2023655)) (node (lf 7969714099905612644488) (lf 1026937276964839556) (lf 6778806307) (lf 3547567)) (node (lf 55528088969221) (lf 1513271053890756684) (lf 132506789404901) (lf 3227973))) (node (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (lf 3288703017) (lf 66526426865689) (lf 16108085478)) (node (node (lf 117108525670547) (lf 1753174) (lf 117108525670547) (lf 117108525670547)) (lf 8389107765) (lf 139103053766869) (lf 1121531562716496056)) (node (lf 85837127663781805736280076) (lf 48933166948361) (lf 13134550210374361710628) (lf 3211543)) (node (lf 125906229469349) (lf 6107586579) (lf 136905372803273) (lf 3178833))) (node (node (node (lf 13758603405) (lf 1245208) (lf 13758603405) (lf 13758603405)) (lf 11363446580124630417428) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 139100905971869) (lf 53332690034775) (lf 14020088513050138345532)) (node (lf 2214846493) (lf 8560262142083443753096) (lf 108203214782563847118798886) (lf 3309863)) (node (lf 11342766243) (lf 12544182333624451366932) (lf 16846282987) (lf 3244381))) (node (node (node (lf 3422724115) (lf 136350717116456) (lf 3422724115) (lf 3422724115)) (lf 135252279607446) (lf 6376087579) (lf 2056439)) (node (lf 48930482233353) (lf 55531042086981) (lf 12986944728738332016672) (lf 141304157569248)) (node (lf 11208532131) (lf 6241755149) (lf 66528037642343) (lf 3375413)) (node (lf 128104984289447) (lf 1761367) (lf 68726792429645) (lf 3457381))))) (node (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 103367511432038939215151126) (lf 110016824881924623630434348)) (node (node (lf 10403094675) (lf 117659287601196) (lf 10403094675) (lf 10403094675)) (lf 31339638497305) (lf 14967070875) (lf 1859795)) (node (lf 84628054252200188107210760) (lf 117111747322053) (lf 141302345474209) (lf 3227907)) (node (lf 24741763391523) (lf 15906480325) (lf 57731273269289) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 53332287348809) (lf 130307497500845)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 136901614182553) (lf 68725987057693) (lf 1693419988264353848)) (node (lf 1269787) (lf 179227241136199) (lf 15369789603) (lf 3195149)) (node (lf 88255274414891845003001860) (lf 16174948557) (lf 132506789404873) (lf 3408201))) (node (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (lf 11879686313) (lf 123709622509781) (lf 62129856716849)) (node (node (lf 99516071190661) (lf 1835104) (lf 99516071190661) (lf 99516071190661)) (lf 68723570810925) (lf 123709890928797) (lf 16980599019)) (node (lf 6936696433977169445004) (lf 99135754527527676485861384) (lf 130307766132901) (lf 3473689)) (node (lf 125906229436549) (lf 14430134419) (lf 9150666052579048063144) (lf 3424597))) (node (node (node (lf 1319053) (lf 125354795368476) (lf 1319053) (lf 1319053)) (lf 103915996881045) (lf 136904298930377) (lf 1007735)) (node (lf 1252047977422446610) (lf 175925887434800) (lf 123710025195735) (lf 1153060609606910172)) (node (lf 53328528777241) (lf 1925325) (lf 9076870068535266394310) (lf 3457321)) (node (lf 1384489) (lf 121510330785989) (lf 68727060930667) (lf 3342687)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (lf 1342097980676988962) (lf 119311441649815) (lf 132507057873069)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 8120639529) (lf 1810525) (lf 8121147479)) (node (lf 119307280507017) (lf 117111478853765) (lf 9445746397716005191840) (lf 3293443)) (node (lf 55528357404707) (lf 8707854109071898083468) (lf 66527500738633) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 3424633) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 48934106505241) (lf 62129856929895)) (node (node (lf 46732801122309) (lf 131955623329876) (lf 46732801122309) (lf 46732801122309)) (lf 16845873307) (lf 68725718491165) (lf 141303956185305)) (node (lf 120407060603027) (lf 15436792007) (lf 1053968771944571042) (lf 3244303)) (node (lf 99517413499043) (lf 1080987069898653896) (lf 128108608430249) (lf 3539273))) (node (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 3557187619) (lf 123709622509769) (lf 13577312605488242360368)) (node (node (lf 117108525670533) (lf 138553766936676) (lf 117108525670533) (lf 117108525670533)) (lf 12685058205) (lf 139103053717709) (lf 2056411)) (node (lf 8117414155484147122316) (lf 128107668906181) (lf 1062977070778040484) (lf 3391773)) (node (lf 8412526040113556504708) (lf 46734814781461) (lf 7315742819) (lf 3359063))) (node (node (node (lf 1712265) (lf 98967321215016) (lf 1712265) (lf 1712265)) (lf 101167217803412) (lf 9150593986187843240136) (lf 1007715)) (node (lf 14429642899) (lf 1441184869865881632) (lf 1843297) (lf 1153060608667254972)) (node (lf 123705863938201) (lf 6241787981) (lf 9076870068535266164902) (lf 3309867)) (node (lf 89462576903014139050622984) (lf 119311307415701) (lf 68726792478765) (lf 3473761)))) (node (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (lf 15772000427) (lf 9076770979996205891734) (lf 139104396091621)) (node (node (lf 29139004465171) (lf 131953475846196) (lf 29139004465171) (lf 29139004465171)) (lf 12416622745) (lf 68725718605909) (lf 16712130775)) (node (lf 119309428007061) (lf 125908377182341) (lf 1859683) (lf 3449251)) (node (lf 55528357437477) (lf 62128917192777) (lf 66528037642281) (lf 3547567))) (node (node (node (lf 1188972293469052932) (lf 3539321) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 3288719401) (lf 53332287332377) (lf 1648378493627318318)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 1548349) (lf 123709890978005) (lf 1153058410315186392)) (node (lf 33537319477269) (lf 48933703852101) (lf 59930162274341) (lf 3490067)) (node (lf 95119098552453) (lf 5704933395) (lf 136904835899593) (lf 3260747))) (node (node (node (lf 1207006484530044932) (lf 131951596797976) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 33538661720085) (lf 119311441666201) (lf 141303419347177)) (node (node (lf 7822122132367603810436) (lf 138553901154406) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16980091037) (lf 9298167940976811344076) (lf 1711436586065690716)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 1062977070777794724) (lf 3326245)) (node (lf 56628003282983) (lf 51132995510293) (lf 109412288176133265261609002) (lf 3490135))) (node (node (node (lf 936845490254872712) (lf 125355600674856) (lf 936845490254872712) (lf 936845490254872712)) (lf 2023609) (lf 9150593986187708924056) (lf 811059)) (node (lf 18143619768329) (lf 55531042054213) (lf 106389051217826615441096736) (lf 141303956250849)) (node (lf 2617548835) (lf 7315497029) (lf 66527500755045) (lf 3178801)) (node (lf 89464347826477860678582280) (lf 972894631594852500) (lf 68727060930637) (lf 3375461)))) (node (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 90673421238059478307602444) (lf 53332287348821) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 16711622809) (lf 68725987057749) (lf 2023639)) (node (lf 7969822190145161576596) (lf 1630279) (lf 7181492323) (lf 3178761)) (node (lf 29140078338053) (lf 123709085556937) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 11342520453) (lf 3391869) (lf 11342520453) (lf 11342520453)) (lf 62125695672361) (lf 66526963769417) (lf 16040935654)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 4094009373) (lf 121510733455517) (lf 1153058409375531192)) (node (lf 85837127663781805736230924) (lf 57729259970569) (lf 13134568224772871192612) (lf 3227927)) (node (lf 125905424130181) (lf 14430150867) (lf 136905372803241) (lf 3211601))) (node (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 11363464594523139899412) (lf 123709622493337) (lf 9445818464107210014896)) (node (node (lf 17044108140563) (lf 1966192) (lf 17044108140563) (lf 17044108140563)) (lf 139100905906333) (lf 53332690034719) (lf 1711436585126035516)) (node (lf 2214846489) (lf 745549) (lf 108203214755541699262988326) (lf 3326247)) (node (lf 127004935774371) (lf 12544200348022960848916) (lf 16846250155) (lf 3277149))) (node (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 14967087323) (lf 2023651)) (node (lf 84626873552489231146975240) (lf 55531042021381) (lf 12986944727638820388896) (lf 141303889133792)) (node (lf 11476967587) (lf 14027432133) (lf 62129454243913) (lf 3391797)) (node (lf 128104447402121) (lf 65427317907527) (lf 68726792429613) (lf 3506533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfca473c24105cd 0x137427c48e9861a 0x129427f48eb892a 0x78410448ed872a) (w 0x6ec00548ef8b52 0xac411248f18356 0x20e43bb42b185a6 0x21043bf47778e56)) (q (w 0x20b247ac82d11e7 0x23e641f88f79082 0x1e0247dc6d90d4a 0x131437348fd8e2e) (w 0x1c1c41387b491ff 0xdaa480c00306c6 0x1f12481c4b90992 0x133c1b549059082))) (q (q (w 0x1c743ca4907897a 0x242e40f87fc9213 0x243e29d890d8f06 0x1c1e00187090e0d) (w 0x18c382883b0e59 0x20c43c747098006 0xba4489c82f1223 0x1ae248bc6a9122b)) (q (w 0x60429749198b7e 0x1400481ca9237 0x794042827c8397 0x10d448b491d8016) (w 0x24864258802923f 0x1ae2491c2a30d71 0x119435d49258532 0x20fa494c29f124f)))) (q (q (q (w 0x24b63c6892b9082 0x1e32497c2e90db6 0x24b417449319082 0x24be0b5892e9267) (w 0x248a49ac4c306d5 0x1c6c3e549378b7e 0x24ee47e88429273 0x186c2a7493d84b6)) (q (w 0x186c0e1854e927f 0x250e17883dc9283 0x20da4a2c5b1127d 0x1e1c35489478e3a) (w 0x252e0d082589293 0x9624a6c05b00ed 0x129c27c494f8326 0x18c389873492a3))) (q (q (w 0x1cd602d82288e27 0x1c7a4a9c0d104e1 0x18c01d872b1072 0x19ee412867a92ab) (w 0xfd2412c4ad0db5 0x1e124abc0b90786 0x178c36c49599272 0x1dfc420874292b7)) (q (w 0x257e1df841092bb 0x96c3c3c71d0f0d 0x258e1e0868892c3 0x15bc4b2c5290c75) (w 0x1bb24b3c1e10ada 0xefc20a496989a6 0x2fc069800a92d7 0x6cc0e3800a92db))))) (q (q (q (q (w 0x25c60b282ee92df 0x1a224b9c831105d 0xa3417649758d96 0x25e60b482ea92ef) (w 0x25ee250816909f1 0x105a4bec0bf04d9 0x21043f5497f877e 0x1af24c1c83f1303)) (q (w 0x261e152898588ca 0x1526357854907ed 0x1e4c3f8c7f30fe1 0xbba4c5c4f91313) (w 0x167c35c498d925a 0x13141fa498f8d2a 0x264e26986ea9323 0xfd24cac5b10d6d))) (q (q (w 0x3c413e4997898e 0x1cb441d87b29333 0x18bc4cdc06306c6 0x212c40b499d8c66) (w 0x1a5c22586ba902f 0x26862968688933f 0x1ada4d1c5270aa5 0x1aea4d2c6950b3e)) (q (w 0x1fea4d3c2990d32 0xf0c04647fb9062 0x26ae05c800a9353 0x1afa4d6c57d0d49) (w 0x108c35349af8de6 0x26ce482882c9363 0x26d623180b90241 0x1af24dbc8f30f19)))) (q (q (q (w 0x189437449b98b6e 0x24c649887f89377 0x13fc4c0c9810f89 0x26fe05b826c937b) (w 0x1d323b8c8410ee1 0xca42b6474d9076 0x1e544a386a49383 0x251e48982ec8f2b)) (q (w 0xf724e1c5890d4a 0x271e21189c58766 0x1a1c29389ab07ed 0x272638b87ec9357) (w 0xdfc18e49cb89fe 0xfd21bfc35b06b2 0x187c37449cd8782 0x27460d5826a939f))) (q (q (w 0x20644e9c8410ff1 0x275e328854113ab 0x1dca4ecc8f70ff1 0x1c743a84773903e) (w 0x276e38c87828ea3 0x1f224eec7f3108d 0x14f24efc7fd103e 0x278e12e89e1921a)) (q (w 0x279628c85770a79 0x9f24f3c1dd0401 0xc342a949e983ba 0x27b640f884493d7) (w 0x27be34a8697065d 0xf7c4f8c6710db5 0x27d648982ee93e7 0x27de194869b082d)))))) (q (q (q (q (q (w 0x1c544fcc82d0d45 0x27f638c883293f7 0x1af24ffc7fd0d4a 0x11ac4d74a0193de) (w 0x281616d826a9407 0x1b9a503c1e1040d 0x82a504c387070a 0x187c3324a0b8492)) (q (w 0x123c3734a0d8492 0x185c2a74a0f8bc6 0x284e4db82609423 0x21043a74a1585de) (w 0x285e0d78a048e9f 0xb6c50cc1af04e1 0x2876291854c9437 0xbba50fc8f50d49))) (q (q (w 0x6b41034a21936e 0x289623686be9447 0x289e12481b90415 0xf72514c6990d79) (w 0x205c4014a2b92b2 0x8240be820a9007 0x27fc4f248178b82 0x28b621486a693ff)) (q (w 0x1b1c517c6c906d5 0x28ce34383f49463 0x1baa51ac5bd0d6d 0x1b2c4724a3785ae) (w 0x134c1df83f49473 0xad251ec0c51477 0x10d43534a3f8426 0x7ec03082229483)))) (q (q (q (w 0x1b34367818306d6 0x60a521c2b50d06 0x15cc3514a4583a2 0x29264fa86a6948f) (w 0x1c54525c78d05d5 0x1ecc1b14a4d8f8a 0x293e4ea86508f67 0x290a4d4c12d1351)) (q (w 0x9ac05d800b0426 0x106a521c1b504e2 0x2f41fc4a518652 0x2956186854c94a7) (w 0x105252bc6730db5 0x1bd44e74a598762 0x210c3e589f294b7 0x1e043c287170e36))) (q (q (w 0x1c6e41887c68e2f 0x1b6c1ef87c79086 0x1c5c12f86730cf2 0x66c46649f3893e) (w 0x166c3554a5d9132 0x2436486825894bf 0x19bc3398a618a7a 0x1aac2c788d094c7)) (q (w 0x96c33c83dc94cb 0x101a533c0a70876 0x121c2744a698766 0x17342e9853894d7) (w 0x7a40bb81d88ba7 0x27dc343856c94db 0x18745174a6f8652 0x28be37786eb0c1a))))) (q (q (q (q (w 0x210a538c5d90c75 0x24ec36c4a739062 0x29de41d870494eb 0x105a53cc5190a75) (w 0xd8a53dc0ed0652 0xfca381c7030f62 0x15323d8c907060e 0x29fe3058a7d8a4a)) (q (w 0xfca540c5dd0d11 0xf142084a838782 0x14a42b34a8589ce 0x183432e4a878c72) (w 0x6fc18b85529513 0xfd428084149517 0x2a361df80b901d6 0x1b24547c31306d5))) (q (q (w 0xefc34483f30d8e 0xc342d085529523 0xf041fc4a938a46 0x1c0441c8738952b) (w 0x81a058c0030162 0x2a5e2dc8739837e 0x4ca54cc8f90db1 0x962099c0870906)) (q (w 0x212c3e74483858e 0x2a6e05382608f9f 0x96254ac4bd1529 0x263436c4a9d91ea) (w 0xe145184a9f82d6 0x1b62517ca2f0dd2 0x96a550c53b0cde 0x16842b64aa391ea)))) (q (q (q (w 0x2a96291869b0652 0x9f2553c4450d55 0xe5c1a24aa981da 0x10fc3554aab8b32) (w 0xe1c0108318955b 0x6fc103854f0aa6 0x85c1134aaf9516 0x24443a24ab185aa)) (q (w 0x40c55ac2e51567 0x1d2255bc27d01ba 0x40c41a8ab98fe6 0x1841144abb8d56) (w 0xd8c38687b6957b 0x7e23dbc7df0e1b 0x2a8c3554abf832a 0x236407689f69583))) (q (q (w 0x1a143d84ac38d1a 0x1a9a3d8ca310d8e 0x160c3544a319546 0x2b1634684391547) (w 0x153a563c0a707b9 0x61412e4ac98b46 0x2b3634688d89597 0x10ec567c0350211)) (q (w 0x2b4e14e888095a3 0x22f256ac5b70d6d 0x90c50a4ad78766 0x2b6e0b38ace95b3) (w 0xf8256ec4590d75 0xbdc4e24adf85ee 0x2b7e2198ade95c3 0x2b8e29e867507b9))))))) (q (q (q (q (q (q (w 0x2b9628c85f50a75 0x2b4573c4a115bd 0x10dc0b5810295d3 0x2bb601681f895d7) (w 0x2bbe17b858b0a81 0x105a578c46d0d79 0x146429c4af381da 0x2bde1d983d895eb)) (q (w 0x1d1a57cc9d30ec5 0x42457dc767103e 0x90c146803503f2 0x1fe45714afd82d6) (w 0x59417447f98f8a 0x1ed63da836295ff 0xf72580c0ef04f9 0x19a4335853d13be))) (q (q (w 0x1fe438a882d0d52 0x1fe61cb84fe8e2b 0x231a488c9110ec9 0x28456d4b038de6) (w 0xa3c4fa8a5e960b 0x2c262ce854e960f 0x1d92585c1c304e1 0x24440fc47659062)) (q (w 0x1aa44d983da9223 0x2472586c68f0766 0x1aaa48ec67d0012 0x2c3e0b489f593ea) (w 0x1caa588c6291579 0x2c4e03187bd1072 0x48238cc7190ecd 0x27f43b34b1581da)))) (q (q (q (w 0x2c5e030822693fb 0x9b258cc5ab0d6d 0x2a743544b1b81a2 0x2c7e065826c963b) (w 0x2c3a583c23d160d 0x2c8622182910482 0x18a591c95d0211 0xa444fa472d8e5a)) (q (w 0x1c743a54b258482 0x1d2e068886a8e3b 0x2c9e12e88f50d55 0x1d12594c2291119) (w 0x27743a447459062 0x2b6e2208ada8e93 0x1ff2595c4410ff1 0x27b636b87fd93da))) (q (q (w 0x18a596c7fd0a71 0xc842af47778eee 0x2cc62dc8552965f 0x2662599c5f111a1) (w 0x2ccc46f4b3583ba 0x2342599c5bf0b72 0x114435d4b378336 0x2cee3e383da9673)) (q (w 0x2a6c3b3c9db0ecd 0x2cf633c83da93b7 0x1dfc3e28b3f84ba 0x2bd617b8af49683) (w 0x9f25a1c28304c1 0x19c41ed4b4583a2 0x16f423386be968f 0x2d2e24f83da9693))))) (q (q (q (q (w 0x148628f85211201 0x170c5a6c04f06b1 0x277c29c4b4f88da 0xecc21082f707ba) (w 0x2d4e3fe853a96a3 0x2d5614580a70211 0xe5c35589cb105d 0x178c2ff8b289397)) (q (w 0x2d5e11e89f49653 0x2d665a587c70db5 0x2d6e20a834b0835 0x1aaa5aec9150d4d) (w 0x2a662c485f11532 0x23de41f88f70d4d 0x2d7e1df844907e9 0x2d6a5b0c4d307e9))) (q (q (w 0x257412d4b5b877e 0x2ad40834b638212 0x66c2c681f8956b 0x1aec2de86fc96cb) (w 0xb341384b678d7a 0x21ac521888c96d3 0xaf416182c11136 0xa8c35e4a43856e)) (q (w 0x3fe4ae80fe96d7 0x1eec1b14b6d84b6 0x2dbe25386da8f77 0xfe41fd83bf08e9) (w 0x2cf45184b7189a6 0x20b442087c5015a 0x2b44594b738d4e 0x25664ac83da96eb)))) (q (q (q (w 0xa8c1344b7784b6 0x22f434b896a96f3 0x107421984271166 0x10641e284e892d7) (w 0xe3426b4b7b882e 0xe360a581470902 0x1e92240c9c90fa5 0x26cc1ec47d38f9e)) (q (w 0x1c8e41387229393 0x206a5bec0dd0811 0x1a8a5bfc82f1062 0x1e725c0c68f0b12) (w 0x1c04001479d904e 0x5b40a84b839072 0x13742024b8580b6 0x295c5184b878772))) (q (q (w 0x93402682089713 0x2e3610981829717 0x2e3e0d482130445 0x2e4606e84db0829) (w 0x2e4e33688f714ad 0x29ce3c08a730db5 0x1b6a5cac25b0cce 0x23e45c44b9791ee)) (q (w 0x29cc12d4b898d4e 0x2e243368b9494e7 0x19b43358b769713 0x1ce60238738972b) (w 0x1a925ccc5b30a99 0x199c36d4b9b8b2e 0x20c441688430d4e 0x253c3bf87811082)))))) (q (q (q (q (q (w 0x1dfe16382891726 0x135a3c0c3970ca1 0xecc20444d786d2 0x1b6c33883d89727) (w 0x210442187c5173b 0x1f16417882d1062 0x1f2e3e589dd0dbd 0x20aa417c8f70dbd)) (q (w 0x3b409148f78f9e 0x21c42c288a293bb 0x166c2c18878973f 0xa245cd4b9f973e) (w 0xe141c083529743 0xe2c2ec836a9747 0x20fa5d2c6630cca 0xecc1ed483f93f6))) (q (q (w 0x6e4291855093f7 0x19d41e7853c8aa3 0x2e9e1788556879f 0xecc21189c90d4d) (w 0x198631086609393 0x25325d4c05b028d 0x10f4428494d875a 0x20443984bab886a)) (q (w 0x2eb6016811c8e63 0x10625d7c7030f31 0x10625d8c69b0652 0x155a209c4130d02) (w 0x2ece30d84198372 0x2ed627a83330809 0x155a5dbc3cf07b1 0x2eee1788bb98c36)))) (q (q (q (w 0x2ef6346857d0d45 0x19b4335895904b9 0x2d04420882d0d4e 0x2d060cd88ca9083) (w 0x1b5a420c0a71081 0x13c09248f991f2 0x95c5768124977f 0x3b42094bc1811e)) (q (w 0x2f164168a469787 0x210259dcb3b0db5 0x24ec1304841887a 0x2cf412d4bc78db6) (w 0x2f2642186da967b 0x19ea4a6c04b1299 0x166c354467b9096 0x14ec33b825c9797))) (q (q (w 0x1c0441c8754979b 0x14ea380c003034a 0x242c2a04bcf8cee 0x37420b4bd19066) (w 0x2f5601f820097a7 0x362382c7050005 0x1c1a06cc087004a 0x2f5e128824f0332)) (q (w 0x29de0018a770e79 0x2d32398c73100c5 0xca42b34b4d8652 0x2d1c36d4bd98d36) (w 0x4ce0a2813297b7 0x289a5a4c6f71691 0x15dc53c4a278b6a 0x2ac630a8ab097bb))))) (q (q (q (q (w 0x2e2a2a8c5a30aa1 0x1a3c4d84b8b8b82 0x29be34d8a6e97bf 0x2a325aac43d16a9) (w 0xafc5904a8d88be 0x272e2ca89ca9643 0x2c12586c4231619 0x166457e4b058866)) (q (w 0x95612a8bc095fb 0x18ea5dac4271769 0xa5e0c5d90ca6 0x1c2c00147118e22) (w 0xe38780028e17 0x18a387c72f00c5 0x1ccc031472b8e56 0x20e39b808280c7))) (q (q (w 0xd8a0bdc75302f5 0x202c2eb43638f72 0x1a4e41486928baf 0x1eaa2ebc84b0bad) (w 0x207c403472f903e 0x1cde40f881c8e67 0x1eb20bdc81f02f5 0x1fcc3eb47538fe6)) (q (w 0x20e3f980828f57 0x1dd23d4c8310f51 0x1e5c3b547758f2e 0x1db641c876c8ed7) (w 0x1c9a395c8390e55 0x20ec3cd47279076 0x1e6e41d87da8f2f 0x1eca382c83b0e09)))) (q (q (q (w 0x209c3d047ad9076 0x1cee413873a8f43 0x1d6a39fc8270e7d 0x2044385475b904e) (w 0x1c963f287248e17 0x18a001c7e50005 0x1f941b140638fca 0x1ca63c4872886c7)) (q (w 0x1d7a3abc7890ead 0x1e24388475f8f12 0x1e2622b8ac28e23 0x2bf23d9c43f1395) (w 0x1a744b347b98882 0x1f6e307836a8faf 0x17f40d247e5844a 0x2e0c38387550f6a))) (q (q (w 0x1d5610b836a834b 0x15ae2b5867f0add 0x126c25786c30f69 0x1da3f9c6df0db2) (w 0x78c0054807807e 0xe1c1fc480b959a 0x94438348118716 0x1494344481d849e)) (q (w 0x105434d832c903f 0x111445448278826 0x10a445e482990ba 0x1b3c2464831918e) (w 0x217422188c69073 0x212e1d580769077 0xc5c014862b0451 0x259e024811a8c57)))))))) (q (q (q (q (q (q (q (w 0x8024e5c0b901d2 0x7740248ac3848e 0x1c4c3f34afd8352 0x1cd6169873497c3) (w 0x2f8e11d85e71335 0x88a5f2c68507e9 0x7e25f3c2d300b6 0x169435b4be9832e)) (q (w 0x2fb634a86f117d7 0xc625f7cab30211 0x2fc62a9854f070e 0x19425f9c59f0a46) (w 0x65c5724bf58482 0x2fde11f865095cb 0x2fe601a84411555 0xd5252cc4db14b1))) (q (q (w 0x178c3284bfb8652 0xd1c1eb84fe97fb 0xd42cc839715a2 0x1ae21ebc16b086e) (w 0x2c625ffc6f10b4a 0xe544cd4c018d2a 0x301605d826c9807 0x9aa603c72f0e8d)) (q (w 0x115435b4c09835e 0x30362fa8aee9817 0x253a607c0a704b5 0x1eba608c78d11e6) (w 0xedc1ed4c138ed6 0x222c30e836a982b 0xd42cc81f8982f 0x306e2f186ee9833)))) (q (q (q (w 0x15a260ec61f0ddd 0xbdc5714c1f8b56 0x14642af4c218b26 0x30962d586bc9847) (w 0x12743dd4c2788aa 0xbdc29e4c298922 0x17d41cb89d69857 0x2bc48049d7847e)) (q (w 0x18ec2b34c2d8136 0x30c614c826a985f 0x1ea43a2828d07ad 0xf5e3c987f10f1e) (w 0x153a619c2990d79 0xf6a61ac5230b3e 0x30de21b80a10942 0x1042410c7f11041))) (q (q (w 0x5f40f24c3989d2 0xbb261ec27d1877 0xa34121816b07ae 0x9f404280f0987f) (w 0x23c06e81049883 0x6140e8826f04fa 0x14ea621c1f903ee 0x277c29d4c45832e)) (q (w 0x241456f4c47832e 0x274c3d34c498e86 0x31361a1853d1897 0x2842508c491609) (w 0xe6c38187bc960b 0x14642bd853a9893 0x31460c98a14989f 0x257654d895d15a1))))) (q (q (q (q (w 0x2b1a629c40f04f9 0x1e1c49c825d0cf2 0x315629e88010ffe 0x96262bc2dd0dd5) (w 0x18443764c59936e 0x7442b44c5b8d8e 0x317629d81f10a2e 0x317e18485a10a99)) (q (w 0xf6a5ccc3091731 0x14ea630c3b50922 0x76a631c5e50a36 0x115435e475b8eb6) (w 0x2b52633c5b718cb 0x119c6124c6988ce 0x31b657c81f298d7 0xa340b583d705dd))) (q (q (w 0x70413443d78486 0x2ce634b8b3898df 0x1eb2638c2f10055 0x31ce631854105fa) (w 0x62c28e83cf0cf5 0xed423d83da98eb 0x57c0ab810298ef 0x31ee31286ec98f3)) (q (w 0x31fe4468c7d91a2 0x2a09cc13907b5 0xdd41ee4c818176 0x6c0fc4c8387b6) (w 0x251c3554c85805e 0x232a4a3c5970486 0xb744304c878c4a 0xdb41f04c8985b6)))) (q (q (q (w 0x1bd44634c8b86de 0x13e2647c8df191b 0x18c43da4c9189be 0x324e38287070e5a) (w 0x325605d80cd0015 0x14ea64bc16905d1 0x20743da418b8316 0x222c30b88889933)) (q (w 0x326e3478a689117 0xdaa643c61f190d 0x18a41b54c9d8c46 0x328606e8b44993f) (w 0x185c3734ca383ea 0x329e1788554994b 0x8bc654cb130731 0x1eb2655c64d0ca2))) (q (q (w 0x31ce6318c730be6 0xaa656c1d70ab9 0x6740fc4caf80be 0x149c2aa4cb1805e) (w 0x2afa65ac3191967 0x1f3c2044abf805e 0x32e6317855a996f 0x1a22528c69b14a1)) (q (w 0x244c1734cbb878a 0x32fe0478942997b 0x330629185a10a9d 0xc0a0c5c51d0315) (w 0x17dc36b4c85990a 0x1edc2584cc38952 0x223416c886a8963 0x33161b1880c8f6f)))))) (q (q (q (q (q (w 0x17344cd46058c0a 0xbfc0ce8ae2998f 0x1c1a571c9d3120a 0x157a664c7b50a3a) (w 0x146c29c4ccb8cea 0x8bc11681f0999b 0x54c0ab84f8999f 0x334628d8c4482a7)) (q (w 0xe6a669c24305cd 0x127c27f83d906da 0x148c4a04cd582d6 0x336611e8a9e99af) (w 0x22f41d4844f0a29 0x2e5a66dc8c71152 0x1c6c1ec4cdd893e 0x1a3c66d4cdf9086))) (q (q (w 0x337621a8cdc99b7 0xd4c31c830906d5 0x113c1948567150a 0x22a445e85230752) (w 0xc26345868f159a 0x2d2a497c49f125d 0x6bc6404ce1886e 0x3206618826d0382)) (q (w 0xe544ce4ce38532 0x27ea4cec6510c9a 0x90c4b849fb884a 0x339639787c892e3) (w 0x9c2673c29904dd 0x2712674c2d90176 0xf1c4fb49c5884a 0x1a646194ceb81de)))) (q (q (q (w 0x2184602800a9867 0x319e34b8c6699db 0x33be2db84671865 0xed424b8cdf0db5) (w 0x2840b28ad099bf 0x119c28a4cf1851a 0x2502679c6f70752 0x19d41ec49418a4e)) (q (w 0x33d617b85930a72 0x1ada492c6991249 0x311267bc69708a2 0x6743884cf98bfe) (w 0xedc1e787bb18ea 0x17f42f586790cd6 0x2b7c67a8cdf07b2 0x1c6c41e82f70b26))) (q (q (w 0x127c36d88430ff6 0xbcc4cd4c758866 0x337e21983e118c2 0x33ee0e182d91861) (w 0x339c0e8818503dd 0x33fe0478cfd84fa 0xa64083810901ba 0x24ee49d82589a03)) (q (w 0x17c40cd8d038db2 0x242c42286d89a0b 0x342667c85ff1a0f 0x156a640c2d91901) (w 0x153432e85170c5a 0xd0c1a282f10722 0x342e2c383210d22 0x1fb2686c7370ca1))))) (q (q (q (q (w 0x1e346694d0f8e8a 0x344e54d88f31a23 0x345e1468d158336 0xfda4c6c98d0dbd) (w 0xc342a98d198d0e 0x92c1d386609a37 0x38c07087088cc3 0x86610c81829a3b)) (q (w 0x347e34f80ed12fd 0x34861dc83bb1201 0x3342691c29704f9 0x2740844cd18bda) (w 0xe8c28a402f805e 0x9c18d409d8986 0x96a692c3f50747 0x2e4427c4d27943e))) (q (q (w 0x2e4655c87f10206 0x97262ac19b18a9 0x19dc33a8d299456 0x3156143819b18aa) (w 0xd52695c7330f21 0x24145334d2d85e2 0xb341354a6791e6 0x190c1a04d2f836a)) (q (w 0x1f24490872f0ab6 0xc845a889c50f86 0xbdc28c843b0d22 0x16942de832c9a63) (w 0x34a2699c6f70d6e 0x972694c013002a 0x6c5634d358346 0x1d0c479890504ba)))) (q (q (q (w 0x34a60518d290212 0x2854177801317dd 0xa8c6974bef8146 0x1a5c225895e9a6f) (w 0x34ee39b87909a73 0x170c5b54d3d8ca2 0x36e0b680da96d7 0x2c3a69fc1230242)) (q (w 0x16d45084d418852 0x350e3658ca49423 0x161c488c91105dd 0x148c2b64d45806a) (w 0x3526490855e9a8f 0x352e0d881c50015 0x353614682431831 0x19423f7c72f0fdd))) (q (q (w 0x41a410c4ff1042 0x164c01a81f915f6 0x35463c782e49a9f 0x1ba451786830a99) (w 0xfbc35e4a2f8c2e 0x19fe2a785570cfe 0x2cd26a9c1670205 0x119c35b4d55852a)) (q (w 0x10cc0b488209aaf 0x266a410c4a1072e 0x29c62a4d5986e2 0x356e3b38c1898ab) (w 0x30624efc9df07b1 0x1a5c6054d5d847e 0xd0c0f4855e9817 0x274c39787330a7a))))))) (q (q (q (q (q (q (w 0x156a0f4c7d10faa 0x5ac4bb48039006 0x357e48283da92ef 0x2c6634a84611631) (w 0x96a6b0c5f50c99 0x16643274d63936e 0x200c3274d65872e 0x1a542d686b89acf)) (q (w 0x35ae190855a9ad3 0x7a62bc851903d1 0x30b26b6c0290631 0x313a616c491093a) (w 0x27c56d4c4f8336 0x302e2de8c0a9adf 0x156a4aec0a712b9 0x12f41fa4d719242))) (q (q (w 0xfdc01081209ae7 0x14a43444d758192 0x35e633a855a9aef 0xfca6bdc0c304d9) (w 0x6e461a4d7d877e 0x156c49087a49aff 0xecc2024d818682 0x26064c083d89b07)) (q (w 0x15326bfc6251afd 0xb741364d8585e2 0x30d46b6854c9b0f 0x36260da8a049adb) (w 0x7e26c5c19303f1 0x1d943a2810904ae 0x1fb448482ef04af 0xe5c27e4d8d8fea)))) (q (q (q (w 0x1bac32b86ec9b1f 0x364616082e68caf 0x355a6c9c2f10a71 0x640584d578b7a) (w 0x365e3fe86de9b2b 0x9b40c282b70a76 0x1a8a6ccc29919ce 0x19a433788f991f2)) (q (w 0x36761528af09b37 0x10126cfc48f0db5 0xc841a244818902 0x1ec0724da18afe) (w 0xc843198d669b47 0x276c6a64d678afe 0x11542e186bc93b7 0x357e6af87ea9b4b))) (q (q (w 0x15ba6d3cce5068d 0x24c41754da98b5a 0x16e40dc82029b57 0x36be48482e89b5b) (w 0x36c61d980a71695 0x2d661d9849f16b1 0x2f5e1308bd704b5 0x1b626d9c4610d79)) (q (w 0x2f8c4cd8db58d86 0x179c6da4be38476 0x36de2e18db29b6b 0x36e62c086330c9d) (w 0x9826ddc3e50d11 0xfec0c28dbd811e 0x9826dfc30d1526 0x6141788a2b9456))))) (q (q (q (q (w 0x37062918cc10a9a 0x370e2c6819b03e1 0x66c2a08a631a0d 0x23c0924dc58502) (w 0x37260e885609b8f 0x1ed26e5c2f718a9 0x19c44ac4dcd8bd6 0x29c52b86db181e)) (q (w 0x1e1c38d8b3c92b3 0x29c4ac88491086 0x373e0c28bba92b3 0x1b5a6e8c5b10d71) (w 0x35a26e9c5390cde 0x16e435c4dd5853a 0x376634c829d1baf 0x29e62f8819b14f1))) (q (q (w 0x274c6edcbcf04b1 0x66c5b2876311e6 0x24241734ddd8be2 0x2074049825a9bbf) (w 0x1cb438787051bc3 0x28d62308a349bc7 0x9646f2c0a31039 0x123c1fa4de79686)) (q (w 0xa7448c4de9811e 0x1a644944deb8d32 0x2c8e5918b429253 0x37b6141809f02ca) (w 0x14e207fc0ff1685 0x1ccc3e44def8cde 0x266a6f9c55f1be3 0x13d26fac4e109ba)))) (q (q (q (w 0x24ac3e844818902 0x1a542cf86bc9bef 0xbdc5318c749bf3 0x2faa6fdc5930336) (w 0x124c3da4beb8d2a 0x37f636d86d906f6 0x124c6ffc6c50db5 0x380e2dc86bc9c03)) (q (w 0x1b145c38df70db5 0x14e462583409bef 0x381634b8da49897 0x1c12703c0c507f5) (w 0x33da704c095014a 0x11fc5d24e0b8dee 0x1ac0368cf30a26 0x119c37b83a906b6))) (q (q (w 0x33542708b12974b 0x10dc24f84f89627 0xbc41d883d899e7 0x383e0b58cf29c1b) (w 0x1b6a708c1850aa5 0x138a6f4c25b1bd2 0x27c46704e138fc2 0x27c64958905093e)) (q (w 0x1b62670c16b05dd 0xfd22f7c6c30bde 0x1af270ac3bf0896 0x27643544e178896) (w 0x1a342c286a49c33 0x38761948d1e9c37 0xc1270fcdef0db1 0x92455e4e21802a)))))) (q (q (q (q (q (w 0x18e429485689c47 0x18e42948bd89c4b 0x135430e86ec97b3 0x335e2ce8cd69c4f) (w 0x912714c59d1439 0x6443834e2b8342 0x38ae0cd8e2a9c5b 0x38be12c86770a79)) (q (w 0x1c14718c09704b5 0x38ce0c881a3103a 0x16440cd8a9d0d49 0x157271ac6690cee) (w 0x982116c22d0456 0xfcc04782f113c2 0x93410449e187ea 0x38e614d81e11c6f))) (q (q (w 0x1a9a71dc29b11dd 0x23cc4b9825b0cda 0x281a71ec78d0f1e 0x12845b94a078536) (w 0x38fe15d8285086a 0xc02720c9d90a75 0x1aa2721cb830f32 0x1b62722c1f113fa)) (q (w 0x6842ff84830ce6 0x126c2578dcc9c8f 0x93c52b87070db2 0x96404b80a90ce6) (w 0x37fa6e6c2c904c2 0x110c5c44dff8936 0x129c164828b013e 0x1a7c226897e9c93)))) (q (q (q (w 0x3a44da4e4b81da 0x332628d8cc89c9b 0x19b433b8e410d51 0xf7433a85389c9f) (w 0x1b0c2f586d89ca3 0x944049825c9ca7 0xb644a94e558336 0x39665a386d69caf)) (q (w 0x123272dc0ad1619 0x9aa043c3c9010e 0x110408443c98366 0xca42b74e5d806a) (w 0xb9a2b7c69b0b5e 0x1af272fc2430502 0x397a730c6950b5a 0x123c5bb4e63857a))) (q (q (w 0x28be5178ca5056e 0x24ac12c86730db9 0x31ac37e4e6591e6 0x16b43eb832b05a2) (w 0x21413680ef1ad2 0x399e0f0827d049a 0x1fc429f833909fd 0x1b7c42188470ff6)) (q (w 0x59c25385ff1b32 0x234444688e51152 0x1bdc435885d118e 0x145c026832b0fae) (w 0x107415682d10d12 0x6f40c2808b0d7a 0x9b47338209056e 0x3bc0428ce7036a))))) (q (q (q (q (w 0x78413e8d6901d2 0xd2c19543398b5a 0x399e0d5800a8697 0x266408788f1140d) (w 0x78413e85ad0d7a 0x93401f88ee9cd3 0x15b429587d70016 0x9f419c8e69081e)) (q (w 0xce62d686bd03c2 0x15b4295803f0015 0x226a207c1e10b5a 0x234445488b315d2) (w 0x784629840e95d3 0x2a734c5ad0d7a 0x36a2735c1bf035a 0x15b2736c1e118a6))) (q (q (w 0x19540f0896518a6 0x35a40f08e690412 0x2c042d686bd1cda 0x2a0431d4c5383c2) (w 0x22e13e808b12ca 0x59c540c28305d1 0x27c08087450f1e 0x226c42e82bb02ce)) (q (w 0x80c0c28dec8203 0x40442888910576 0x934477802d10d6 0x10746b4808b0dee) (w 0x37419c85ad0d7a 0x4060f0827d01d2 0x81c1048247039d 0x36a42b4834b0a46)))) (q (q (q (w 0x78400280090202 0x314c19c85ad0d7a 0xcac23689988203 0xce60f08da9039f) (w 0x259420786550411 0x35a40f085ad0aca 0xd2c0e7856c8697 0x16b435e833903c2)) (q (w 0x81a080cc530202 0x372a0e7c20300da 0x27ea19cc43b0b26 0xa0c426440f895a) (w 0x127c36d484d8502 0x47c00e812290a3 0x314e0f1827c92cb 0x4224c8c4471321))) (q (q (w 0xfea6e5c0a30062 0x3972734c0c508c6 0x175a737c16b051a 0x82a601cc030c8e) (w 0x39ce2e18e71809a 0x157273ac04f0415 0x18fa2aec5190aea 0x198e33286630bb2)) (q (w 0x1bf273bc2d904d1 0x39e635e86b908ce 0x39ee15b808f16b1 0x39ca73ec2831135) (w 0x13e2739c23104fe 0x15d429d4d5f9abe 0x3a062f88e7f8a32 0x3a0e42e89251cf9))))))))) (q (q (q (q (q (q (q (q (w 0x2fc0054e858b86 0x2172744c3f51d0f 0x9044464e8b9cfa 0x3a2c73981b51d1b) (w 0x237c37888e49d1f 0x1fc45898cf29d23 0x1b7c42188470e36 0x17fc11983b3093e)) (q (w 0xb8c748888d1166 0x36dc19888c705c2 0x10740da827f0d32 0x23442e18c3308ce) (w 0x369474788bd037a 0x217474286991d16 0x22f2170c27f1ce6 0x2c4e13f82e39c0a))) (q (q (w 0x107c6738e7b1861 0x212448482ea99e7 0x22342ff82c10dbe 0x5ac0de81b511a2) (w 0xdcc6244da5893e 0x21ac27f8751027e 0x2d2c16787eb0f9a 0x1b1404782b713e2)) (q (w 0x33cc6738c310d86 0x22cc1d9849f1b4a 0x1a640b5842b1b6e 0x9fc5a4885d118e) (w 0x3a4458982e10662 0x2c4e2e1892511be 0x219a5a4c1bb16f1 0x29325bcc00b0176)))) (q (q (q (w 0x2ec4358c37057e 0x6ec0da800b111a 0xb44618826d0356 0x9fc0b586991cf2) (w 0x2c4c32082e10b86 0x119c5b542e18766 0xb861708699118e 0x28425687cb07b5)) (q (w 0x2936167826c8f97 0xb8613f82e105c5 0xb8434c8db71165 0x3345a442e184fe) (w 0x2c4e4be88f085c7 0x357a4d7c467135d 0x21725a4c1690942 0x6fc10542e185c2))) (q (q (w 0x2240784cf3808e 0x3c60f0827c8113 0x217414182e11135 0x332e665840885c3) (w 0x2a2c067868707f1 0xfc0db820a9abf 0x341c7404da5848e 0x260c36f4e738be2)) (q (w 0x260e0b384a709fe 0xfdc1fa83850635 0x123c6cb85389cf7 0x3a161fb83f505e2) (w 0x3a3e26884bf06d5 0x2a2c18b8d5f0a4a 0x24144958b9c9abf 0x3a46478826e973b))))) (q (q (q (q (w 0x365c57a4e938786 0x200c3254e95893e 0x11041cb89829007 0x3a5e0508d309307) (w 0x1a223d5c7ab0ffd 0x3345bc4e998796 0xaf44274b7990ce 0x16fc741484f90b6)) (q (w 0xbd417d89009d07 0x6ec0698ce69d37 0x3a7e7298dfc9d3b 0x2cbe2bc8519165d) (w 0x3a86169812d029d 0x39b634c8e6d0d79 0x6ec673801d0415 0xf1c077841a9d47))) (q (q (w 0x6ac0ee81ce9d4b 0x1fac04789f09d4f 0x29ac707808d1486 0x7841968ea509b6) (w 0x2c1e380ef04fa 0x9347514a43918e 0x9fc73e8ea71486 0x3a0c37b85bf05c2)) (q (w 0x1bc4472869910ba 0x9fc70b88b31d06 0x1a22521c6990b7e 0xab61b3891b055a) (w 0xda4367891b12c5 0x136615684d89237 0x13641fc82ad0635 0x40400583c31236)))) (q (q (q (w 0x9b40de82cf0d32 0x1bdc3788e8719ce 0x3a9c2388e9d04fe 0x16fc170827f1866) (w 0xab65218e830dee 0x80a26cc92b0dbd 0x246e0f0856b0caa 0x308a521c0091669)) (q (w 0xab473e4b358af2 0x1a5c70b42ad90ba 0x385e0e8856c9847 0x12844de80a115cd) (w 0xe8c1f949bd82ce 0x30e41b2847f1c2a 0x16e42d6832d1a72 0x1a6461183bf0896))) (q (q (w 0x6842fa8e7e95cf 0x369e6d383d89d07 0xfd401380850015 0x36ec2a64e8787e6) (w 0x159c61785dd0bb2 0x36ee29184710656 0x30bc1b385d91ad9 0x26626b6c5230ace)) (q (w 0x3a762b5808b8116 0x145c33a89430aa5 0x3a8e30886e89287 0x29f26a3c5a31a8d) (w 0x1ce253ec30d0b76 0x6dc5ea47398b76 0x2dec1df847697ab 0x1a746a3441b8836)))))) (q (q (q (q (q (w 0x35e42044ea783c2 0x22c26bcc7cf1242 0x10cc42c88bb1a3e 0x216620e8441084e) (w 0x22c616f86150ddd 0x22ee28c85790a75 0x2a4b8c28d12e1 0xb8e60289d105c6)) (q (w 0x1d14118878f05d9 0x1340b58aeb0412 0x54268fc27d01ba 0x1cc0a6820b01b2) (w 0x1341ab806900ea 0xbc4472848f05ae 0x2b1c6d883db10d6 0xf342e18253186e))) (q (q (w 0x3cc1d98425014e 0x15d429e4069853a 0x34a400a88d10cee 0x82c4aa81b9030a) (w 0xae4118823b111a 0x10dc0f38a8105da 0x239206cc02d02d6 0x1bc454d8d29857a)) (q (w 0x9341058663030a 0xb406c88df075a 0x242c081810901c6 0x1f2448487870e3a) (w 0xecc19780690f9a 0x236421b833107fa 0xa7434c8d1f03c2 0x170c07982e1014e)))) (q (q (q (w 0xaf44ac406982d6 0x319445e40d9893e 0x1a6414e85c300d2 0x198e006800a80d3) (w 0x300a06cc43701b1 0x68c29e46498c92 0x1bdc35f4c0385f6 0x16c44684c658b7e)) (q (w 0xe5c2bf83409a3f 0x3aa618683f69b63 0xad2755c0110161 0x6ec1374ead842e) (w 0x3ac61bf8eaf818e 0x482759c5b111bd 0xf7406e802d011e 0x1d4c49c84090686))) (q (q (w 0x14f43fb87ff0f9e 0xecc28c857905ee 0xf7275ac4210642 0x108417b855f1be2) (w 0x37c628c83b30642 0x2b408f816f10d5 0xae44464eb7811e 0x3aee3b382589d73)) (q (w 0x23424e7c6f1139d 0xc8c65c4ebd8b6e 0xedc38887a30f76 0x16c4254cb9876a) (w 0xae463f88e49097 0x2a75fc2b7057a 0x52c02f8ec1825a 0x222a761c2d302a2))))) (q (q (q (q (w 0x185464f488b990e 0x38a630b8e28990f 0x3a925ecc5a717b1 0x1a7c5804ea58d3e) (w 0x305e6438c169603 0x31aa64dc4231935 0x18645cc4c6b8d2a 0x317e2918c5e9733)) (q (w 0x355a6d4c6951b51 0x148c5844d578dee 0x2bce34f8af29613 0x33ca080c29d0201) (w 0xa747304cf38b76 0x2bd62bc8af49d8b 0x24725eac24717a9 0x16f45d2491d800a))) (q (q (w 0x3b1e3478a2c974b 0x36e2711c6211c45 0xa7473642398472 0x39561438e549b73) (w 0x2aba53dc45714f5 0xa6c57e47398e72 0x2bf634f8c38955f 0x34c24a3c28f128d)) (q (w 0x246aa4c398afe 0x355615d8dec9a63 0x29e24aec28712b9 0x107c5ac4a798b02) (w 0x26f621d89bc96b3 0x3a1a6f6c5751d2d 0x1a446bc4e6d8d0e 0x309e34d8c269af3)))) (q (q (q (w 0x2fba4e5c29b1395 0x1a446b34bef8506 0x276e14189da9acf 0x3ad2743c5791d29) (w 0x8c3154e958d22 0x18ae2cc89d68047 0x95a4ebc5a91c71 0x1a646804257850e)) (q (w 0x37062d08dc09a03 0x86271cc28d1bbd 0x1a7408042198a5a 0x26461df89908203) (w 0x36e2699c9ef1a65 0x1a7c53d4db98b5a 0x272634789c894f7 0x18aa011c3150045))) (q (q (w 0x16346ee462b832e 0x371615e8dc49bbb 0x33526b6c6951ad9 0x6844464cd5886e) (w 0x3a5e2f1861f0a76 0x3ad636584bd0dcd 0x295418684631a31 0x3b2e68c854c9d93)) (q (w 0x1532766c6990d6d 0x4c441c4ecf8d0e 0xecc20f8b769073 0x1782768c4a1015a) (w 0x3b4e10b860f0c72 0x2bb276ac131029d 0xbc4332835d0462 0x242c627853d0bc6))))))) (q (q (q (q (q (q (w 0x15ec28c819b0e32 0x2bb62c98be88ccb 0x2e325f4ce8f07e9 0x2bba5c6c52b0352) (w 0x7040054ed795f2 0x1d946a84ed9835e 0x1d946a688a69aa3 0x25dc470878f08c2)) (q (w 0x216c4628243128e 0x23740ac8b8502e2 0x38646224edb883a 0x6243834edd8a32) (w 0x16f46d94edf8332 0x29360618a4c9dc3 0x12b41d984211675 0x2ab61478aac9dc7))) (q (q (w 0x2d0c12c8de51d3d 0x379615e88f31256 0x17f4772c4a30dbd 0x379e15e8de69dcf) (w 0x3ba6398874101cd 0x153a0d2c19b0349 0x1b3415a4eeb8c16 0x2cfe4828b3e9ddb)) (q (w 0x3966482892b1cb1 0x8a2409c0631025 0x180c3da4eef80be 0x3bce098814c9de3) (w 0x3bd617b84391ca1 0x23e624f843511f1 0x1a8a77bc1c31cad 0x1c1c6fe4ef98aee)))) (q (q (q (w 0x18aa77dc5ef031a 0xec41ed462b85ee 0x3bfe36586ea9dfb 0x19a45cd4f01899a) (w 0x165c3fd89730a76 0x2a9c4fe8c189e07 0x25460a49fd8b2e 0x2960528ae2812b)) (q (w 0x97260ac0a707b5 0x11844744f059c9e 0x4c43678a3e9e0f 0x1b243764a3f85a6) (w 0x2072784c2df0c4a 0x295c12d4f0b8152 0x135a786c8f31256 0x19c0a744d786ce))) (q (q (w 0x199c36c4f0f8296 0x1ba41c586ea9e23 0x3c561518d689e27 0x3c5e22c846d0655) (w 0x3c6604f81651429 0x3c6e18780cf07ed 0x3c7618384d107e5 0xaf450a816b10b9)) (q (w 0x229c3dc88dc9e3f 0x226a3dcc87f10b6 0x15023dcc7b91e3e 0x164c45248a78be2) (w 0x16644504f1f9196 0x1a2278fcf1f0b1a 0x5341598f218d32 0x2c5c112818100e2))))) (q (q (q (q (w 0xc6c1c383850712 0x2c5e10982d3000e 0x13440a28eed06d5 0xb4c73d8b1707e6) (w 0x5161098007147e 0x1554268861306d5 0x2c5e29381b107e6 0x184c791c05b044d)) (q (w 0x6c458b831306d6 0x84c51f82d3028a 0x21ec2ba8878828b 0x16344694b1790ee) (w 0x16044654f258af6 0x2c5e58b8f251192 0xdac29686cd1e41 0x3c7651f81451e3a))) (q (q (w 0x395a790c62706d5 0x18843f24f25835e 0x5f45f347e5844a 0x3c9e10980091332) (w 0x1bb2794c61506d5 0x1b2c795c4d3190e 0x2342796ca3f05a6 0xbb43c689d31d02)) (q (w 0x3772740c8df0486 0x215415e8243006a 0x228c44a88c911a6 0x50476d88559d02) (w 0x3bb403b81590286 0x28fc169836b075e 0x6c40c2805b1e4a 0x23921d7c21317ce)))) (q (q (q (w 0xe0c03b815910aa 0xcac2b68881075e 0x1adc35c844b04fe 0x5f40d881810dfa) (w 0x2f9c11287e5030a 0x28fc169805100b6 0x1a647928213000e 0x6a45f340519e5a)) (q (w 0x1461098051075f 0xcaa1d7c213075d 0x1a2442ac571077e 0x21525f3c6cd0bb2) (w 0x310242ac68914e2 0x3c741fc844b0d6a 0xe1c42a86990d0a 0x17245f3836b09a2))) (q (q (w 0x1f942a3817d0302 0x1441d782250446 0x1a641098a3f05a6 0x213c173405180b6) (w 0x184c790438782d6 0x3bb4268836a8a8f 0x84c51f82d3029a 0xe1e1c382ec909f)) (q (w 0x29c61df844b1e39 0x2172426c84d1135 0x1d1445488811cde 0x21341c34be78f1e) (w 0x2152426c8c717ce 0xdaa5f3c52b03c6 0x86404786871022 0x1ae4139884d0306)))))) (q (q (q (q (q (w 0x151c37e8be70b92 0x1a647928a3f0442 0xacc10982311e5a 0x1c4427824b048e) (w 0x22a210cc05100b6 0x237c3278811872e 0x1adc2f085730c5a 0x54426883e306d6)) (q (w 0x1ee43c8808f0e6e 0x231c4cc827f070e 0x28fc34480090dfa 0x29c479686991e4a) (w 0x92c12382b30462 0x6140288071109e 0x864113818102fa 0x146169805b0426))) (q (q (w 0x28fc10cc24b0fc9 0x1ee610982d300b6 0x1e32426c6fd1251 0x2f9e15e82e71cca) (w 0x3cb402887b91099 0x274c53c88d080a3 0x23946eece630f1a 0x220446f88d91136)) (q (w 0x88c0be88549ccb 0x143276dc213044a 0x13b476d807100ea 0x6c42a382269db7) (w 0x1a6476d8e649e43 0x1a1c2638a711e5a 0x16c7908f250f72 0x14422e81450d0a)))) (q (q (q (w 0x1461698a3f0426 0x1440a2c247171d 0x60a028c2d300b6 0x36dc0d48b8f03f6) (w 0xf9c0a841fb8426 0xcbc1aa8b8f87d6 0x1d41398db30b56 0x88c0c1807100da)) (q (w 0x1a1c109805b14e2 0x1a6402884611e3a 0x16ac1974e6585a6 0x2e3c76dc35d06aa) (w 0x1184038806d00ea 0xd242b4832e9e5f 0x2424731889a8693 0x226a798c6511046))) (q (q (w 0x90c7984be797ce 0x215c0b58e809e63 0x3cc4461c8c311a6 0x2204793827f11ca) (w 0x15c42b9884b109a 0xdac2ec834906b2 0x3cb476d83910706 0x28fc7908f250f72)) (q (w 0x61434c868703f6 0x8942f18e6502fa 0x16c5c78a711e5e 0x1442308f1d0426) (w 0x398c448434985a6 0x7e43b2878f070e 0x213447288c30486 0x131c2864387962e))))) (q (q (q (q (w 0x212c01683869097 0x6141a4806f09da 0x1a6434381fb1cca 0xb4c3dc805b1e42) (w 0x3cb45388f1d0426 0x1442308a3f1e4a 0x213637e86ba870f 0x13b4425838704fe)) (q (w 0x1ee434c834900de 0x118451f8f2d14e2 0x1a1c0fd888100a2 0x3c74169805b0d32) (w 0x15a21a4c05108c2 0xe1e2d58b191782 0xe1c1a481710df9 0x5f45388f2f044a))) (q (q (w 0x1ee4343805b1cca 0x84c16984611e3a 0x224634c80511e5a 0x3a044648dc51129) (w 0x1aec13f888111ca 0x5041fd82f11122 0x2c5c1a481590286 0x3cbc11285e3070e)) (q (w 0x7ec732818502fa 0xad43dc805b1e42 0x118478e86870d0a 0x1a647968a7100a2) (w 0x3c941098a3f05a6 0x2384221894680a3 0x50646288dd10b6 0x237c44d8ddd11b1)))) (q (q (q (w 0x264a0a0c8810282 0x5b40a041438d96 0xebc3f2817102b2 0x3c840288f2500e2) (w 0xb4c51f821300b6 0x7ee6ee889a8283 0xa047318f030f1d 0xd260fd88c9112a)) (q (w 0xe1e35289d917b9 0x225c46588d30502 0x238c4728acd0692 0x50c1a4cb171102) (w 0x17c447043af85a6 0xe3a42dc8cd11b6 0x17841b5889189a2 0x274c29e82f10c7a))) (q (q (w 0xa3c70d8519105a 0x2c5c2f8887f11ae 0x89403a82270302 0xacc3dc885b0bc6) (w 0x16c7908141109e 0x1441698a3f0426 0x230e4898e5e8283 0xa04462c2bd1c36)) (q (w 0x224c46788771192 0x3c943dc885b0282 0x28fc109805b1e42 0x386a0a0c05105a6) (w 0x234c14082bd197a 0x50443d88dd112e 0x178c112823110b6 0x84c7908051075e)))))))) (q (q (q (q (q (q (q (w 0xb4c0a187b9147e 0x225a0a0cf2500b6 0x398a1d7c87b1682 0x231446448d39226) (w 0x226c144819b119e 0xa143ca82e6918b 0x21fc43c82bd0d1a 0x21f243fc8c510de)) (q (w 0x8c41d7887f14ba 0x2c5c0a081850446 0x28fc1098f2100a2 0x16c16981430f72) (w 0x16c16981451e4a 0x1443dc86f88283 0x27920a0c1411e5a 0x77c5c6487d93b2))) (q (q (w 0x5419d8e4290ff 0x235e0f18140919f 0x1a2246ecf2d11c9 0x1a744cc88e1877e) (w 0x14ac00480c50552 0x23442f88be69327 0x264c0a8848f11be 0xa3c2958183030a)) (q (w 0x274c4958aa09327 0xaf42c68e5f0f1a 0x226446d885b14e3 0x92c46e8993119a) (w 0x8c4038884f0566 0x3c941698a3f1e42 0x16c4408f2d00a2 0x235c0c1818510fe)))) (q (q (q (w 0x14610981410a56 0x8942f18a7111a1 0x235c0c1818500a2 0x84c51f8f210a56) (w 0x21fc02d888105a6 0x237c792889b0282 0x84c02d80510fca 0x3cb447282d3147e)) (q (w 0x50664388e480a3 0x28fc109805b044e 0x6a444042b385a6 0x1354376484f8566) (w 0x1c143df839890b7 0x94429e82ff05ee 0x23c277825d0cee 0x226645881510dfe))) (q (q (w 0x226426686ff0dd1 0x1cdc326864f0be6 0x20b4419878713a6 0x165c32086a1106e) (w 0x2fec4544899851e 0x1aac45e841d0872 0x22c6147859717be 0x26c466ca771b45)) (q (w 0x226445848d7815e 0xdac2f0862d0c7a 0x1b403a885b063a 0x239451c889b00e2) (w 0x6040c2864102ea 0x8c415981af0442 0x28fc109805b1e42 0x213c02882d3000e))))) (q (q (q (q (w 0x3c8446880511166 0xb4c51f821300b6 0x8840a082248443 0xb4c51f821300b6) (w 0x3c843dc88ca8443 0xb4c51f821300b6 0x8843dc88de8567 0x213e5c1871e8443)) (q (w 0x216e34c829f1551 0x21da44cc45517f5 0x228445688bf187e 0xce4454485390a6) (w 0x2204459885d10ef 0x216c44c88531136 0x18f434c86890796 0xdac2f086e90dfe))) (q (q (w 0x2426684d5063a 0x1440038a3f1e42 0x1b40d7818102fa 0x1b2c11381a900ea) (w 0xb4c109805b044a 0x214e16986cb0dda 0x226442b83391149 0x1a2431e83cb10b6)) (q (w 0xc741b586990bc2 0x225c43d86ed09aa 0x2446d82b3115e 0x1440038a3f1e42) (w 0x6bc0c0817d0442 0x6a4365807500da 0x16c1698225044e 0x50447288530426)))) (q (q (q (w 0x28fc1698219147e 0x27b20a0c05b0426 0x17c45384219891e 0x1ee444d818511be) (w 0x307a110c1af0282 0x88446842b38d2a 0x16c790887f1102 0x14ac0f18183147e)) (q (w 0x2a82110c2d30426 0x1e0c47e890b1086 0x20b40478e5890a7 0x10d426b86ab02a2) (w 0x135e36884ef093e 0xd261a488c514b9 0x22cc46c8af51151 0x144428a84ed089e))) (q (q (w 0x22cc26b88c690af 0x135c42b88d089af 0x202c352882d13a6 0x238c0038009051e) (w 0x9cc37c82690266 0x88c0c1807100ea 0x14b43688a3f035e 0x178c10982d31dda)) (q (w 0x3c841a4860f162e 0x5140a086d100a2 0x178c169805b0426 0x88451f836b0c1e) (w 0x232453888948267 0x6140d7834983f6 0x3c8411081410bc6 0xb4c02d8213147e)))))) (q (q (q (q (q (w 0x23240cd889489af 0x30c41a481fb83f6 0x3c84110813309ae 0x178c169805b0426) (w 0x9a2099c141147e 0x4cc44044d78186 0x237c169805b028a 0x4ce51f836b0c1e)) (q (w 0x178412582210c79 0x14b43668133044a 0x28fc109805b06d6 0x17c4464413385a6) (w 0x237a307cddd0692 0x22021a4c8810692 0x224a0fdc3af03f6 0xd2446f85f10c1e))) (q (q (w 0x39620fdc1fb1102 0x30c5d588c7093e 0x274c0a88857011e 0x1a944e1882d02b2) (w 0x22cc471828f159a 0xe0c37c88df11a2 0x8c444085e30716 0x6bc11182271862)) (q (w 0x28fc7908b1703f6 0x4cc0a086d100a2 0xb4c02d8213028a 0x92c310822480a3) (w 0x84c02d813300a2 0x4ce110805185a6 0xcaa0a0c2a313a1 0xcaa0a2c46708a2)))) (q (q (q (w 0x293a0fdcc231b66 0x1baa109c58b072e 0x313a112c6f3099a 0x2b721a4c19b121a) (w 0xa44173438b8d2e 0xe1e2bb8386875f 0x1a9a307c0cb04dd 0x2f44354462192e6)) (q (w 0x7d231ec43905ee 0xadc377422b8456 0x3bba42bc261091e 0x8f4670487b836e) (w 0x4b413a808c912b 0x22660e18b68912f 0xe4450c7230e1d 0x22b6168826c914b))) (q (q (w 0x9b2458c2bb192d 0x64c13048c5852e 0x232e074827c9193 0x1b5a46dc2c11a11) (w 0xbdc2f883d90f8e 0x23762d58c3a8f8f 0x2a486c0c704d1 0x6cc0e389938786)) (q (w 0x261c13785491387 0x1ed22a4c0cb054a 0x36346c749ed9dbe 0x90c1438599006a) (w 0x30c4624a3f82d6 0x4de09b8138949f 0x3c1209ccf0b04c1 0xb0c4b84a5d8336))))) (q (q (q (q (w 0x29de2fc86d894e3 0x12be2fb84af0dbd 0x1b7a58bc2d9149d 0x17dc7724b418bee) (w 0x2e3e19084048bef 0x1e8a5d5c4611a35 0xae44734bc18e22 0x2f4616e8a4e91cf)) (q (w 0x1aea5efc2d50dd9 0x27543254be78de6 0x28a614e8a288c97 0x2fee2d685a90dfd) (w 0x384260fc2f7158d 0x29c563825d05e2 0x20dc3c3866b0cda 0x39b261dc82d120a))) (q (q (w 0x27dc4af8afd08fe 0x14ac34383290892 0x40c06e827c9a13 0x1bb268dc71d0d16) (w 0x1cfc0734d8d8c3e 0x13e41b784fc9b8b 0x19b415e8d049bbb 0x31641774e118cce)) (q (w 0x1b2c3764c598cda 0xaec6b189709ccb 0x358e143866d013e 0x3a063368ebb03f1) (w 0x3aee2d383a906a5 0x19b412e87671a99 0x1041ad4ee5850e 0x9e40058bb10a06)))) (q (q (q (w 0x1061948ceb03c6 0xdac185839f06a5 0x15b42ed852b0016 0xca454285ab0ad6) (w 0x16ac020430b88a2 0x1af42288ceb0616 0x16ac67b85ab08a2 0xc2e2d88e0a8083)) (q (w 0x140e47e848f1791 0x176e2fa858d1889 0x14ea5e4c3111439 0x19a42ed4e0b8b1a) (w 0x1c6465181048bb7 0x9743c287831572 0x328e143866d0d16 0x16342f8890f04b9))) (q (q (w 0x3bb6334866d0336 0x614777c5e31869 0x308c6d98dba9e17 0x15b278ec59f1bf2) (w 0x23a2790c97f04f2 0x86470a4f278892 0x34241948f208433 0x23c17889e29e43)) (q (w 0x19b470a83f313c7 0x3cb622583bf0cd2 0x3cbe29486cd1da5 0x19b41f989e307e9) (w 0xa746db49e38cd2 0x19ac21d8c149e63 0x9045108c0e9e67 0x7ec74e4a218572))))))) (q (q (q (q (q (q (w 0x39ac0e74e9d8896 0x3cde48585389e6b 0xfcc1fa8a090745 0xfcc01383f48747) (w 0x3cee16b81429e73 0x2bae053828315d5 0x3cf629f82f107f5 0x18a4435813106d5)) (q (w 0x28e4376888d0c2a 0x13544354f3f8da2 0x2f4067800a9e83 0x134c79f814f1e87) (w 0x22a27a2c86b0266 0x1ac0138f4786ba 0x5340a7833900e6 0x3cfc63f86b30d62))) (q (q (w 0x21ac3688a390dd6 0x2ac43c38aca9e93 0x130460a836b0f9a 0x19ac336848f1e82) (w 0x3d1a7a0c0a710d6 0xce418e807300d6 0x1acc3588629029a 0x1bb479f8c7f1e92)) (q (w 0x10dc7a086eb18f6 0x231c02d8f451166 0xadc13f888110d6 0x1b4451c82bb0572) (w 0x218279fc2b9111a 0x89425c836b0c2a 0x28e43758f130dd2 0xae415d8f3f0de6)))) (q (q (q (w 0x21a279fc6d1056e 0xfea434c2bb057a 0x34a27a2c0cf062a 0x29ac20a4f3f9e7e) (w 0x3d1e2608f2894d7 0x3cfa7a4c49f0f8d 0x243c12c4f3f853a 0x237c0cd858d121f)) (q (w 0x26ec2f1861f11a2 0x3d2e334866d0dd2 0x23cc2698c0f1165 0x66c3c682df18fe) (w 0x358c62c82ef10d6 0x231c46f816b0486 0x86c33686f30de2 0x3d3416a8f4a9e9b))) (q (q (w 0x3d2e4408f3f04fe 0x3d3e291861b14a9 0x37947a8c78d05d1 0x3d56468819b1ea7) (w 0x5ac06c88b31e9e 0x239433388c70dfa 0x212c4b184ec9e9f 0x3704421895a9097)) (q (w 0x29c607842511fa 0x2344291884b1166 0x5c41d588df1c22 0x1a2c45e8f4f0dee) (w 0x9fc33586670cda 0x1ac435988e51e7e 0x370606c88b29097 0x212c02088c71e42))))) (q (q (q (q (w 0x2394440827f0d16 0x10635886b31e96 0x3b2c7698963151d 0x23c7aa85230c36) (w 0x3642208b631166 0x1a2c46386fd02d6 0xd447286670cda 0x61477786d89097)) (q (w 0x38e474088d11092 0x237c1218e110b32 0x22a401a884b0dee 0x3cfc13f86670082) (w 0x1acc7a588e51102 0xf041b540418d62 0x225e05e88969097 0x3c6c25f832d15f9))) (q (q (w 0x2a777c3bf1e72 0x225e7778133112e 0x231c06c88b3077e 0x22f435988e504fe) (w 0x3c9a777c8d90d22 0x3c9e2638f1b877e 0x303c47e878f1cc5 0x19b47938f4f9166)) (q (w 0x38444688691117a 0x5340138ec09eaf 0x178c24785571d86 0x21240c286d90db6) (w 0x22a401a8e391d02 0x4cc02d81711eae 0x23442c082430cce 0x3bbc37b88df1c22)))) (q (q (q (w 0x1ac44728f3f04fe 0x220402082d311b2 0x2dbc46340419e96 0x237c47e86f71086) (w 0x21ac04f8d6304b6 0x9fc333866d0082 0x3d2c47288811e7e 0x36ec30d8ece8083)) (q (w 0x2694344844b07ca 0x3d5458c85230b3e 0x3cfc07986670d16 0x9fc06c88b302d6) (w 0x112c44b4e39918e 0x236434888bd077e 0x231c06c88b31c72 0x384446f489784fe))) (q (q (w 0x3b344d285a511a2 0x2b1c30d8d849c73 0x234449c85231ada 0x22a460783390f0a) (w 0x11740a284671166 0x19b471c841d0d6a 0x361679f827f0cd6 0x150c468819b1e59)) (q (w 0x131c1df8d7d0d12 0x150e2b984510d16 0x125c0fb81d71335 0x90c6da8cc302be) (w 0x237c01a8ad11e66 0x1a2c63485b11152 0x2ae405385730cce 0x1e0c38c87851272)))))) (q (q (q (q (q (w 0x19b460788fd1086 0x237c6ab88a89987 0x234468b8e398672 0x150c661c8b31986) (w 0x236434888bd19ee 0x9fc34588971b0a 0x199c5b748979e7e 0x3b066b188de96df)) (q (w 0xce406e897f1165 0x2344454803516da 0x3b042d88d571a66 0x1a4445e8cf708a2) (w 0x2dbc4638d8511b2 0x59412d88fd1086 0x10444b886b013e 0x19b43458f4b11ca))) (q (q (w 0x1064408f3f04fe 0x2f44218d9f17c9 0x71412c800b11fa 0x186c2a781850362) (w 0x225e34186670cda 0x13447a281cd1651 0x210c1b586d900c2 0x4cc16986cd0d9e)) (q (w 0x96462c88fd0462 0x19b444b88d10336 0x5ac44082530cce 0x2dba44bc0d91166) (w 0x225c435809f127a 0x239433688c70dfa 0x256c2a748978d96 0x2c47e81b11086)))) (q (q (q (w 0x3ce404780bd04b6 0x199c33684c7132e 0x23447a786850d06 0x237c7608e1110d6) (w 0x1b2c47288970dee 0x9fc33686b30d62 0x1ac602088811e7e 0x2c1b5848b0119)) (q (w 0x153c2a681c50626 0x186c0f182790c72 0x36ec2b68567011e 0x1a4401a88d916c6) (w 0x118445e832b1152 0x1a2c35b841d0896 0x3cfc13f80f30cda 0x2ad2245c6850d06))) (q (q (w 0xd422088bd17a6 0x237c45486910486 0x16c42db88d9065a 0x1a2c24586b50b3e) (w 0x22cc0b586851e7e 0x1b2c47288c701b2 0x231c0b58f5504fe 0x239479f827f0cce)) (q (w 0x177c0c1448b8d96 0xfcc005831306d6 0x3a0426381851e72 0x90c43580ef04f2) (w 0x3b0401a8a85082e 0x16c4454832d11be 0x3cfc13f868b18d2 0x15cc22886850d06))))) (q (q (q (q (w 0x236434888bd19ee 0xd406e8b6c84f3 0x27c0b288a9082e 0x237c4358d571a66) (w 0xd2479685f1098e 0x1a2c13c88d10336 0x1a1479f827f0cda 0x15cc22886cb11ca)) (q (w 0x236434888bd19ee 0x1a4445e8cf71986 0x23942458d8511b2 0x1a2c02086b10d96) (w 0x1064408f3f04fe 0xc6a13cc92b1e21 0x1bb479c83f30c52 0x24fa1a4c2df09a6))) (q (q (w 0x102245c1b90a46 0x29dc46f4041853a 0x231c37986f711ca 0x8f44218c5902d6) (w 0x22040c9894f11fa 0x3cfc13f86670cda 0x177e14e8041111a 0x64c11e816b18b1)) (q (w 0x2bb2358c27f1102 0x225e01a86b5847a 0x3cfc02086b11119 0x357446f46b1853a) (w 0x23446348ca51152 0x178c7668573188a 0x1a2c47f845d098a 0x237a47fc6cb0cd2)))) (q (q (q (w 0x3ccc772848f194a 0x1b2c3458c691152 0x176c71c493d814e 0x24f4468493f8d16) (w 0x242c47f88b3127e 0x1e143c189390e32 0x9fc3368193129e 0x231c020888d1e7e)) (q (w 0x22a247fc5df0d62 0x7e4468803518d2 0x24f6334868b19f2 0x23440f785231c2d) (w 0x1a4449f803511b2 0x119c45e88b31152 0x1adc67b845d028a 0x242c11e893d0ae6))) (q (q (w 0x23fc3c188e50e32 0xa744408193129e 0x22342ef86b1118e 0x9fc336868b0082) (w 0x3b3c78340419e7e 0x1d2408341ef861a 0x1a4c2f180e31e22 0x177e3508559186a)) (q (w 0x1a4e121819b18b1 0xfea358c5e30a9d 0x11ec272474989a2 0x1a4445a48ff89fe) (w 0x29140fb48b59182 0x24ac6f448c1842a 0x24f6333866d11e6 0x3a14424808f12c1)))))))))) (q (q (q (q (w 0x2a7c7858c58927f 0x3cb24adc66702d6 0x19b40cd82590a06 0x174430245038cce) (w 0x3474251849302f6 0x210c08386d90db6 0x1e143c188fd1572 0x28c334866704b2)) (q (w 0x1c3a0bdc66d16c6 0x62476f80030bbe 0x8dc0e8817b030a 0x148c4ad856d047a) (w 0x24c051868b0a62 0xe0b5866d16c6 0x307a0bdc2df1375 0x119c45a45d18876))) (q (q (w 0x1e3c17345df88aa 0x8f474048b591fa 0x904670495b8326 0x199c3368d0492c3) (w 0x21ac2698f2c932f 0x66c3488d63117a 0x239446888d9050e 0x15cc2db85ab1102)) (q (w 0x22cc7708db311be 0x36cc4594a458d16 0x22f253bc0410d16 0x1a4453c808f0432) (w 0x236414385f11dda 0x220445988df11a2 0x16dc2d585bd0cce 0x10410cca4514ee)))) (q (q (q (w 0x66c479825c948b 0x3d044bb8ebf0f1a 0x21ac4468f4d00b6 0x5ac6b182431442) (w 0xa1c37886cb11be 0x29c336888111ca 0x29e65228a77886e 0x29e424f82bd1675)) (q (w 0x199c52280a7086e 0x2c0c4724a458cd6 0x237c68b8ebc94f3 0x231c37b8d291cf2) (w 0x86453c86d11102 0x866020868b148a 0x95c376881b17f9 0x3d344464257856e))) (q (w 0x134c365825712b6 0x90c2cc839710d6 0x110446f816b1ac6 0xa1c37888b3006a) (w 0x22044728a771152 0x12bca790432 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,102444310410263209795176310205680331726474113542304355634095792136),(17,5111761502069097577110358390579333),(23,693273020434064477219677478917),(32,1121498020027211801),(40,126455448363165),(49,27179466782),(52,75263048623289966409457689),(65,129660319644891343849947155),(67,9224371956933029175443),(68,117658147291287),(69,609139043696168089408033308824),(74,12544200349672429264915),(78,77380144799408472895103136),(82,1032473428561955796012945842181),(88,25388696716618210033680388),(108,4612122914324245553177),(109,64079709992605544344600708),(120,1108012514275565718),(127,1217083241523095607623700879409160),(128,136904701190300),(153,11611168925),(155,102761941677051505128251421),(156,983017480694563784281116934173),(160,1121499673456353443),(161,1153060607123488925),(162,136904298930375),(169,12986944727638819987479),(189,9445872513899337982109),(197,13134568226422339739683),(210,170159296342097310288254824220715179458564),(229,1026915284316102803),(231,1044936279962468516),(244,6957158679035360798895278043725865),(247,75264340179174479430852809),(253,9187586561773334487224),(265,107900798851210603804565552),(268,77682671294104523896168473),(272,127005204177053),(274,9335178538108174434461),(277,732891937394511141577309847560),(278,108203214755541699262816303),(284,13577312601638340780073),(298,402930215322636887598932415459718156591125),(299,77682671145461546937131033),(316,1878069772077072444),(342,1121528809709043769),(344,8707655931443618734220),(345,9187550532427432140966),(368,1121506819476488249),(369,9187325326604520202397),(388,72846340952479626855112776),(389,1121528813736173783),(412,3726625148993387438105),(420,5132068668660256978251992396046493),(421,616568497320609800148015718546),(433,222658218901580),(447,574473094970082794893887996036),(451,36574359961389319372341284),(453,1153058408234418329),(454,5111721881338674609537015235166356),(465,5192923331760982463072209833967816),(471,1441218405238964249),(484,1031427681110368419),(487,107598235323379625314517013),(491,34155733455309678366236697),(519,102763306745121806009704468),(521,999917878962077846),(524,8707908163811694452905),(525,5030646715912979893406013848748182),(576,2393564522011669832017055712936006),(577,93091900048575593386975268),(581,8892375605650516189353),(599,14020088508100255383581),(600,32040076413534074370097180),(619,6936804533563037032601),(620,1878069771338743868),(641,338956964776104195780613055385376483876905),(656,3800475185030400983044),(673,340323743868665844626058192722218199719977),(675,130307497607341),(676,77682671496800048541769881),(680,8707903660212067082409),(686,108203214796077944535818278),(693,1071984270166769830),(695,8781690628810659405990),(744,102762421292397422382063641),(745,13134581738870691110980),(747,124826092376219787239112746),(749,13134617770966043172905),(751,9187514495932153389152),(759,1711436585058664493),(763,14020088508101597700156),(770,33853944816854227697106988),(775,959367887847719065),(784,1896081971496026168),(789,34155881083312061513310249),(798,2454463748535957978315109410734116),(804,562166743172481012388667231381406129405982),(805,13171484235866900856912),(811,9335178533710665056444),(816,1153054011731583149),(817,10872832005),(818,4739256843879183885464533017260613799374135337),(829,15237560108916392214578),(831,616565474747797331647309054101),(841,294663885230837168357031354400),(856,1044961022799282285),(858,89464237222579010401542152),(896,30224768984008544149979140),(897,213862125879372),(898,216056316706820),(899,218255339962372),(900,207184276570128388),(901,220454363217924),(902,220459195646028),(903,26575487006),(904,224852409729028),(905,27447902238),(906,2454429084098647435464511446089748),(907,93394131665626430660116500),(908,3481897),(909,3449173),(910,3547417),(913,3252489),(914,3318025),(915,3219725),(916,3350797),(917,26105724958),(918,26307051550),(919,3481929),(920,26911031326),(921,3481959),(922,1062946280693858461),(923,3481969),(924,70126147164348933305843845),(925,3252501),(927,3252503),(930,3449113),(932,7969952819276252684436),(933,117110136283164),(934,3219739),(935,3416349),(936,3547421),(937,3514697),(938,119860459053227),(939,3350821),(941,1787985130246430754),(943,3350823),(946,3449129),(947,2531625),(949,3547433),(950,3186987),(952,3416365),(953,3481901),(954,3547437),(955,20468580382),(959,37783396389402547207905321),(960,111225344855152483302449200),(963,3547445),(964,7933045818128042238071),(970,1445722008759107640),(971,3219781),(973,3219805),(974,3252549),(976,3252551),(980,3449161),(981,2924887),(982,216061149134924),(984,1139548708931281097),(985,36574175444402937182748704),(986,217710416576588),(987,103915995889692),(988,132502762315933),(989,224307486343244),(994,113945870599076777038479420),(995,2535603291981925496576195246571593),(997,309517654065484471737709207577),(999,3383639),(1001,2810185),(1003,1080991469421510825),(1005,1085497816955584685),(1010,72845824258971043720675468),(1015,2892105),(1016,3514721),(1017,14611532742963090653213),(1020,106389641527147773028802592),(1021,3449189),(1022,3121509),(1025,2393604140929220610521119094079558),(1027,7674638261117061791877),(1029,752181410979061879),(1032,109958746873937),(1033,24629329950),(1035,72845197051658138817945736),(1038,218256615301124),(1039,1126035162545299666),(1040,279807093712985200344504336413),(1042,14020088513048594579485),(1043,8191327264458147430550),(1044,109961364316249),(1047,309521584181306451995967062072),(1048,123159664599129),(1052,999920078253867165),(1053,123155503849561),(1055,1715937986401337432),(1056,36573400627088853301493785),(1061,128657156366540),(1062,76171514222287810125824184),(1063,145687572529156),(1064,14020088513049400090684),(1065,93394131737694472273100836),(1066,5071211539956539987106525032808614),(1067,6247616059698093977970143184322580),(1068,9150476839263364915273),(1069,136903627423897),(1076,138548934582325),(1083,7379152539778986352665),(1085,71333560125763489614766213),(1086,13909390023763541131300),(1087,127005204226211),(1093,1139541005369638956),(1096,71334482607099957166186636),(1098,96717644507767400617549849),(1099,89464237222579010401542169),(1100,125906229502100),(1104,17784225822),(1106,2656538328691319578628),(1107,107599010140684363212816420),(1110,139100570427540),(1112,1441205210831036445),(1114,169878573482032),(1117,13134568225872584187940),(1120,402933373091020269895245053091779455557640),(1121,1697919185952612393),(1122,103366240968852),(1124,93089501971846010809688084),(1125,1107986674544222355),(1126,10276976379467807408144388),(1127,25390430926758660729356297),(1129,1697925786579148841),(1131,25691629174821564790792213),(1133,37783433336941040000933929),(1134,9187527997932728279205),(1136,1126035161941205205),(1139,1441214006924058669),(1140,8449599696438547857609),(1141,106389051204313617468227613),(1142,106389641527145573267013661),(1143,8892371076208808763528),(1144,99517145063570),(1145,3416373),(1146,3088693),(1147,3088727),(1148,309521886523486864888958820437),(1149,309521886523486864888958517304),(1150,3449141),(1151,7140274767832844158814675718635550),(1152,3911115109376611991556),(1153,139103926231261),(1154,3416405),(1155,139103926198485),(1156,3547457),(1157,3481957),(1158,6936804533563036999813),(1159,2190757759251544542238083415162916),(1160,257509664124904848196626546696),(1161,3088705),(1162,207261968826400),(1163,36574359943366671774187552),(1164,9445854497302610641065),(1165,636374026533646933285080998052),(1166,9261301454082835390611),(1167,299617156656100321314954739744),(1168,3383655),(1169,9445854497302006636713),(1170,140754200363189),(1171,9445854497300731592857),(1172,140754200207513),(1173,3416445),(1174,3121473),(1175,37783433305407043966271513),(1176,2924865),(1177,209460992081952),(1178,1053966022695665877),(1179,9445854497302610616489),(1180,3514709),(1181,14056689230934203318308),(1182,8458299659202765941070100162871349),(1183,34804416509379038434122082789831264697583497814066),(1184,8892375604547783336099),(1185,841869352860943665953132683284),(1186,9187564042126802395300),(1187,544997683224715296),(1188,11400632837985580810296),(1189,93091014622876103306788909),(1190,72845197015627691927511193),(1191,93089501971846011145265193),(1192,106390084249006641569333277),(1193,959370086870974621),(1194,2656538334189280370692),(1195,990910679572750483),(1196,309512818362206001126114238489),(1197,294661163635092005348891238408),(1198,210471871788570615883090886681),(1199,9076798002144061595846),(1200,96718234970213145297395737),(1201,1126035161941237973),(1202,7969822190145161576581),(1203,6789163015433339715732),(1204,9335178530960543547549),(1205,9187478430294515327049),(1206,117110136389781),(1207,125906229436562),(1208,11806425146920106434585),(1209,3449209),(1210,139104731545810),(1211,1441205210294067225),(1212,1441205211099430941),(1213,12986944728738332057629),(1214,959370087072440467),(1215,9076770979996407218326),(1216,13023815695588878073924),(1217,309519165960682791220285775897),(1218,9187586561773334364313),(1219,9187586561773334339737),(1220,2892097),(1221,11843246596168608317472),(1222,37782916774041237798125600),(1223,1153058409308528824),(1224,1139534415213011092),(1225,117112149655684),(1226,9445854497302611009752),(1227,309520979533897661152559013929),(1228,9076761955751567753362),(1229,477431043625173022),(1230,7464206541237527728241128952430622),(1231,1153058408234655928),(1232,1126035162545143971),(1233,1044961020786016419),(1234,1153058409308528856),(1235,140754200232117),(1236,959353042360238227),(1237,69219378967641615043338372),(1238,13872496543863264829496),(1239,9335174025162698334392),(1240,13872496543861519851576),(1241,3088725),(1242,64382716314343088936083592),(1243,2629941),(1244,9187586560124268388536),(1245,9445872513899338105005),(1246,30528955996469640005132313),(1247,846777897163366547),(1248,74357498236005668642955430),(1249,1031441426817654949),(1250,12544177830023884120084),(1251,12544330953511867547668),(1252,4464526444837890195512),(1253,959359640101134483),(1254,990912329042010260),(1255,9335178538109248176301),(1256,846777897163497635),(1257,3416421),(1258,3023205),(1259,1085494515131949192),(1260,3088741),(1261,279800141245657632876211240985),(1262,7969961814928219381896),(1263,13171389648178554486852),(1264,299484376366985252406441711015806212939812),(1265,36558151411985504997561551335901798436),(1266,13134626772667739963428),(1267,6789194545579271938184),(1268,1107986674745630870),(1269,8560320698775009566884),(1270,32039854976023652339064850),(1271,16712130759),(1272,126035128817739415976878100),(1273,309514329408723493776458547220),(1274,36573843362459620437524512),(1275,8523368657784919367830),(1276,1873563973359304792),(1277,12544200349122673451028),(1278,299615644354943002531531620377),(1279,299617156656127351709348855844),(1280,1121523865061220536),(1281,9335174025162698195097),(1282,1139511872942612644),(1283,8560329674634894188680),(1284,1153060609606656197),(1285,72846340749789059542712456),(1286,77380587593332631719485609),(1287,1153060609605869661),(1288,9335137994716478775460),(1289,11843079942089057009684),(1290,18135953568272864036257812),(1291,1139511872942612643),(1292,846776247359135892),(1293,1139510223138218132),(1294,1062977070912282820),(1295,1391678813230661688),(1296,279800140618436807523695853593),(1297,70126146975189502417723528),(1298,9445854489603344892057),(1299,8892362069009352695944),(1300,136904768684201),(1301,1785062519713513841494781069656084),(1302,13872496543862190956600),(1303,23386847581884475435483876830552442813682475745300),(1304,299617156065637861826647965716),(1305,1022438076189417620),(1306,9445854497302610878665),(1307,1153060609606779037),(1308,2056316),(1309,9335025397028340605076),(1310,9335025397028340605081),(1311,279803768798005839645024526361),(1312,13872496543862190940216),(1313,9076761955751769170072),(1315,1693481561117081688),(1316,36574359871293684304969760),(1317,228702445502496),(1318,101167217746073),(1319,103366241001625),(1320,8523395679382683590806),(1321,8117526774614708166803),(1322,8707908163813708046537),(1323,1711436584052031539),(1324,9076770979992178516051),(1325,9335178533710127923373),(1326,51177732276707787242508639621372780564),(1327,13872496527367905673257),(1328,2109620692288900978905250561146916),(1329,304564685462062108636824903716),(1330,13872978430670982946872),(1331,1032467685131204872661195202585),(1332,103367511432038939215175702),(1333,74357203020540447229698198),(1334,1324083581831913481),(1335,70126220906306276448059542),(1336,11806479219252693016601),(1337,309521885453314471244692078612),(1338,1391681012522385468),(1340,141303955292256),(1341,1040449725517078681),(1342,8707921674611717644457),(1343,1085496718383685828),(1344,1441184869664423961),(1345,990912329042010308),(1346,9076811514592278274246),(1347,9076883580983483097286),(1348,77380587593335932066791632),(1349,8560320698775009304709),(1350,77682560721752317528055955),(1351,1053968221517553861),(1352,626472017265935439028737990869),(1353,1040457422299799716),(1354,1139531116543770772),(1355,75264081708551676410003589),(1356,309521886523464343041457225784),(1357,93090424327065744601022489),(1358,13909115278344526905380),(1359,309521886043776916988835004441),(1360,940942028867007175288410308644),(1361,113643491687322366918598712),(1362,1040457422434017446),(1363,13872496536163998695449),(1364,1108003718182518937),(1365,812122821504678280811744927752),(1366,13872496536165609447465),(1367,95119098536089),(1368,1139539909952176268),(1369,2629913),(1370,217895582867772674451313967112),(1371,40877493244775926623789363320915697684),(1372,3514649),(1373,299612924825251183030008201236),(1374,71334187369106840803901597),(1375,732891937394506636878170759173),(1376,299612924825269210624536494100),(1377,6789181034780524052616),(1378,13872496535615048327224),(1379,102761941677051505598177305),(1380,8707903660214080315556),(1381,11363937474133482684436),(1382,15436030071),(1383,693273021061321334668216442900),(1384,693272114366956623696335413268),(1385,16711622696),(1386,9445854497301805596873),(1387,14361993299),(1388,279792584832064211142947635220),(1389,693275741144415467583658205204),(1390,9445854497300865810585),(1391,102762421346446116274118676),(1392,102762421305910970848714772),(1393,1032473428561955796012945801221),(1394,107598567378293647781240873),(1395,75263897380746719300878505),(1396,102767107337414175651274781),(1397,10330613577174004998166),(1398,732891031327367254858969456648),(1399,107598567396306945705582628),(1400,9187586561772529057945),(1401,972895731106496665),(1402,13134568225872584286281),(1403,12544200349672563974212),(1404,2924841),(1405,2433305),(1406,8265123248502331818182),(1407,1441184869865725977),(1408,118209849376915),(1409,141304224751712),(1410,250093207523047756379608817689),(1411,36573252999095266583060512),(1412,1085497268072390820),(1413,1031427680908976276),(1414,36573843380488864300204052),(1415,299612925157436706940099362845),(1416,76472122102469014796402845),(1417,7859159753297432486053),(1418,7969961814927749578888),(1419,99517413433497),(1420,1153058409308397769),(1421,959370087072440477),(1422,2454463747326441678226592547356708),(1423,959370087072440473),(1424,36574175475930881474142233),(1425,1785000614852978234564148115701768),(1426,299615645498785256886937845785),(1427,299612924825251194576558129172),(1428,56826007514468830065565797),(1429,106389641527147772021833753),(1430,14056905430107817787460),(1431,108203214751036999385817126),(1432,9187509997279993208996),(1433,1121524411662311533),(1434,108203214751036998446268454),(1435,125347882672165),(1436,1153058408905760952),(1437,309521885453440587979123294228),(1438,6896781864114308599323804630949908),(1439,8458527403595487221965543755251732),(1440,14020088508101262155836),(1441,11363464594522200285204),(1442,135252279476263),(1443,12544339963460102823956),(1444,29319919509904116838277140),(1445,102763306790159455309414420),(1446,574474001664461016664517189785),(1447,9187383881097264046233),(1448,267426484283635823224025587732),(1449,14056905430107817787428),(1450,84629271867924987473240072),(1451,299612924825269210623999549472),(1452,37783433305408145155653652),(1453,74357129229059452648472713),(1454,4464643538976279822368),(1455,990910129817329812),(1456,9335025395928627650708),(1457,1785000614852978297614542898888712),(1458,732894659137843769623208861704),(1459,76171514222279013495808184),(1460,99517413490836),(1461,9187586552976436011177),(1463,14020088511400132444189),(1464,5132063715691063278097326744469652),(1465,2454463743699664331974894932107293),(1466,116551789551637),(1467,1866199586675567109017255218135060),(1468,8412530538214551486492),(1469,9076807009343316213910),(1470,103368729025234195102449734),(1471,3088753),(1472,13872496541113680330839),(1473,213857293451268),(1474,8117414164280441512084),(1475,103367511445551387431854150),(1476,309521583221985670576189382676),(1477,1085478023464296614),(1478,1040426633021145251),(1479,846786653983331405525146026057),(1480,4783844718827385991529109553223353022906834964),(1481,103367511405016791560798230),(1482,294657537890781437827324747796),(1483,309521886523486856091791753272),(1484,1085493419445952713),(1485,13872496543863264444457),(1486,126035128795223068785541180),(1487,1035937876733272169),(1488,13872496543863264419881),(1489,8560284664479895593158),(1490,1121528813467541702),(1491,1062977070777532485),(1492,6936754982421794078868),(1493,75264192591702293503836308),(1494,7969714099905612644361),(1495,178677753790540),(1496,8523395679932774949014),(1497,8892375604548789969065),(1498,58492968690803916469930165103328043077),(1499,59157542089216054855065195877165727765),(1500,8892375604548789969060),(1501,8892375604547246391365),(1502,1693419987928932440),(1503,65289410679062857581273236),(1504,179772432990212),(1505,999917878962077849),(1506,1873625546211901528),(1507,309521885453314471244691963924),(1508,8707908164913420902533),(1509,113643491687314119574618153),(1510,7221300422609028972431230869209108),(1511,13134568226422339821604),(1512,139100368904345),(1514,828757450534731909),(1515,119997251061348118198296596),(1516,1085496718316462281),(1517,940937193163656650380506791956),(1518,13134626775416653520932),(1519,1139548160517701805),(1520,23555588126),(1521,940872212958121492495334776862),(1522,1130524467246309524),(1523,9335174032859279851704),(1524,8634049121127664689300),(1525,1153058409979633880),(1526,1139547611097522392),(1527,26598581879527857667121157),(1528,70126147164364328548991108),(1529,75264155698213596261810308),(1530,13577312604388730732589),(1531,111225344855152482161369129),(1532,99136086609449551411879961),(1533,1157553212842836137),(1535,9335174032860353716408),(1536,1153058409308422345),(1537,107598235323386771469148165),(1538,846777897163399315),(1539,2695449),(1540,846777897163530403),(1541,1153058409979502793),(1542,107598567364772951415431204),(1543,93090424327065744601137177),(1544,97018510885593555963060265),(1545,2695465),(1546,102762089264516544363667481),(1547,9335119983066211024940),(1548,732894658104826098746225098777),(1549,1153060607593250925),(1550,9445872508950931800237),(1551,841829755338013664344149499929),(1552,7221379648655332684584615657373716),(1553,1121523864994226360),(1554,9187586561223780016312),(1555,1121523315238314168),(1556,1837526928593756245),(1557,107598235323386772274618404),(1558,32040113307019470929412117),(1559,74357793397424946486722758),(1560,136901815607460),(1561,136904768684213),(1562,1121526065091354788),(1563,12544222866021097381913),(1564,279805582444985181619504750612),(1565,62644575387437054390364108973263986713),(1566,9076834013345740005526),(1567,4169401056556357066777),(1568,9076761955751567753365),(1569,3300891446510976957945329822559179296209051656),(1570,107598382910851810972770345),(1571,103064911087296951567622185),(1572,4132548103554900525128),(1573,2190757759251544668352068463411268),(1574,2109620692289638907222691686940680),(1575,13134568225872584024105),(1576,148569731631291307133430398996),(1577,1108012514275516566),(1578,257522056795314166893839196185),(1579,9445872513898734067869),(1580,35967756995054782506106912),(1581,1139539913710731452),(1582,32521712275779370751425973099593042417187553615908),(1583,1062976521022054601),(1584,12544222869320035377172),(1585,13134590746069945851940),(1586,9187564039927108141225),(1587,1121522215726686392),(1588,9445854497301805670601),(1589,1121523315909402808),(1590,107900466539568310081847304),(1591,6936804533563640938629),(1592,6051198665896525602885),(1593,973128469445687188618243383332),(1594,309521885785522513701937578025),(1595,12544213862120780636180),(1596,84628312650745602659000340),(1597,9335178527112722612397),(1598,9335178522162772680804),(1599,9335178522162772082732),(1600,1121497474433130653),(1601,12544182333624451440660),(1602,441055131074998500295708946842028263940121),(1603,139104127500461),(1604,1139514621720625180),(1605,12544182333624384331796),(1606,141304224686176),(1607,141304223629408),(1608,106389051208818866430148639),(1609,279807999890746473619910705156),(1610,99516675235989),(1611,1441205211099496477),(1612,3911115109377887330308),(1613,12618117933655130808342),(1614,1139541013557977306),(1615,1139541013557887149),(1616,135252278566935),(1617,30574657767314026120498170321034182664),(1618,9445872513900143747292),(1619,1062975421308764229),(1620,3542139695508324991006),(1621,61146779985817826891402325858598576158),(1622,886400735498763035597200547881),(1623,59243748473242993550229637),(1624,732891939054749633958316810245),(1625,1062975419295498403),(1626,584376917368210758811641995396),(1627,124825944703176459210506262),(1628,32702415033070578003113039550061421117133556039684),(1629,1126035161941237975),(1630,207261968826416),(1631,12544673261168609632338),(1632,1062976521022021796),(1634,200667986346060),(1635,4095668126206027743262),(1636,3726688208735562776580),(1637,59489889687644719326815724927050891286),(1638,13134568228071808999492),(1639,89464606297072073175277604),(1640,13134563722822712401961),(1641,1441214007192518697),(1642,58492928665735029439857723021235650585),(1643,1085494519158710445),(1644,2535603290470620503972536155185177),(1645,633898146012034517057149861960),(1646,309521886523486858840369496120),(1647,6896281737849742154170767683862548),(1648,11806353089327075295257),(1649,1121499673456386205),(1650,2793801),(1651,136901345706132),(1652,815246651317002387),(1653,1040450275608436883),(1654,465521072037501319192173183004),(1655,1121522216397775029),(1656,10330559527380601511961),(1657,8449514110450958409861),(1658,7221379650771432515789579843346473),(1660,107599010100150317097525289),(1661,1121522213444755613),(1662,402935699645688325389375637773768901074952),(1663,402935699645688325389375223438204666552328),(1664,402940850465011764998108694722123990769672),(1665,309521886043610281603397730340),(1666,2535603291981925352443412836925481),(1667,1607853794636169276),(1668,74357461324502023202840777),(1669,32704756805980703324639807021816607174319845744648),(1670,15680241428791619616816),(1671,2892057),(1672,1873559571420086313),(1673,279800140766024272561253416985),(1674,279804977391657950812012093465),(1676,1022435876964696212),(1677,8782738970490442548954531990020116),(1678,3209940653101696606212),(1679,136905372803172),(1680,3911101602428839280644),(1681,1107985025276780694),(1682,564567156804165031984178462917),(1683,299617156655933672185353617428),(1684,16911933493),(1685,2941249),(1686,7969930299079226622021),(1687,101167217877161),(1688,9076761954102501728408),(1689,1121528813467664583),(1690,93091014604860055328292869),(1691,136901345779881),(1692,1121518367436087494),(1693,3023169),(1694,11843318661460032880688),(1695,4381525416582647032081857140293764),(1696,299612925157432203340471992349),(1697,1153060609002873052),(1698,2089268946557811264937719763304473),(1699,9076838541686392299686),(1700,124825944775242850415198246),(1701,125905692565650),(1702,10920981438528873594905),(1703,16783288479585856710620094892066676758),(1704,1337602078436360224),(1705,693275741697817783197606526996),(1706,3246865667546287382536),(1707,1121531563320549577),(1708,4021867639112642969630),(1709,765081099126245985893602328601),(1711,8560320691625230835845),(1712,111225344864159682825420845),(1713,4390834025440575987737),(1714,111225344864155832655675433),(1715,279805582334304714428468559919),(1716,1153058409308160169),(1717,886400735498763035597200875593),(1718,616566683673625962273710866630),(1719,693275741144415474181533311001),(1720,124825944802264998271008838),(1721,9335038908376978964628),(1722,65289853518022462789566597),(1723,1126035162545316050),(1724,1022571721747150195846537592854),(1725,846777897163399321),(1726,990910679707459780),(1727,9335174024613210726569),(1728,19608344260406572436250161416688418884),(1729,103367511432038939215175750),(1731,1139511872942481556),(1732,1139511872942612649),(1733,732891937394529156525843619848),(1734,9335178533709792379053),(1735,106389641527148872540430368),(1736,1441220603993784365),(1737,13134969048988400787554),(1738,25389988015727166691123218),(1739,1607853793696514108),(1740,5050768170338354741428027044675676),(1741,37783396461468940426248280),(1742,9187586561772529033369),(1744,812122821726039217393512292360),(1745,1252017190694215701),(1746,1044936280230928517),(1747,2109598406346506581414622848909320),(1748,9187550532425552830630),(1749,196266852483104),(1750,75264081708555525170733222),(1751,238048294404128),(1752,812122821726079750339444654148),(1753,9187586561773334503608),(1754,1711436585461702716),(1755,9187586551327168594089),(1756,1121527164602867881),(1758,11363865418738669363236),(1759,51179963641380741525400291212349866037),(1760,7821982490536343674905),(1761,732894659137843769623208861734),(1762,1787976333079535634),(1763,7969822190145161461781),(1764,108205022599515166208704582),(1765,693273021061321341265286209541),(1766,940927521757140248149421752349),(1767,8892375604547245613093),(1768,9445854497302611009720),(1769,940942028867007175288410570820),(1770,140754200354985),(1771,9445854497301805334697),(1772,140754200338601),(1773,7221300422609028972433430093930532),(1774,12986944728738331992096),(1775,238048294404144),(1776,983017480694563784279371964420),(1777,6247130727656345772869639519543300),(1778,8458074326608532089283761462870041),(1779,119997251354082093977337881),(1781,140754200436905),(1782,279805582444985181619504783385),(1783,13134635782615975370820),(1784,2393581855892634958362446972370964),(1785,103065280022179525270487078),(1786,3911146645022921293870),(1787,2535593383625575889178553089572924),(1788,1121523316177961144),(1789,2535551293663981850751986049654825),(1790,119697676230361338300080188),(1791,1711436583984922653),(1792,1711436584387829820),(1793,9187586560124268249257),(1794,1121514518205628585),(1795,8117540287062857719961),(1796,1769961385082691605),(1797,107598567396306946577735716),(1798,12544736337951940345941),(1799,12987070831177568526361),(1800,37783322697008991571451945),(1801,1765463836863447070),(1802,1121517267924459668),(1804,13171520269061697765432),(1805,1693419987257458729),(1806,8523368657785120694425),(1807,940942028867007175288410374204),(1808,11953940565911115702281),(1809,72845344643623477736407197),(1810,9076883580983483097254),(1811,9335178533708785746077),(1812,1139543212379906244),(1813,91882494816277030928498725),(1814,14647169687227289714692),(1815,7221300421399992323735570958688292),(1816,93089501971846011145134099),(1817,8053089726611606090079232778870813),(1818,36573732731534774081331241),(1819,8892375579807966347400),(1821,8892371071810292359304),(1822,97020761532489585297629204),(1823,4464643543925759844381),(1824,13909331477518141374500),(1825,25390246441303525124358148),(1826,2454463747326441660207795185958948),(1827,940927521757140250348646473773),(1828,4612231007312170688537),(1829,118211795796121),(1830,7859218300090709074056),(1831,299614134341569300789526421540),(1832,7221379650771543236786418746949652),(1833,1711436585059000380),(1834,11363649242107258019859),(1835,959366238043406493),(1836,126035128867282862048190484),(1837,299612924972964776347271864349),(1838,693275741144415467583859531796),(1839,1441214007192494121),(1840,1121523315305283753),(1841,1441220607819030569),(1842,139104060407996),(1843,815244452360765572),(1844,8117526769666905841817),(1845,125905424130194),(1846,8375812720143709257879),(1847,10330613570576129925140),(1848,8560194574893215719588),(1849,37783433377474536360345636),(1850,70125113957525223174865049),(1851,6789217065776431997076),(1853,68916741670855888258367620),(1854,12080062489),(1855,13134590746619634556964),(1856,2413864252498673707819766292709384),(1857,13134590743870720876589),(1858,35893476559417857741561012497716887612),(1859,309517654618958859791048974396),(1860,66498890031626628634001540),(1861,12080840761),(1862,11543650353),(1863,128657693253789),(1864,828761848581095570),(1865,7859263336088862007444),(1866,4381456082568430915963916080717860),(1867,881489781421679434844550742069),(1868,75566940541931965434724498),(1869,32040260867454665727688722),(1870,41377211435849349932948626502044663960),(1871,119697676230361337964535868),(1872,8117346601489333903500),(1873,9445872513899741094076),(1874,122060220711059),(1875,127008962560169),(1876,8449581680390569533588),(1877,25388696716618210033680393),(1878,1126029112076771482),(1879,828761848581136517),(1880,315819923882036185917635382057215989063816),(1881,136904835899504),(1882,1153060608667246805),(1883,557138306461771266017219485717),(1884,11543224373),(1885,72846304040972138493558980),(1887,1126020859833065525),(1888,8854973112876051701785),(1889,8117346604238918361236),(1890,136904701575337),(1891,1693419986855059512),(1892,71335183677954748685951124),(1893,71335183677956398759051412),(1894,140754200363224),(1895,1062977070777917636),(1896,240186664894157130813128720413),(1897,9224457533573092360365),(1898,8117553784115227164812),(1899,89766911556991165378666532),(1900,99517413499026),(1901,75263602228335191608819848),(1902,20106967028006567832216418427947294761),(1903,1787958191875989522),(1904,9187586566721136828600),(1905,309521885268959629844599250964),(1907,14020088501504527933500),(1908,387334858734755858),(1909,8892389116999154548900),(1912,14610384316261884182573),(1913,8117553784115428565132),(1914,7221379654700699738004498948890644),(1915,1031441424804323485),(1916,13872496543862593724504),(1917,63140865403070648672340274969491685380),(1918,12544736280227311427604),(1919,140754468700348),(1920,1153060607928795293),(1921,1042382087253784138944807772196),(1922,51177732276707787242508639621372739604),(1923,9187509993982599512265),(1924,9335083946572678275229),(1926,126035128795207673676472340),(1927,990895282651873428),(1928,1711436585864364092),(1929,1153060609606656188),(1930,1153058409308135593),(1931,136903761911961),(1932,18135953568272864036233241),(1933,1031445275377049801),(1934,5050929130352666946745394500403352),(1935,1080989268317118505),(1936,4990047236500270537724165036253369),(1937,8707709974640019669149),(1938,959366238043398301),(1939,8449622213886928822429),(1940,1139541012484030637),(1941,76473782444563979448983709),(1943,132506923622573),(1944,1121531561441304745),(1946,8560320675682312306834),(1947,15680218908594258329668),(1948,990910679573217413),(1949,140754468642973),(1950,7221082577807133477003678033133604),(1953,117108861280405),(1955,9335119975918446420125),(1956,2535603291981925519094193383424073),(1960,228702445568032),(1961,20771662138204162618547696732400255001),(1962,37885533483157247087181456021362311193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1798905,get4 s1798905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1798905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffc0838c0717f1 0xffe22080350806 0x1bf432080031ea9 0x13bc368866702d6) (w 0xaf434888d9050e 0x1a2c0fd8c23117a 0x22a422080350082 0x100e34888bc8007)) (q (w 0x169446888d90a06 0xd1a281c5730b62 0x11fc3d38d7d05e2 0xefc69c8afd127a) (w 0xcb446c8691117a 0xe5c68288d11e3a 0x1abc15e850311be 0x19b434580030ae6))) (q (q (w 0x13bc02080f30cce 0x22a42208035050e 0x86444082871b82 0x23041b5400384ae) (w 0x3ce418987630016 0x2a14341891d127a 0x150c1df8d7d1c2a 0xcb446c8691117a)) (q (w 0x117426386bd1bf2 0x220474081850d16 0x22cc45a8c0e8a07 0x23444ad888d0a06) (w 0x21ac68282430b32 0xd46948ec111be 0x231c45482870dee 0x104333866d1102)))) (q (q (q (w 0xc12b86d10432 0x8660c286b08007 0x3b142d681e11d39 0x22f434888d904af) (w 0x13bc4728ae70de2 0x3cc3458db714f2 0x1742281c0030082 0x35fc68d88d10f9a)) (q (w 0x150e053866b03c2 0x303c27f848f1d7d 0x1f3438d87870fda 0x6e42ab82f1158e) (w 0x19ac33685310c4a 0x1ac60b586cb086e 0x13fc2f1848f1cc9 0x242c3f682df15ea))) (q (q (w 0x26f43e4871b10d6 0x22d60b584370ba2 0x22d446885b90d61 0x2884446854311b2) (w 0x237c73e816b072e 0x1a447288a90de2 0x10dc129866b0cda 0x8ec5f0454394f2)) (q (w 0x363c670815709ca 0x2ae43f8878f15d6 0x2ddc3c288fd0922 0x29c335866d04b6) (w 0x150a358c16b086e 0x140c45980030082 0x3c441df893e8a07 0x15fc4688b33117a))))) (q (q (q (q (w 0x236470186bd0d22 0x190437e825708ba 0x1b4407986690cda 0x22a428182bd0506) (w 0x1a2c00180411b6e 0x6147a988d08a87 0x23640f0891b1a8e 0x231c45e816b0d22)) (q (w 0x16fc37b81fb1846 0x199c345854311be 0xaf414180030082 0x2e9c56345438a06) (w 0x2234468841d0372 0x2ccc2fc85f10d7a 0x210c46f86d90bc6 0x1e1447e86f71272))) (q (q (w 0x22cc06c8c0f118e 0x1a2c14182bd0a86 0x10433586670cda 0x2362001c5030006) (w 0x95c57385038806 0x22a212bc68b1b6e 0x22cc03488d11e92 0x22f2034c66b0cce)) (q (w 0xce41ff88b30896 0x22a446f88d1147e 0x5ac141841d1102 0x16b42d2898f0b56) (w 0x10400186bb0d72 0x1b2c4dd43ff8d16 0x239415b8543911a 0x22cc06c86b11442)))) (q (q (q (w 0x237c34888bd133e 0xa0c33688d91152 0x16dc6e883ff02d6 0x1a2c02080030d72) (w 0x115443b88b28d63 0x234434888bd133e 0xc35d888111b2 0xffc358868b0082)) (q (w 0x239445a888c8d63 0x95c45980691442 0x234446f88a9072e 0x3cc335866d11b2) (w 0x13bc14186bb083a 0x375c48c83ff02d6 0xc35c86b10b86 0x21aa034c68b0082))) (q (q (w 0x1bac12bc8c7099a 0xadc15e82bb1472 0xaf4472800300d2 0x1ae42d588a887ff) (w 0x1ac634580410006 0x1aec35885df1151 0x1a434580410006 0x90c0cd8e808bbf)) (q (w 0x220446f88d1006a 0x16b42d2898f0506 0x10400186b90ae6 0xffe2ef83ff0d16) (w 0x177e46c84510805 0xc35d83ff118e 0xe034868b0082 0x220446883391165)))))) (q (q (q (q (q (w 0x22a42e188808083 0xffe3b381f680d3 0x3192020c0411151 0x342434446b1853a) (w 0x6146604767877e 0x23cc468825d0c2e 0x2bac55d87430b22 0x1b2c3b388b3014e)) (q (w 0x19b434586ff0df6 0x20ec34788bd159a 0x5ac00188e301e6 0x278a37dc0dd118e) (w 0x23a4468819b0b22 0x257c57e847f10ef 0x2b34194868b077e 0xc471868f117a))) (q (q (w 0x234451788de916b 0x15cc2c885970d96 0x29c06c8abb11ca 0x37437d88b51166) (w 0x19b4345832916f6 0x1a3c45e8acd0cd6 0xc47180f31076 0x36ba37dc8c702d6)) (q (w 0x22cc4358a3b1a52 0x39bc5aa808f013e 0x2ab401a88370e3a 0x22f437d88a90b36) (w 0x5ac00188e30d1e 0x32ec1b546fb918e 0x22d65ec85231732 0x19b40cd8591164d)))) (q (q (q (w 0x237c2cb86aa9183 0x168429188b51876 0x239436588c111a2 0x112445980a701b2) (w 0x1a3c45e8acd0d16 0x13a248ec00311c6 0x1e6c27c84b508f2 0xc9c20d879f09b6)) (q (w 0xd1c1a18393063e 0xf343688b7105e2 0x34a4540441b81ba 0x23c04f886b0836) (w 0x1d4c3f88e6f020e 0x20dc41a89090e3a 0x11dc2cd8aad006a 0x5ac37d891d1152))) (q (q (w 0x3cc34588c71076 0x238c34788bd0d1a 0x131443b441b8006 0x1a3c45e83bf089e) (w 0xc1e183836a88ef 0x113c1948bd91d76 0x21ac79388d0896b 0x12d446f8ec11a0a)) (q (w 0x19b423b88e51a52 0xca42278a850cce 0x238c34788bd159a 0x3afa23bc68b0006) (w 0x230456084b584ae 0x29c33685971ac6 0x1b2c00188e3087a 0x23442c88c548df7))))) (q (q (q (q (w 0x237c75d88b505e2 0x13bc34586cb0df6 0x22f42278acd0652 0xc471843d0d1e) (w 0x234418488de8f37 0x2b0446085730b2e 0x29c21e879b1a52 0x19b419884771166)) (q (w 0x2cda23bc00311c6 0x1b2c3448ca30a46 0x2b343458991011e 0x238c34788bd077e) (w 0x24f4416479b8006 0x23946948a5f10ef 0x22f41df84470f36 0x166c07988290d1e))) (q (q (w 0x22a401a800311c6 0x28ba3cdc41b08ee 0x1bec64788df0b3a 0x2b34335866d0d96) (w 0x1bee053800311c6 0x29c37d8d291581 0x166c3cd88b30082 0x13bc23b88291152)) (q (w 0x19b447188810836 0x3cc00182530552 0x106e2cb89f48553 0x340a23bc2df18f5) (w 0x2a4c52a81850bc6 0x199c33685a10a46 0x123c0478a728df7 0x20b4355479b87ee)))) (q (q (q (w 0x37947168e9e923b 0x20b405180931256 0x90c20d493f9582 0x256e04280d48837) (w 0x155a4dec85304b1 0x1a22189c3130c4e 0x3ce400549f58a4e 0x28ee3088bc8945f)) (q (w 0xca46758c2f1016 0x113c45a85a1154a 0x148c34788bd0d16 0x278a522c6cb159a) (w 0x278e26283bf088e 0x2b34291868b11c1 0xc471868f117a 0x111c5478d7c94e7))) (q (q (w 0x154c3678a8e94ef 0x15a42ee80ef1cd6 0xaa40f085a30d12 0xefc3458acd0a46) (w 0xc471868f117a 0x223477d82589577 0x23cc49580a30126 0x18ec3c68e3d0916)) (q (w 0x17744728d2905d2 0x19b41df86890d96 0x5ac34788bd0cce 0xaa40f085a30ad2) (w 0x238c56685230d16 0xf1c3444ae78006 0x237c5088e6b164f 0x1b2c61d86ab0b2a))))))) (q (q (q (q (q (q (w 0x2b9c45980d911ca 0x168c2918aa51152 0xaa456681e10d16 0xc471868f117a) (w 0x2b9e16f888c9423 0x96404f81a110d6 0x238c33682b71582 0x241c3764b378006)) (q (w 0x1bfc5fd8e971c4a 0x22a42c781e10cd2 0x2b3434788bd0ece 0x2db600188e30d16) (w 0x123c74b87f911bd 0x2cdc5b686eb0dd2 0x20d43c389d30fe2 0x29942c78837105a))) (q (q (w 0x19a434587671152 0x1a3c45e8acd0552 0x20ec50888d102d6 0x231c00188e301e6) (w 0x24fa3b3c8e50d96 0x199c3368a650b1e 0x2844468800311c6 0x34244e0493f857a)) (q (w 0x237c2d4893f1152 0x1a2c3b382bd1532 0xaa456681e10cce 0x2844468868f117a) (w 0xc47180f31076 0x16bc1024767918e 0x61401688a9048e 0x241412e8b550ba2)))) (q (q (q (w 0x20dc41687870e3a 0x28842c4888d0d56 0x2b340f0866b0cda 0x29c154800311c6) (w 0x23cc5658204927f 0x2bac0058743008e 0xaa433680dd01de 0x13043764205814e)) (q (w 0x2d24274886b05ae 0x194c1028a5109b6 0x15bc053866b0caa 0xca42b6852b0d0e) (w 0x1a2c0f0868f117a 0x1b2c49f88df0b52 0x1d9c45980d911ca 0x231c0b58a1111a2))) (q (q (w 0x2b3415480f31076 0x81232ac00311c6 0x1baa102c2a9049a 0x13a443582d70982) (w 0x81452884db1692 0x15b4343852b0caa 0x784335868b0652 0x16a4053868f117a)) (q (w 0x2394365893f11be 0x23443b388b301b2 0x20ec463816b1422 0x238c56682a901e6) (w 0x26cc2e842058006 0x22cc10288a914ca 0x19ac50888d10ece 0x238c079883b118e))))) (q (q (q (q (w 0x1e3c17442058006 0x19b432ac25b11fa 0x20ee1ba83408ecf 0x1a223d9c48f0f65) (w 0x86436c493f8a46 0x20b43c3892b04b2 0x866333866d106e 0xdaa4e0c6110aa9)) (q (w 0x6dc4038ab1074a 0x534098812d0016 0x21fc0b8824700b6 0xae44358257111a) (w 0xaa415b84ef0576 0x238a1d2cd29040a 0xc1d28807959a 0x234452288a8874b))) (q (q (w 0x323c56085890b2a 0xdaa508c4ef0cda 0xd4c54285d9073e 0x113c2d783290ade) (w 0x20a450883a2873f 0x24fc295800b19d6 0xefc04788e11e72 0x1a2c4c884c5088e)) (q (w 0x1a3c45e820501e6 0x15a22b7c00311c6 0x148c6a186110c76 0x22a42e888d10b46) (w 0x2b1c17886e7073e 0x28443c2848f1272 0x29c21e8c0f172a 0x19b4345856f1166)))) (q (q (q (w 0x7841d282050cd6 0x238c34788bd0552 0x39b21cfc6cb0006 0x14a4295836b0986) (w 0xca4537856d150a 0x29922b7c4470b5e 0x1a3c45e83bf10ee 0x21de49a8a768ba3)) (q (w 0x15a42ee882709ce 0x168c2918a731576 0x15bc45488290ba2 0x3cc3458447077e) (w 0x22f415481e1040a 0x81600188e30d1e 0x4140af8dc50f69 0xcfc3b380790bde))) (q (q (w 0x15444548e6b111a 0x14cc4688aa50aae 0x2b1c78882f10bc6 0x15cc55c89391086) (w 0x1e1447e84a9092e 0x10f460789591582 0x22f410288b3014e 0x19b447188e50d1e)) (q (w 0x7841d280030cd6 0xc403839f0552 0xa7c42e40038506 0x119478e42058006) (w 0xc42e42a99bf2 0x11b478b8d6c867f 0x37e42cf82a9067e 0xe7e1968b7a8553)))))) (q (q (q (q (q (w 0x140c22c80ed18ce 0x1a2c154868b10ba 0xaa637882050006 0x223406284d31709) (w 0xadc15d82b910d6 0x15462b1885a874b 0x95412e45579c96 0x14f440087870ed6)) (q (w 0x16ac44f825585ee 0x19a4336868b0d7a 0x16340cd82430502 0x123c5c245639172) (w 0x24e412e83d9011e 0x14f440087ff0f0e 0x1074236889f05ee 0x2194443816d0ac6))) (q (q (w 0xaec15c819b0b1a 0x21d445c88b70502 0x19ac334866d1156 0x9544544563856e) (w 0x19b434586bd0b56 0x66c12182810cd2 0x331a12ac8df0b1a 0x58c24e8491199e)) (q (w 0xbb41ec8d650ca2 0x24243b589391036 0x14f440087ff0ff6 0x11b4454839705ee) (w 0x1634435816d04aa 0xaec20f82430336 0x22cc46f88d10502 0x19ac3348881118e)))) (q (q (q (w 0xcfc1d282a90de2 0x15445bd4255840a 0x158c22c80ed0d7a 0x1a2c19f83a504aa) (w 0x95615486f1040a 0x154647e878f1cbd 0x2344140819b04b2 0x954336888111be)) (q (w 0x312a12ac6f10552 0x5b443545638bea 0xc42e82bb0ad3 0x234414086928adf) (w 0x5642b7888111be 0x2dec2e4834d0246 0x140c22c80ed0d7a 0x1bc4154825510ba))) (q (q (w 0x95610280030d16 0x66c468861b1869 0x253c12c888d030a 0xa0436d88490f0e) (w 0x220446388e5093e 0x34a419f89851166 0x199c336868b0b4a 0xaa612a86fd040a)) (q (w 0x24003804b1a7d 0xcb4770885b03ca 0x140c22c80ed16f6 0x95437e82a910ba) (w 0xc129868b040a 0xaa617b8a6084ab 0x1ba44358f471119 0xaec15c86eb1e26))))) (q (q (q (q (w 0x15be12a82b70d96 0x22a4140819b0551 0x19b444088d11166 0x11b449485730cd2) (w 0xcfc22c8503131e 0x95410286b90d76 0x1b6a154c56f0d16 0xa0424f819b1276)) (q (w 0x231c47288d11166 0x199c336898f1102 0x1c69f456f9252 0x216c1a681e50012) (w 0x3b435f8b7b065a 0x24a4345850308b2 0x81419f8d290ade 0x95612982550552))) (q (q (w 0x8145f3846b10b9 0xaa612a80030d16 0xffa2abc5571845 0x48c12d81d1005a) (w 0x22cc2828eb710b6 0xcb40768e4b0826 0x1af42db85030ae6 0x90c4cb88d11bf2)) (q (w 0x220453c88df0502 0x13bc336868b1a52 0xaa4102833f08d6 0x1aea154c2550dee) (w 0xcfc23582a90d16 0x30aa102c255040a 0x131454842558b26 0x95633482548553)))) (q (q (q (w 0xd2a102c20511c5 0x15b42b5827d01d2 0x21747628f170697 0x1a2c28185ad03c2) (w 0x170c19643ff853a 0x2dec514856b8b5a 0xffc19f845901da 0x140a1ffc0030d16)) (q (w 0x216a2b7c46b1d8a 0x7fc09145d183c2 0xcb4209850510b6 0xa747028a290d76) (w 0x15bc23585d101da 0xcfe34583ff067e 0x48403880250401 0x1ce21ffc04312ca))) (q (q (w 0xa6c07844138b46 0x81419f88e28a0b 0xaec0b48c58840b 0x15be260836a867f) (w 0x19ac17b843307b1 0x1a4e1218d648ba3 0x12c39cc16d0249 0x209e01e81248ecf)) (q (w 0x2196334866d14c1 0x2a3a43ac98905dd 0xc343cd481f903e 0x199c33683bf11d2) (w 0x6fc02c802a8f37 0x221e0ee8a2280b3 0x2a44fc1e30ad9 0x5b44a648ab8182)))))))) (q (q (q (q (q (q (q (w 0x134c70348b78496 0x23be12688ee9173 0x2a49ac3971895 0x1a4a49dc0c1016a) (w 0x199c428494d8c5a 0x264616a86e890a3 0x3b324cbc4bf151d 0x113451e4a118b62)) (q (w 0x288e0608cae9443 0x19b40b480ad0ca9 0x29461c883468cab 0x1552530c19b04a9) (w 0x542537c317038a 0x29ce18c8061070a 0x1ed253bcb530db1 0x12d2542cedf05e6))) (q (q (w 0x95c23b44b58576 0x253c056888d10d6 0x20dc3c384b51582 0x22cc454843914be) (w 0x13bc1548a450d96 0x19b434586ff0df2 0xa1434788bd0d42 0x14c410285970c82)) (q (w 0x2c51d8c2e9523 0x1a2c1948ceb0b42 0x28ee291868f117a 0x2aee435817b1119) (w 0xadc5878acb929e 0x1cdc32885e30dd2 0xe5c41b88330f0e 0x28ec454843f14be)))) (q (q (q (w 0x1904142866d0d96 0x28ee10285970486 0x22cc10c84350d55 0x148c10286fb0b42) (w 0x10fc4698a5e8df7 0x34a447286fb1152 0x8142cb82851476 0x2b2a37dc5231522)) (q (w 0x2b0441b80ad0f0e 0x12d445984390d56 0x291436582a91152 0x1a3c45e866d0d16) (w 0x8144638531050a 0x4740168b64896b 0x230441b808f0ed6 0x1a3c45e80ed0d56))) (q (q (w 0x8142cb800310ba 0x21ac51e88b291a7 0xc42e833f086a 0x814142868f117a) (w 0xadc4a7888c9477 0x19b436586e902f6 0x34a442888e4948b 0x298653088d090a3)) (q (w 0x194447285e31489 0x1e1c39b886b1cc6 0x20dc41981691212 0x10fc1cb8aad128e) (w 0x1bec0f18aa51152 0x1a3c45e82430b2e 0x190435086ff050a 0x220237dc205118e))))) (q (q (q (q (w 0x1a2c37d8a458a0a 0x217434788bd01da 0x24f237dc2050006 0x1aac1e988b3077e) (w 0x24ac4b9825b0db6 0x397c3c6878f11e6 0x2a4425a8d2911ca 0x22f4333866d0b2e)) (q (w 0x291410282850d1e 0x1a2c29186fb09de 0x217434788bd01da 0x23921e9c2050006) (w 0x38440cd88d31476 0x291410282850486 0x22f4076868b118e 0x814001885d0d1e))) (q (q (w 0xd54013831c896b 0x12c1d58367023a 0x9cc4b2431d8c76 0x1a1c18e85711016) (w 0x22a43c4832919d6 0x23944f188b30872 0x90c708819b11a6 0x1a3c45e80ed0d16)) (q (w 0x1904142800310ba 0x81446884b50b12 0x3b434583d3148a 0xc42e868f117a) (w 0x1954435431d840a 0xa144dd817b056e 0xd9e10286cb111a 0x14e424782df1835)))) (q (q (q (w 0x2ba417b85d110d6 0x2144446836711a2 0x24144e9892b11ce 0x1aac41b882d1212) (w 0x22a437f88c70b2a 0x113422b84531166 0x19a4320831d083a 0xc42e86a104a6)) (q (w 0x814142868f117a 0xf4e593800a863b 0x38a43658b090052 0x2ab225ac5230c2e) (w 0x195645485d18b36 0x1a3c45e879b0432 0xf6237dc205050a 0x1c6c44682591b9e))) (q (q (w 0x2124421877f0f0e 0x22cc21a8851093e 0x19b469488e50df6 0x1bee10282850cd6) (w 0x297c15c88f5129d 0x6c4454888d087e 0x1b2c25a8b09116a 0x19b434586fb0c2e)) (q (w 0x148c142868f117a 0xc6237dc2050b3a 0x1b2c25a8a09000e 0x148c15486f51c52) (w 0x14045468a2e8553 0x1d432e479b877e 0xdac31c860b0cbe 0x1054273879b013a)))))) (q (q (q (q (q (w 0x1d62ce80ed077e 0x81421c82190d55 0x139c7128876813b 0xefc03a841503c6) (w 0x34a4472809d1166 0xc24198859b0552 0x141444086fb118e 0x3b434585230b3a)) (q (w 0xc42e868f117a 0x81418e88df050a 0x10fc54e8a6480eb 0x29ec43588a90576) (w 0x217433683bf147a 0xa1434788bd0006 0x22dc446409d840a 0x95415c88a90433))) (q (q (w 0x1e1c4e9886b04b2 0x230441b882d015a 0x27445984350d56 0xa14001885d0cda) (w 0x814468819b0b22 0x123c73488a8813b 0x1b6c55688b310d6 0x210c416885116de)) (q (w 0x96417888fd11e6 0x27469488e510ca 0x199c33685910336 0x2344142800310ba) (w 0x1a2c4638a45040a 0x217434788bd01da 0xdaa04ec2050006 0x2f6448142558972)))) (q (q (q (w 0x1a3c45e88a919b6 0x3b0a154c6f509de 0x21ac12b888d0442 0x1c5415d82b9011e) (w 0xaa421c82f710ca 0x1a3c45e89e31166 0x237c04e84ef050a 0x23440cd8591063a)) (q (w 0x1d6a154c20500ea 0x3a040fa87b5046e 0x21ac19e81750936 0x32406288a90016) (w 0xefc1fd8a7b0172 0x1aac24783d11166 0x20b42fe85eb0db6 0x23cc42987191086))) (q (q (w 0x964178878311fa 0xaa469488e510ca 0x199c33685910336 0x22f4001885d0d1a) (w 0x1d446882850d1e 0x3b42824075840a 0x1a24206856c8553 0x148c2ce84b503c6)) (q (w 0x21443658a61067b 0x1aac41689d31256 0x22cc45488c70b36 0x1074226845708a6) (w 0x237c154888100ea 0x21743458285063a 0x81434788bd0006 0x2e4405827c80eb))))) (q (q (q (q (w 0x1a3c45e80ed0d16 0x6c40e283d28553 0xc7636586250aaa 0x22a219ec6cb0679) (w 0xefc53d83f50f66 0x34a415c836687a3 0x81414484350836 0x44c06482a886cf)) (q (w 0x1bfc1b388b307a2 0x217435086fb11be 0x56434788bd0006 0x814463828900ea) (w 0x90c19f85688227 0x234404e819b11be 0xc42e88c70226 0x5cc102828900ea))) (q (q (w 0x27603a800310ba 0xcf446f86ff06cd 0x21440ac86a10d16 0x166c556882d1256) (w 0x114c46384571152 0x1d404e844d1166 0xc42e868f117a 0x20b44e98a61040a)) (q (w 0x22a4463859b155a 0x113422b84531166 0x217434788bd013a 0x3b452282050006) (w 0xc345885d117a 0x1552001c2050d1e 0x5b408e40758c26 0x178c1218650813b)))) (q (q (q (w 0xaa6060809c8227 0x397a193c3270685 0x230c556433f9212 0x1740a843678b36) (w 0x2b45a4405d89aa 0x11346ba800a87a3 0xdc1a143d381da 0x12d6096808c881b)) (q (w 0x2b322b4c9e90015 0x226c001c2050006 0x16943788924840b 0x19b6295889e8cbb) (w 0x23237dc6c71aed 0x1d6e1e380ef14d6 0x1aec3cdc5a50df9 0x39ea3d9c2991866))) (q (q (w 0x2232428c26f0376 0x7e411e88659db2 0xaec1304877830a 0x22d611e8c50913f) (w 0x2072460c45911c5 0x19dc4de48d38066 0xaf414088db0bfe 0x23d607489a891b7)) (q (w 0x236e0c9859311b5 0x20e2481c12d028d 0x5b41c648398782 0xe36074812d011a) (w 0xdaa49ec6f10d71 0x4b41e589e38df6 0x2e140a384c109aa 0x4cc49d805b02da))))))) (q (q (q (q (q (q (w 0x167c6b64a3b8d3a 0x28ee51d888c947b 0x237c51e88d10c56 0x22a414f869d17fe) (w 0x5b45394a459166 0xa44f981c9011e 0x30d450e818505e2 0x28f433685670ca6)) (q (w 0x2344291859f131e 0x29144728d291bf6 0x220445488b30502 0xa7c34e889b118e) (w 0x27ce2328f1708da 0x237c51e862b11a1 0x22a416f8bff111a 0xb4c0e44a619166))) (q (q (w 0x194c61a8a1d0052 0x263c51e85670cda 0x37ec46885230b3e 0x22cc1408a6111ca) (w 0x1a7446388811152 0x27cc44d8a61856e 0x119478b846d053e 0x66c17b8a2a93e7)) (q (w 0x1bc436d88e49457 0x1c6c4c78a3d1086 0x28ac1ed867311a2 0xaec05684a11da2) (w 0x22cc43582810766 0x231c44088bd1152 0x3c5c236829f083a 0x238c44d89f308ca)))) (q (q (q (w 0x16b41a549f39182 0xa6c0f0869d1e2e 0x9f408788ee8697 0x28ae14d81e10d3a) (w 0xd2e4f9834b11c5 0x1fe24f9c2cf149d 0x5a425082f71302 0x234446f89818766)) (q (w 0x22f445488b310d6 0x119451e8459083a 0x27cc463846d1e2e 0xbc45ce8a4a949f) (w 0x2234329823d143a 0x1a742918cd70ace 0x197447285a5124a 0x22341668c309497))) (q (q (w 0x242c29e8cf9030a 0x31d41ec866f0f92 0x292c468859305ee 0xecc0b484a10586) (w 0x22a4459886b11ca 0x116420e8881117a 0x19742328f1708da 0x238c4f98a4f118e)) (q (w 0x434748465d8696 0x19740f08d2301d2 0xd2e34e834b052e 0xf403289030015) (w 0x5b413e811b03c6 0xa4584465d8d3a 0xc6671486170632 0x274c4828bb715bd))))) (q (q (q (q (w 0x1474616490385ee 0x14f44818c210a36 0x293e34e8c529497 0x274c482819b1495) (w 0xe5c0894a4b85ee 0xcf437f88df0dd2 0x1812089c69d0d96 0x1b143bf82f306ce)) (q (w 0x2e7436f833d8d86 0x34a44728cdd093e 0x292c39b88d10226 0x1a9c41688331256) (w 0x220445482850b36 0xf34237841d1136 0x21ba089c34b0d42 0x1b6a1b3c285051e))) (q (q (w 0x127c5ce86df067a 0x220445488e51bf6 0x20b449582d71136 0x107408982b70d4e) (w 0x22ba089c34b06ce 0x3b4c30a85e1129a 0x13541b587550a52 0x22744428b850982)) (q (w 0x190460b433d8d96 0x1bb437f81310c1a 0x52e26981430296 0x1b2c08b8119067a) (w 0x293c49d865c822f 0x4340a5846e8233 0x45c0b6811901da 0x187c37f41178d96)))) (q (q (q (w 0x50c0a5c6ed0233 0x45c439886d09a6 0x317446841178d96 0x64c2f186530c2e) (w 0x45c3768657047a 0x134c440869d0d96 0x1cdc45981430dfe 0x20b4419876b13a6)) (q (w 0x22a42cd86a7106e 0x1a8420e889b1102 0x45e089834b06ce 0x45a19ec9130d55) (w 0x1b046bb411785ae 0x12fc1f186db06d6 0x2e12329c48f09a2 0x8f41734657818a))) (q (q (w 0x194c32b888d0cbb 0x1a7445988e51a52 0x20b449588371212 0x22041a5841d0d4e) (w 0x45c089834b06ce 0x234c3da41139136 0x253c0fc84930946 0x1dfc2f7823d0326)) (q (w 0x22a4472888d0b36 0x1e1c3b5892b1102 0x10743538837105a 0x44c44d82d3056e) (w 0x44e1a58367022e 0x278a08bc14b0dd5 0x52e25e84cf07c6 0x52c4468d8d11bd)))))) (q (q (q (q (q (w 0x5a44598b070836 0x22a44358e3f0576 0x226c365841d1102 0x44c1a583670d3a) (w 0xf8e0b48b068297 0x223209cc13904b1 0x2204454886b07c6 0xd2c15b841d05aa)) (q (w 0x21aa0a5c14b0226 0x20dc48483e3992e 0x194e20e88690d4e 0xd9c089814b1136) (w 0xae451d41138696 0x44c2318457056e 0x3940408a308297 0x397c46f40819b46))) (q (q (w 0x220432e888d116e 0x20dc48481130296 0xd2c1b3841d0d4e 0xddc4f682588297) (w 0x1b7c36186c50136 0x33745c487c514ae 0x220447288b3093e 0x44c231814b1a52)) (q (w 0x20b449588370f0e 0xd2c1b3841d0d4e 0x195e15d886a8297 0x52c4358e3f1165) (w 0x226c08984630696 0x52e16a8c7a8227 0x1d5612880971461 0x1c3a3bfcedf0271)))) (q (q (q (w 0x44c463486982ba 0x6640c480b08227 0x19e41dd8a3104b2 0xa2435388370f0e) (w 0x21ce5ea800a90df 0x221613e8b8d01d2 0x78434e82b9111a 0x2aa244ec1130536)) (q (w 0x22be14d81e10d3a 0x16bc104823105cd 0x234e14d81e1009e 0x239c4468b8d10e5) (w 0x31414d81e111ea 0x278e16f8142929b 0x11bc515894d11bd 0x242444e88d3115e))) (q (q (w 0x107414286a7106e 0x226c1a581130d42 0xae44428860913b 0xa6c0f0869d0576) (w 0x1a9c41b890907c6 0x226c1a5841d050a 0x44e4638113113a 0x44a442c03910ed)) (q (w 0xf4005489d93e6 0x253606e8c9a915f 0x2dc515c0c70015 0x29ae16888c51477) (w 0x166c48f82c311ca 0x22cc454828f02d2 0x293c463888110d6 0xd2c076844d08ae))))) (q (q (q (q (w 0x29ce44e8113052e 0xa3c546c23d05dd 0xa5c5278a6a9523 0xb6c548888c953b) (w 0x4344628aa5856e 0x2a764358169153a 0x138411b86c31ab1 0x292436d86df09fe)) (q (w 0x239416184a712a2 0x24ac3f888eb153a 0x20dc41688351212 0x21ac0b4828f083a) (w 0x220445e828f1d8e 0x29cc44e81130696 0xa5c137434b918e 0x1a740f08d23021a))) (q (q (w 0x78469180e911e2 0x44e34e81130696 0x153a1a5c2b90cb9 0x2ea232ec6170b66) (w 0x464375489d825a 0x31416f8b848233 0xd2c4404a7389a6 0x1a24706831c953b)) (q (w 0x130426a836b0a4a 0x2a744468c7f091e 0x292c46886cb0d3e 0x115c45988a905ae) (w 0x44c46c8585089a 0x241441b89091102 0x107444d86a7105a 0x75c452431d86ce)))) (q (q (q (w 0x2d946e189e5002a 0x251c46881630336 0x1bfc46f817b0486 0xcc435080f3116e) (w 0x223441689d30d96 0x20dc484876b0696 0x13541b5417b8d4e 0x29cc0bd846e914b)) (q (w 0x24241a5888d0d42 0x236420e86a7106e 0x226c18e88810226 0x22c4435417b86ce) (w 0x20dc484817b063b 0xd9c20e889b0d4e 0x185c37f417b918e 0x392539c6ed0dd6))) (q (q (w 0x2a1458e4a9d8e82 0x1b0c36287c50136 0x337424f8f0d0ce6 0x20b469488e51152) (w 0x5ec1b3841d0d4e 0x22cc0898457173e 0xddc4f64a85889a 0x272436f809b163a)) (q (w 0x161433986c30d8a 0x22f466e849f1e1a 0x24ac69488e511b2 0x27b620e86a7105a) (w 0x1cc4560c23705cd 0x102427080810e82 0x118c4548321080a 0x236445e88b310de))))))))) (q (q (q (q (q (q (q (q (w 0x3cc54289ed1a52 0x20ac3e781350226 0x107435388371212 0x226c440817b06ce) (w 0x226c1b386528103 0x206463817b0102 0x5ee47989051679 0x2ac21b3c6cb1321)) (q (w 0x292c1b588d11a96 0x2e143e884c109aa 0x374074810d1726 0x14402d81e504fa) (w 0x23642c38321083a 0x7c2329c2d71102 0x1f3c3b28b931942 0x15ba3a0c78b0f1e))) (q (q (w 0x1d041a549918c1a 0x22343a0c23d0326 0x161c190841d0ca6 0x2e4a329c88111b2) (w 0x20143e8855f1942 0x2b4768817b0cee 0x194c43582bb0942 0x23642c38321083a)) (q (w 0x22f445488b31102 0x116434c846d08ca 0x20408988e3053e 0x194c14088808ca7) (w 0x1d0614087408ca7 0x8a24f6c1e504f9 0x2e72114c61b0496 0x1f4402f81c518e2)))) (q (q (q (w 0x4340878b930016 0x1444f680dd01d2 0x19cc5ac4a85883a 0x2232565c0ad1da2) (w 0x220420e8741150a 0x127c4688acb10d6 0x22cc19085871bf6 0x119414088bd1152)) (q (w 0xa7c22c869908da 0x220469488e511b2 0x204089865311c6 0x7a617b81e88103) (w 0x20646380811135 0x434691817d14d5 0xa5c168826d04d6 0x7940be826a8ca7))) (q (q (w 0x2a1614b80ed1a46 0x4344f6817d1a45 0xa5c15b826d04d6 0x277c29e4acb8d32) (w 0x2c1e28c82f713bf 0x1eda593c1e51a45 0x247c1738169047a 0x20434f8a85056e)) (q (w 0xa3c35588371212 0x22042c288c7083a 0x9b2542c11311b2 0x12841ed808f154a) (w 0xa5c5e8886b02d2 0x22341c68ed8954b 0xa5c15b82c104d2 0x22141344b3791ca))))) (q (q (q (q (w 0x1c0c167838d0e3e 0x1b7c36186c506ee 0xa5c0798b370db6 0x20b449588370ed6) (w 0x161420e828f0d56 0xe3647288d91102 0x5a4442c2c3123d 0x23c00c838d10d6)) (q (w 0x239424f8b4b1392 0x11bc1d98331154a 0x2041e68a85117a 0x20b448288371212) (w 0x231c20e828f0d56 0x236444088e30b0a 0x29341f1438d8226 0x22cc065826d056e))) (q (q (w 0x1aac41b8909071a 0x1074471828f0b0a 0x22044638081052e 0x194a1c6c11311b2) (w 0x3a44f643e38d32 0x23440d981c70016 0xa5c6738185160e 0x220446c85870d32)) (q (w 0x1f0c0e88d48923f 0x2cec5a58d230cde 0x127c48f808f021a 0xc841f18acb11ca) (w 0x22a445983b30b0e 0x1a642368465117a 0x220446c838d08b2 0x44c20e8081118e)))) (q (q (q (w 0xe360b689668103 0x259e076891f8536 0x2d4060869f0ad1 0xa1471e82e6950b) (w 0x2cde47b86a69597 0x6141034b3b9936 0x2d260b6811a967b 0x2d4e14d80c50719)) (q (w 0x259a5acc0c10719 0x31c1374b6d8186 0x2d260618b4896e3 0xf6c10389051789) (w 0x166188805896ef 0x38fc4358a8512cd 0x238c076829b1136 0x23c45b84967918e))) (q (q (w 0x25ec26d8ea50016 0x1fc44b38b6d10d6 0x22a42c186a3106a 0x27a447188b3065a) (w 0x3b422c844d08ae 0x231c14d841d0d3e 0x6dc657496791b2 0xd3c46f8e83111a)) (q (w 0x9ec104434f8b82 0x2a16027829b049a 0x237c7418da51119 0x164468834f150a) (w 0x205a02cc04f0536 0x239c17388df0462 0x2c557888d0572 0x247c074829b00b2)))))) (q (q (q (q (q (w 0x3a0c4464059809e 0x6a4561434f91be 0x237c74188d08353 0x1bfa40bc5c10b76) (w 0x28e416b86eb1716 0x2c24788e503ba 0x30405a83db1696 0x11bc4358059011e)) (q (w 0xa6c1e683b31c7e 0x2044b388bd11b2 0x241441b89090226 0xa14353882d13a6) (w 0x16646388e3083a 0x148405881770abd 0x242448f831c950b 0x2b0e14286a7106e))) (q (q (w 0x6140db8eb91639 0x2ebc7104b6d850a 0x18bc2988da106ee 0x17141cb899d1b62) (w 0x81c118824d11be 0xc8447185830402 0x22322e2c8d91152 0x2c7400582b90352)) (q (w 0x7442e2818516da 0x138433c86750abe 0x43c20584091af2 0x248414d80dd01d2) (w 0x20cc39b88350ea6 0x22a41908b870b06 0x1f3c46c88b308c6 0x238c14286a71056)))) (q (q (q (w 0x31418e45c5883a 0x16445985c51586 0xa1435388371212 0x2044b388bd083a) (w 0x16646388e30226 0x17163d6880f0c69 0x8bc17a85f50bda 0x2cbc2ad853d17ba)) (q (w 0x1f3c49089d3170e 0x2676351882b105a 0x6f444688d10a32 0x32c1378185036a) (w 0x22a423785830642 0x238c45e88c7083a 0x20fe41f86da96db 0x13625a4c29b1691))) (q (q (w 0x237c468882d0be2 0x15cc2e085bb0d46 0x1f1477c88d089b3 0xd5c10582f1037a) (w 0x194c47282c309b2 0xcbc20e807100e6 0x13c5a4886b0942 0x226c5b684631166)) (q (w 0x23644b388e300b2 0x231c040829b0226 0x17d42f68c4886af 0x2f7427f88eb06e6) (w 0x1d444e987f1027a 0x1a8c41b882d106a 0x23440468577024e 0x6d40de88f1111a))))) (q (q (q (q (w 0x9b413782b7030a 0x21ac25083570d02 0x107408d81591692 0x22cc0278331117a) (w 0x259c4638b6d08c6 0x238c14d811311b2 0x49e04080591136 0xa6c09380e91d21)) (q (w 0x49e04080591136 0x2c25081dd16ed 0x30c06388f110d6 0xecc093808f016e) (w 0x2db4231804f1166 0x107447180591136 0x22f446c88c70536 0x166089808112ce))) (q (q (w 0x4aa093c5f51119 0x1fc072873d0e9a 0x1f3c3a88b930276 0x137427087c30f9a) (w 0x2b425083d107b6 0x1fe1d981690576 0x234446f82f71b61 0x36c2095c5b90b7e)) (q (w 0x9ec54b413d85e2 0x3a414d88870016 0x14f40e88b3c86af 0x14642bc82f7165e) (w 0x1ccc095835711a2 0x1f443ea89d30e5e 0x247c06e810f1726 0x1194459829b083a)))) (q (q (q (w 0x43e23688a90642 0x15a21abc5bf1279 0x4341b9c0c1016a 0x3cc03f886b021e) (w 0xc8423288b3083a 0xa6c34c846d1152 0xf46250886a80ff 0x23442bc8b07021e)) (q (w 0x10746738185037a 0x22cc1d9846d1152 0x43e03f889b08ca 0x2dc063810d0ad1) (w 0x1a6403f889b021e 0x23644b388bd00b2 0x44c040829b118e 0x3b434f839e80b3))) (q (q (w 0x20615c8a8c80ff 0x43e39e81d50e09 0x2eb2089c04b0139 0x64c04081f902b2) (w 0x44c03f439f847a 0x13660ac811c80ff 0x98412782511d55 0x8f40c9894f03f2)) (q (w 0x194e6ee87b48ad3 0x2a4239ec30f0055 0x390a3a6c169057e 0x16cc764475186ee) (w 0xb7c5f286ec923f 0x1ac08f496789a6 0x2a5e0768a8d8242 0x9aa59ec23d1b15))))))) (q (q (q (q (q (q (w 0x12c69f8b4985a2 0xcb4004800702fa 0x3b45bd89ed04fa 0xae44644b6d8d3e) (w 0xc342d9835296ef 0x14642bd8cf89717 0x2e562538f0c971b 0x1dfe3bf82511c61)) (q (w 0x2e7e0768a4f0015 0xae40c98a130695 0x12241e54ba78502 0x2e7c15ac689056a) (w 0x24003852b02fe 0x29ac16886cb04d6 0x4621e5c2970d3a 0xb7c269896717ca))) (q (q (w 0x293c51d4119818a 0x122614b80ed152e 0x259e34c80ed16f5 0x48c004800701b5) (w 0xcb442d804b03ca 0xa7c0768a9712ce 0x22e42a286ec81b7 0x216e36582d709a6)) (q (w 0x3994546827b10a9 0x1bc406284d31466 0x1b2c4c285ab1252 0x215616b8699053e) (w 0x1ee40b688af0249 0x1ee606288f5053e 0x30c40c0817f0569 0xb443658b6d0012)))) (q (q (q (w 0x1a6414f83cb14d6 0xad620f897a8303 0xa7c1e5c0cb1159 0x19cc337890e915f) (w 0x1aec3cd86bc921f 0x3a405a81208f37 0x2a5c4f488aa9467 0x48a455c29b01da)) (q (w 0xc4400580e900e6 0x16ec443835b06b2 0x2a535c04f0536 0x3145b04b6d8192) (w 0xc342dd835896c3 0x2d44554ba9809e 0x48a455c29b152e 0xffc0054bad82da))) (q (q (w 0xa6c0768b0113d2 0x281a1ffc1e10d3a 0x2db25dbc5a31cd6 0x1a7c45549b5936a) (w 0x296652c84f89157 0xefc4f480b907a5 0xa6c34f80ed152e 0x2db62df8e3687a7)) (q (w 0x1a644b3856b0d79 0x9c1bf4bc58536 0x2f260ee81a8804f 0x2332505c5bf1415) (w 0x10141ee815700f6 0x1e9c3e789051726 0xd0c0c881a30f4a 0xecc21082f71d2a))))) (q (q (q (q (w 0x2336190857901e6 0x2f4e05b80e90241 0xaae29382ab0305 0x27a45154bd583ba) (w 0x28ae14d80ed152e 0x32c1378eaf1ccd 0x6f44c98e7a97c3 0x10c065826f0356)) (q (w 0x2f4c5f041ab809e 0x2a0d5c29b0356 0x7145114be580a2 0x21aa188c3111447) (w 0x1d6a5fdce3f00a2 0x30403f475b816a 0x22340768bfb0016 0x38fc43589090696))) (q (q (w 0x231c21a86a7106e 0x21ac3ad8881051e 0xd025fec8c71c7e 0x2ffe21a89c909e2) (w 0x1484072810f0abd 0x123c3658c7e81cb 0x28c41ed82b71a52 0xbe407282510136)) (q (w 0x2e4c2708bff05e6 0xc845258b87080a 0x241441589210f9e 0x161441a8753105a) (w 0x1a9c41b89090696 0x43e1d98435051e 0x239436582df18fd 0x1486446848f093e)))) (q (q (q (w 0x13fc1ec83911a59 0x2d408e81590a42 0x14c4188800b01d2 0x20d43f8882d120a) (w 0x22dc2e34bff911a 0x66c4f282f106b2 0x274c5fd8bff11a2 0x223471f886b105a)) (q (w 0x1a9c41b89090696 0xecc1978435051e 0x236445e810f1152 0x12c07988e31102) (w 0x43e45e810f1152 0x236402c80f317fa 0x2fee4718881118e 0x23645fd869f021d))) (q (q (w 0x231c440805901e6 0x29641ec410f91c6 0x288c08e82f102b2 0x1fc441689050182) (w 0x884005411d906a 0x2234290811d0443 0x2344076869d086a 0x64c6de839e823b)) (q (w 0xf4110439f8572 0x292c1cf888d023a 0xa3c21a88a90b36 0x1dac3c389091102) (w 0x476076882d106e 0x1d6c08e832916f5 0x47634e88c701da 0x15c42ce82150c75)))))) (q (q (q (q (q (w 0x78c0d8866d0306 0x2720c1c5230d3a 0x288c0c1800b01d2 0x2c344e4808f05e2) (w 0xd2c468888d0a42 0x22a4195859b1496 0x1a9c41b8909105a 0x38fc4358435051e)) (q (w 0x37426c4221917a 0xc7c1c88b9309fe 0xbc4047835906ba 0x14842d089c907b6) (w 0x241441587cf11a2 0x1a9c41a87f1105a 0x237a1cfc3b3086a 0xc943cf8c73116e))) (q (q (w 0x37464d840909ba 0x274c41587cf086a 0xcc41d98559105a 0x2c05a811289b3) (w 0x66c09984d90552 0x1a9c446839f0b22 0x38fc4358435051e 0x20dc48482210696)) (q (w 0x22f421a828f0d4e 0xf444e800a8227 0xf6c04782d302da 0x241444685210306) (w 0x23441d98e3f10d6 0xa3c353882d1496 0x166c59e859b086a 0x20dc3b588a90656)))) (q (q (q (w 0x22f421a828f0d4e 0x474089804b005a 0x16471f886b021e 0x10d4440828f0d4e) (w 0x22a201ec8c711c6 0x3642087c39106aa 0x2c5c4468113847a 0x24245e8811d91ca)) (q (w 0x10d414786a7106e 0x3bf2110c881118e 0x3b454b8415011e 0x221447242a98d3e) (w 0xaa445e83b3154a 0x5a4250897b09b6 0x23642c2822110d6 0x20b448288371212))) (q (q (w 0xa3c35388350fe2 0xa5c46384351102 0xc7c199810e8443 0x3740ac840909fe) (w 0x43e1788121024a 0x24141d98aa50239 0x1a9c41b8909105a 0xba208ec28f086a)) (q (w 0x21ac154c1690586 0x2a94472811d0667 0x88424488bd0766 0x2424482803d1136) (w 0xa3c3538837105a 0x231c21a80591102 0x23c087403d91c6 0x20ac3e789c907b6))))) (q (q (q (q (w 0x20d43f8882d120a 0x43e1d984350d4e 0x98208ec29b0e71 0xae446882218342) (w 0x2abc16b888d14e6 0x47404780c10016 0x123c24f88e50d96 0x1e1c14d8a33021e)) (q (w 0x10d414286a7106e 0x38fc43588ab117a 0x16401e88e3118e 0xf6c047838c821f) (w 0x2e4c1a280dd09e2 0x22a42c18321080a 0xecc087802d009e 0x16446c88ab117a))) (q (q (w 0x38fc435803d0536 0x20b4482882b0f9e 0xa1435388350ea6 0xe7e46388e3086a) (w 0x246a26cc2411491 0x1b2c2d486e7030a 0x239446f8e970a7a 0x127c24883971992)) (q (w 0x26c057848f093a 0xbdc57089c9068e 0xcac6a388d10b1e 0x43c016804f1152) (w 0x1a740f083ff117a 0x24144e98753073e 0xa14353882d106a 0x238c463843500b2)))) (q (q (q (w 0x472087c03d0536 0xe7e44d80490186 0x3a4231dc69f1455 0xf402c829b17a6) (w 0x81a3adc10f1136 0x24140ee882d148e 0x23c06383db0016 0x18ec45e83b30eb6)) (q (w 0xe7c43584a1086a 0x2f4c47888c711c6 0x226c01e80590536 0xf601e8049021e) (w 0x43e14f80ed1759 0x23443fc8eb30d79 0x2e4c3e781e90fd2 0x15cc35e41e98642))) (q (q (w 0x4cc5bb888c840f 0x2c3e68787073f 0x1ce404780c107b6 0x22f420f83b30502) (w 0x14c43a085208c77 0x1a6445485c90642 0x148620f88d91102 0x285415c80511119)) (q (w 0x31cc390803880a3 0x1dac4e98ae316ca 0x13cc53487d90fa2 0x30406e800b00a2) (w 0x5b40928123011e 0xcc42db88d10336 0x1bc446f82430a42 0x124447286bb0d7a)))))))) (q (q (q (w 0x22f420f863b093e 0x231c0798a33021e 0x1a6444082070502 0x5ec7a84051853e) (w 0x2b415d81690502 0x36c45e410f8942 0x144435810f083e 0x220401e88c700b2)) (q (w 0x2934028c8b31136 0x1246459803d053e 0x2344178851913bd 0x7a445485b71db6) (w 0x37403988bd0766 0x4840928a97030a 0x30cc46c820719ce 0xf434c829f00b2))) (q (q (w 0x231c43584a102d2 0x18ee0c08b6689e7 0x1a6414f8967065a 0x37c468f86fc8e83) (w 0x37413e81d10302 0x30cc46c820703d2 0x21ac25081690d76 0x13cc0478741117a)) (w 0xa7c34c80510922 0x220402c88c7007a 0x75b9166 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,974901),(17,5111761502069097577110358390579333),(19,4706083593994918255770734557307016),(23,693273020434064477219677478917),(30,1117015863158816853),(32,8412670170694995583001),(40,569520125739403573242402766966),(44,123159866187894),(46,9334975842585475784852),(49,27179466782),(52,136904834613288),(58,8671001163216125796516),(63,569520125887135145771723309204),(64,11806168437893324152864),(65,129660319644891343849947155),(67,9224371956933029175443),(68,117658147291287),(69,609139043696168089408033308824),(74,12544200349672429264915),(78,7969700589106730533000),(82,1032473428561955796012945842181),(88,25388696716618210033680388),(108,4612122914324245553177),(109,5050889511435153070738875675377817),(114,32702415020820246376733982704368719373923556409348),(120,1108012514275565718),(127,1217083241523095607623700879409160),(128,136904701190300),(135,3579064713799662903325),(137,1441220603993759785),(139,76473782579678017731657901),(140,626472621544332765758779269273),(142,7969754634501483561096),(147,94565584183397),(149,54503398724103999278323755254926614598),(153,11611168925),(155,102761941677051505128251421),(156,119997251061348118198255645),(158,812148209537253565572877721670),(160,1121499673456353443),(161,1153060607123488925),(162,136904298930375),(165,1139548160047939757),(169,12986944727638819987479),(189,1032469801304868081667202785300),(192,626472923775787668866854092953),(193,1040457421292937379),(197,13134568226422339739683),(210,170159296342097310288254824220715179458564),(212,6789181034780524044424),(213,972894629648474265),(229,1026915284316102803),(231,1044936279962468516),(244,1526549657488974337965114407382749423509200438255237201942),(247,75264340179174479430852809),(253,9187586561773334487224),(258,1474679),(259,1121531561642492009),(265,107900798851210603804565552),(268,1085478021652226092),(272,93091014622876103306747924),(274,9335178538108174434461),(276,8892362071208375910540),(277,732891937394511141577309847560),(278,108203214755541699262816303),(284,13577312601638340780073),(298,1139539363686490316),(299,139103052759068),(316,1878069772077072444),(340,1441220606745313309),(341,1031428229658083491),(342,1121528809709043769),(344,8707655931443618734220),(345,9187550532427432140966),(346,12986944728738264948765),(368,1121506819476488249),(369,9187325326604520202397),(387,1053962173867958469),(388,72846340952479626855112776),(389,1121528813736173783),(392,69218419543264208958324869),(393,8560320691627646886052),(396,76473450461726245536760008),(398,1441237649175543861),(403,6653437518339196809129379049799688),(409,1441237651054927928),(412,3726625148993387438105),(414,1445722007819452472),(415,1950120765085360169),(420,5132068668660256978251992396046493),(421,1441182670641274921),(423,13135162738956682698805),(427,9335174032860353331369),(433,222658218901580),(435,140754468831405),(441,74355727069313478316703893),(447,574473094970082794893887996036),(451,36574359961389319372341284),(453,1153058408234418329),(454,6789163013784072274068),(463,93093302455990407146053652),(465,5192923331760982463072209833967816),(466,1139527813981249589),(471,1441218405238964249),(484,1031427681110368419),(485,1139527816062607513),(487,107598235323379625314517013),(488,85768417288277),(489,972895731307585689),(491,34155733455309678366236697),(497,1139547609486499993),(511,1040450275608174745),(513,14362271847),(518,54503702640835042062978554688285376516),(519,102763306745121806009704468),(521,69823915709445276012167301),(524,8707908163811694452905),(525,36574175403852947209396256),(571,9335178527112722489501),(576,2393564522011669832017055712936006),(577,93091900048575593386975268),(580,1040450275608273049),(581,8892375605650516189353),(584,569520125739349523999560368246),(599,14020088508100255383581),(600,32040076413534074370097180),(602,945842243478126739),(619,6936804533563037032601),(620,299617156988101168500916461600),(633,313096999622647785830828779874945988206633),(641,15436791927),(642,1108012513268801686),(656,1526545169309302975861076464323775196515697958445237575733),(673,1153060608197230636),(675,130307497607341),(676,77682671496800048541769881),(680,1391674411291418665),(683,9187518998433074970777),(686,108203214796077944535818278),(689,18777455061154226343705024264940322861),(692,419277059592018819716502193465081100206104),(693,136904835653801),(695,1139539363417915549),(738,4132570630349734379566),(744,1693419986854944809),(745,13134581738870691110980),(747,124826092376219787239112746),(749,13134617770966043172905),(751,1121522766153719927),(759,1711436585058664493),(763,14020088508101597700156),(770,33853944816854227697106988),(775,959367887847719065),(784,1896081971496026168),(789,34155881083312061513310249),(797,41377211396230432271489650850453061785),(798,2454463748535957978315109410734116),(804,562166743172481012388667231381406129405982),(805,13171484235866900856912),(809,980554900497293909560847433760),(810,1693463419175051305),(811,10469482549),(814,9335137994716479037604),(816,1153054011731583149),(817,10872832005),(818,4739256843879183885464533017260613799374135337),(822,1108013067185733795),(829,15237560108916392214578),(831,616565474747797331647309054101),(841,13577312605487772540969),(856,1121528813467664553),(858,89464237222579010401542152),(893,1139545961427427538),(896,30224768984008544149979140),(897,213862125879372),(898,216056316706820),(899,218255339962372),(900,207184276570128388),(901,220454363217924),(902,220459195646028),(903,26575487006),(904,224852409729028),(905,27447902238),(906,2454429084098647435464511446089748),(907,93394131665626430660116500),(908,3481897),(909,3449173),(910,3547417),(913,3252489),(914,3318025),(915,3219725),(916,3350797),(917,26105724958),(918,26307051550),(919,3481929),(920,26911031326),(921,3481959),(922,1062946280693858461),(923,3481969),(924,7969822188495894118536),(925,3252501),(926,64382716224268346938425477),(927,3252503),(928,5050889511435153070738875742486681),(930,3449113),(932,7969952819276252684436),(933,117110136283164),(934,11806461196058359046173),(935,3416349),(936,32946327961800136819097604),(937,3514697),(938,299617156065637861826647793683),(939,3350821),(941,4665508870056751282580652970147913),(943,3350823),(946,3449129),(947,7969898764533234868372),(949,3547433),(950,3186987),(952,3416365),(953,3481901),(954,3547437),(955,20468580382),(959,119997251061348118198296605),(960,111225344855152483302449200),(963,3547445),(964,7933045818128042238071),(970,1445722008759107640),(971,3219781),(973,76171514222282862323499192),(974,3252549),(976,3252551),(980,3449161),(981,2924887),(982,216061149134924),(984,1139548708931281097),(985,76171514222282862323499189),(986,217710416576588),(987,103915995889692),(988,75264524574548823240843417),(989,224307486343244),(994,113945870599076777038479420),(995,2535603291981925496576195246571593),(997,309517654065484471737709207577),(999,3383639),(1001,2810185),(1003,1080991469421510825),(1005,1085497816955584685),(1010,72845824258971043720675468),(1015,2892105),(1016,3514721),(1017,14611532742963090653213),(1020,106389641527147773028802592),(1021,3449189),(1022,3121509),(1025,2393604140929220610521119094079558),(1027,16644882551),(1029,752181410979061879),(1032,109958746873937),(1033,24629329950),(1035,107602995033756785946566701),(1038,218256615301124),(1039,75566940555442764249710789),(1040,279807093712985200344504336413),(1042,14020088513048594579485),(1043,7969822190145161560197),(1044,109961364316249),(1047,309521584181306451995967062072),(1048,123159664599129),(1052,999920078253891741),(1053,812120101274010199155186147398),(1055,309521886523486862689130184764),(1056,36573400627088853301493785),(1061,128657156366540),(1062,76171514222287810125824184),(1063,145687572529156),(1064,4624924244112600568749783971602580),(1065,93394131737694472273100836),(1066,76473745609624278130729113),(1067,6247616059698093977970143184322580),(1068,9150476839263364915273),(1069,76473155304806720170336409),(1074,99516876472364),(1076,217706389577757),(1079,164716273487739515904085936294871416668184),(1081,6789181034780524036242),(1082,1589803657569108000),(1083,732915213238365811758548197384),(1085,71333560125763489614766213),(1086,13909390023763541131300),(1087,127005204226211),(1091,8560320675682312282248),(1093,1139541005369638956),(1096,71334482607099957166186636),(1098,96717644507767400617549849),(1099,89464237222579010401542169),(1100,125906229502100),(1102,6936754982421794029715),(1103,11363446580123690835988),(1104,17784225822),(1106,1139539363418030237),(1107,107599010140684363212816420),(1109,972895728354697369),(1110,139100570427540),(1111,1139547609218064537),(1112,1441205210831036445),(1114,18135953568271215104360468),(1116,9335025395927688126617),(1117,13134568225872584187940),(1120,119311441272952),(1121,1697919185952612393),(1122,103366240968852),(1124,93089501971846010809688084),(1125,1107986674544222355),(1126,294034540367094739838975862231732125605896),(1127,25390430926758660729356297),(1129,96722588870248831891505208),(1131,25691629174821564790792213),(1133,37783433323414844936134697),(1134,9187527997932728279205),(1136,1126035161941205205),(1139,1441214006924058669),(1140,8449599696438547857609),(1141,106389051204313617468227613),(1142,106389641527145573267013661),(1143,1085494516138713224),(1144,99517145063570),(1145,3416373),(1146,959353042561564819),(1147,3088727),(1148,309521886523486864888958820437),(1149,309521886523486864888958517304),(1150,3449141),(1151,7140274767832844158814675718635550),(1152,3911115109376611991556),(1153,8458022326779873953882419053010980),(1154,3416405),(1155,139103926198485),(1156,3547457),(1157,3481957),(1158,6936804533563036999813),(1159,304565894498710806495960145956),(1160,257509664124904848196626546696),(1161,3088705),(1162,207261968826400),(1163,36574359943366671774187552),(1164,9445854497302610641065),(1166,1873563972419649592),(1167,72846488526425624830746772),(1168,3383655),(1169,9445854497302006636713),(1170,140754200363189),(1171,9445854497300731592857),(1172,140754200207513),(1173,3416445),(1174,3121473),(1175,37783433305407043966271513),(1176,2924865),(1177,209460992081952),(1178,18777536198221188249475163589616123972),(1179,9445854497302610616489),(1180,3514709),(1181,89070979195029),(1182,9335174032860353724600),(1183,1126035162276864210),(1184,8892375604547783336099),(1185,841869352860943665953132683284),(1186,9187564042126802395300),(1187,544997683224715296),(1188,11400632837985580810296),(1189,93091014622876103306788909),(1190,12618253056487828676693),(1191,93089501971846011145265193),(1192,106390084249006641569333277),(1193,959370086870974621),(1194,2656538334189280370692),(1195,990910679572750483),(1196,309512818362206001126114238489),(1197,6641530511650326749316),(1198,210471871788570615883090886681),(1199,9076798002144061595846),(1200,96718234970213145297395737),(1201,1126035161941237973),(1202,7969822190145161576581),(1203,9187487473785573523609),(1204,9335178530960543547549),(1205,9187478430294515327049),(1206,117110136389781),(1207,125906229436562),(1208,11806425146920106434585),(1209,3449209),(1210,139104731545810),(1211,1441205210294067225),(1212,1441205211099430941),(1213,12986944728738332057629),(1214,959370087072440467),(1215,9076770979996407218326),(1216,279804977834505926415185682461),(1217,309519165960682791220285775897),(1218,9187586561773334364313),(1219,9187586561773334339737),(1220,2892097),(1221,11843246596168608317472),(1222,37782916774041237798125600),(1223,1153058409308528824),(1224,9335137999114190028957),(1225,117112149655684),(1226,9445854497302611009752),(1227,8634107672321068671133),(1228,9076761955751567753362),(1229,477431043625173022),(1230,11053922017856247124002884283639241614580957683748),(1231,1153058408234655928),(1232,1126035162545143971),(1233,1044961020786016419),(1234,1153058409308528856),(1235,140754200232117),(1236,959353042360238227),(1237,69219378967641615043338372),(1238,13872496543863264829496),(1239,9335174025162698334392),(1240,13872496543861519851576),(1241,3088725),(1242,527423212047139118610511995016),(1243,2629941),(1244,9187586560124268388536),(1245,9445872513899338105005),(1246,2535568626940742267662800018358308),(1247,846777897163366547),(1248,9335110973118714773668),(1249,1031441426817654949),(1250,12544177830023884120084),(1251,12544330953511867547668),(1252,4464526444837890195512),(1253,959359640101134483),(1254,990912329042010260),(1255,9335178538109248176301),(1256,846777897163497635),(1257,3416421),(1258,3023205),(1259,1085494515131949192),(1260,3088741),(1261,279800141245657632876211240985),(1262,7969961814928219381896),(1264,299484376366985252406441711015806212939812),(1265,1153060607123366045),(1266,13134626772667739963428),(1267,6789194545579271938184),(1268,1107986674745630870),(1269,8560320698775009566884),(1270,9076834013345739980950),(1271,16712130759),(1272,126035128817739415976878100),(1273,12147990681),(1274,1126035162142490787),(1275,8523368657784919367830),(1276,1873563973359304792),(1277,12544200349122673451028),(1278,299615644354943002531531620377),(1279,299617156656127351709348855844),(1280,1121523865061220536),(1281,9335174025162698195097),(1282,1139511872942612644),(1283,8560329674634894188680),(1284,1153060609606656197),(1285,75264524430411644664053896),(1286,77380587593332631719485609),(1287,1153060609605869661),(1288,1153058409979617496),(1289,11843079942089057009684),(1290,18135953568272864036257812),(1291,1139511872942612643),(1292,846776247359135892),(1293,1139510223138218132),(1294,1062977070912282820),(1295,1391678813230661688),(1296,1139528917520195737),(1297,69218235075823471862808709),(1298,9445854489603344892057),(1299,8892362069009352695944),(1300,136904768684201),(1302,13872496543862190956600),(1303,8117540287063797285010),(1304,299617156065637861826647965716),(1305,7969822188495894110344),(1306,9445854497302610878665),(1307,1153060609606779037),(1308,2056316),(1309,99516675203221),(1310,75264487748623468942917830),(1311,279803768798005839645024526361),(1312,13872496543862190940216),(1313,9076761955751769170072),(1314,2821383227237376421005535423906557605838594089),(1316,36574359871293684304969760),(1317,8458022326779873935866370470617129),(1318,101167217746073),(1319,127005942374550),(1320,99139628415845147576139784),(1321,8117526774614708166803),(1322,8707908163813708046537),(1323,1711436584052031539),(1325,9335178533710127923373),(1326,51177732276707787242508639621372780564),(1327,13872496527367905673257),(1328,2776757235346781776310920194439517731210633269),(1329,304564685462062108636824903716),(1330,13872978430670982946872),(1331,1032467685131204872661195202585),(1333,8449581673792694198425),(1334,1324083581831913481),(1335,8707894651364685750405),(1336,11806479219252693016601),(1337,76473782579680766779424956),(1338,1391681012522385468),(1339,309521886043808464729033637924),(1340,141303955292256),(1341,1040449725517078681),(1342,8707921674611717644457),(1343,1085496718383685828),(1344,1441184869664423961),(1345,990912329042010308),(1346,267898183850559458318367060455063204363774692822237188),(1347,9076883580983483097286),(1348,77380587593335932066791632),(1349,8560320698775009304709),(1350,972878684850667668),(1351,1053968221517553861),(1352,11806461175717393932320),(1353,1040457422299799716),(1354,1139531116543770772),(1355,972895729361297556),(1356,309521886523464343041457225784),(1357,93090424327065744601022489),(1358,1801456345233416210),(1359,309521886043776916988835004441),(1360,940942028867007175288410308644),(1361,113643491687322366918598712),(1363,13872496536163998695449),(1364,1108003718182518937),(1365,812122821504678280811744927752),(1366,13872496536165609447465),(1367,95119098536089),(1368,1139539909952176268),(1369,2629913),(1370,217895582867772674451313967112),(1371,40877493244775926623789363320915697684),(1372,3514649),(1373,9445872513899336925212),(1374,71334187369106840803901597),(1375,732891937394506636878170759173),(1376,1441184869865873449),(1377,3428106078009332644806049286258741),(1378,13872496535615048327224),(1379,102761941677051505598177305),(1380,8707903660214080315556),(1381,4464508415593826091028),(1382,15436030071),(1383,693273021061321334668216442900),(1384,693272114366956623696335413268),(1385,16711622696),(1386,9445854497301805596873),(1387,14361993299),(1388,279792584832064211142947635220),(1389,693275741144415467583658205204),(1390,9445854497300865810585),(1391,102762421346446116274118676),(1392,102762421305910970848714772),(1394,107598567378293647781240873),(1395,139100905775148),(1396,102767107337414175651274781),(1397,10330613577174004998166),(1398,732891031327367254858969456648),(1399,107598567396306945705582628),(1400,9187586561772529057945),(1401,972895731106496665),(1402,13134568225872584286281),(1403,12544200349672563974212),(1404,2924841),(1405,2433305),(1406,8265123248502331818182),(1407,1441184869865725977),(1408,118209849376915),(1409,141304224751712),(1410,250093207523047756379608817689),(1411,2109625644956638054969594528473124),(1412,1085497268072390820),(1413,1031427680908976276),(1414,36573843380488864300204052),(1415,299612925157436706940099362845),(1416,76472122102469014796402845),(1417,7859159753297432486053),(1418,7969961814927749578888),(1420,1153058409308397769),(1421,959370087072440477),(1422,2454463747326441678226592547356708),(1423,959370087072440473),(1424,36574175475930881474142233),(1425,1785000614852978234564148115701768),(1426,299615645498785256886937845785),(1427,74357424223817503041855638),(1428,56826007514468830065565797),(1429,106389641527147772021833753),(1430,14056905430107817787460),(1431,108203214751036999385817126),(1432,9187509997279993208996),(1433,1121524411662311533),(1434,108203214751036998446268454),(1435,1544801200561127480),(1436,1153058408905760952),(1437,299617156287124908545306722326),(1439,8458527403595487221965543755251732),(1440,14020088508101262155836),(1441,11363464594522200285204),(1442,135252279476263),(1443,12544339963460102823956),(1444,139100570427556),(1445,102763306790159455309414420),(1446,574474001664461016664517189785),(1447,9187383881097264046233),(1448,267426484283635823224025587732),(1449,959359639899807894),(1450,84629271867924987473240072),(1451,299612924825269210623999549472),(1452,6789163013784072274053),(1453,74357129229059452648472713),(1454,4464643538976279822368),(1455,990910129817329812),(1456,9335025395928627650713),(1457,1785000614852978297614542898888712),(1458,732894659137843769623208861704),(1459,76171514222279013495808184),(1460,99517413490836),(1461,9187586552976436011177),(1462,9187564017383965507720),(1463,14020088511400132444189),(1464,828761848245592197),(1465,2454463743699664331974894932107293),(1466,116551789551637),(1467,11363446580124294914068),(1468,8412530538214551486492),(1469,9076807009343316213910),(1470,103368729025234195102449734),(1471,3088753),(1472,13872496541113680330839),(1473,213857293451268),(1474,8117414164280441512084),(1475,103367511445551387431854150),(1476,309521583221985670576189382676),(1477,72846230213461798211363014),(1478,13134644787066249257001),(1479,846786653983331405525146026057),(1480,4783844718827385991529109553223353022906834964),(1481,103367511405016791560798230),(1482,1032479775274808703494756999188),(1483,309521886523486856091791753272),(1484,1085493419445952713),(1485,13872496543863264444457),(1486,126035128795223068785541180),(1487,8523364137139036110980),(1488,13872496543863264419881),(1489,8560284664479895593158),(1490,1121528813467541702),(1491,29140078370836),(1492,69218973125754597615673497),(1493,75264192591702293503836308),(1495,178677753790540),(1496,8523395679932774949014),(1497,8892375604548789969065),(1498,58492968690803916469930165103328043077),(1499,8523427179287482089608),(1500,8892375604548789969060),(1501,8892375604547246391365),(1502,1693419987928932440),(1503,65289410679062857581273236),(1504,179772432990212),(1505,999917878962077849),(1506,9187487473785573286041),(1507,309521885453314471244691963924),(1508,828757450534707336),(1509,113643491687314119574618153),(1510,7221300422609028972431230869209108),(1511,13134568226422339821604),(1512,139100368904345),(1513,7969822201690033643656),(1514,1031428229859410083),(1515,119997251061348118198296596),(1516,1085496718316462281),(1517,940937193163656650380506791956),(1518,13134626775416653520932),(1519,1139548160517701805),(1520,7859141737248850124946),(1521,940872212958121492495334776862),(1522,1035923032588304516),(1523,9335174032859279851704),(1524,8634049121127664689300),(1525,1153058409979633880),(1526,1139547611097522392),(1527,26598581879527857667121157),(1528,70126147164364328548991108),(1529,75264155698213596261810308),(1530,13577312604388730732589),(1531,111225344855152482161369129),(1532,99136086609449551411879961),(1536,1153058409308422345),(1537,107598235323386771469148165),(1538,846777897163399315),(1540,846777897163530403),(1541,1153058409979502793),(1542,107598567364772951415431204),(1543,93090424327065744601137177),(1544,97018510885593555963060265),(1545,2695465),(1546,102762089264516544363667481),(1548,732894658104826098746225098777),(1550,9445872508950931800237),(1551,841829755338013664344149499929),(1553,1121523864994226360),(1554,9187586561223780016312),(1555,1121523315238314168),(1556,1837526928593756245),(1557,107598235323386772274618404),(1559,74357793397424946486722758),(1560,136901815607460),(1561,136904768684213),(1563,12544222866021097381913),(1564,279805582444985181619504750612),(1566,9076834013345740005526),(1567,4169401056556357066777),(1568,9076761955751567753365),(1569,3300891446510976957945329822559179296209051656),(1570,107598382910851810972770345),(1571,103064911087296951567622185),(1572,4132548103554900525128),(1573,2190757759251544668352068463411268),(1574,2109620692289638907222691686940680),(1575,13134568225872584024105),(1579,9445872513898734067869),(1581,1139539913710731452),(1583,1062976521022054601),(1584,12544222869320035377172),(1585,13134590746069945851940),(1587,1121522215726686392),(1588,9445854497301805670601),(1589,1121523315909402808),(1590,107900466539568310081847304),(1591,6936804533563640938629),(1593,973128469445687188618243383332),(1595,12544213862120780636180),(1596,84628312650745602659000340),(1597,9335178527112722612397),(1598,9335178522162772680804),(1600,1121497474433130653),(1601,12544182333624451440660),(1602,441055131074998500295708946842028263940121),(1603,139104127500461),(1604,1139514621720625180),(1605,12544182333624384331796),(1606,141304224686176),(1607,141304223629408),(1608,106389051208818866430148639),(1609,279807999890746473619910705156),(1610,99516675235989),(1612,3911115109377887330308),(1613,12618117933655130808342),(1614,1139541013557977306),(1615,1139541013557887149),(1618,9445872513900143747292),(1619,1062975421308764229),(1620,3542139695508324991006),(1621,61146779985817826891402325858598576158),(1622,886400735498763035597200547881),(1624,732891939054749633958316810245),(1625,1062975419295498403),(1626,584376917368210758811641995396),(1627,124825944703176459210506262),(1628,32702415033070578003113039550061421117133556039684),(1630,207261968826416),(1631,12544673261168609632338),(1634,200667986346060),(1636,3726688208735562776580),(1637,59489889687644719326815724927050891286),(1638,13134568228071808999492),(1639,89464606297072073175277604),(1640,13134563722822712401961),(1641,1441214007192518697),(1642,58492928665735029439857723021235650585),(1643,1085494519158710445),(1644,2535603290470620503972536155185177),(1647,6896281737849742154170767683862548),(1648,11806353089327075295257),(1649,1121499673456386205),(1650,2793801),(1651,136901345706132),(1652,815246651317002387),(1653,1040450275608436883),(1654,465521072037501319192173183004),(1655,1121522216397775029),(1656,10330559527380601511961),(1657,8449514110450958409861),(1658,7221379650771432515789579843346473),(1661,1121522213444755613),(1662,402935699645688325389375637773768901074952),(1663,402935699645688325389375223438204666552328),(1664,402940850465011764998108694722123990769672),(1667,1607853794636169276),(1669,32704756805980703324639807021816607174319845744648),(1670,15680241428791619616816),(1671,2892057),(1672,1873559571420086313),(1673,279800140766024272561253416985),(1674,279804977391657950812012093465),(1676,1022435876964696212),(1678,3209940653101696606212),(1680,3911101602428839280644),(1681,1107985025276780694),(1682,564567156804165031984178462917),(1683,299617156655933672185353617428),(1684,16911933493),(1685,2941249),(1687,101167217877161),(1688,9076761954102501728408),(1689,1121528813467664583),(1690,93091014604860055328292869),(1691,136901345779881),(1692,1121518367436087494),(1693,3023169),(1694,11843318661460032880688),(1696,299612925157432203340471992349),(1697,1153060609002873052),(1698,2089268946557811264937719763304473),(1699,9076838541686392299686),(1701,125905692565650),(1702,10920981438528873594905),(1703,16783288479585856710620094892066676758),(1704,1337602078436360224),(1705,693275741697817783197606526996),(1706,3246865667546287382536),(1707,1121531563320549577),(1709,765081099126245985893602328601),(1711,8560320691625230835845),(1712,111225344864159682825420845),(1714,111225344864155832655675433),(1715,279805582334304714428468559919),(1716,1153058409308160169),(1717,886400735498763035597200875593),(1719,693275741144415474181533311001),(1720,124825944802264998271008838),(1721,9335038908376978964628),(1724,1022571721747150195846537592854),(1725,846777897163399321),(1726,990910679707459780),(1728,19608344260406572436250161416688418884),(1729,103367511432038939215175750),(1731,1139511872942481556),(1732,1139511872942612649),(1735,106389641527148872540430368),(1736,1441220603993784365),(1737,13134969048988400787554),(1738,25389988015727166691123218),(1739,1607853793696514108),(1740,5050768170338354741428027044675676),(1741,37783396461468940426248280),(1742,9187586561772529033369),(1744,812122821726039217393512292360),(1746,1044936280230928517),(1747,2109598406346506581414622848909320),(1748,9187550532425552830630),(1749,196266852483104),(1750,75264081708555525170733222),(1752,812122821726079750339444654148),(1753,9187586561773334503608),(1754,1711436585461702716),(1755,9187586551327168594089),(1756,1121527164602867881),(1759,51179963641380741525400291212349866037),(1763,7969822190145161461781),(1764,108205022599515166208704582),(1765,693273021061321341265286209541),(1766,940927521757140248149421752349),(1768,9445854497302611009720),(1769,940942028867007175288410570820),(1770,140754200354985),(1772,140754200338601),(1773,7221300422609028972433430093930532),(1775,238048294404144),(1776,983017480694563784279371964420),(1777,6247130727656345772869639519543300),(1779,119997251354082093977337881),(1781,140754200436905),(1782,279805582444985181619504783385),(1783,13134635782615975370820),(1784,2393581855892634958362446972370964),(1785,103065280022179525270487078),(1786,3911146645022921293870),(1787,2535593383625575889178553089572924),(1788,1121523316177961144),(1789,2535551293663981850751986049654825),(1790,119697676230361338300080188),(1791,1711436583984922653),(1792,1711436584387829820),(1793,9187586560124268249257),(1794,1121514518205628585),(1795,8117540287062857719961),(1796,1769961385082691605),(1797,107598567396306946577735716),(1799,12987070831177568526361),(1801,1765463836863447070),(1802,1121517267924459668),(1804,13171520269061697765432),(1805,1693419987257458729),(1806,8523368657785120694425),(1807,940942028867007175288410374204),(1809,72845344643623477736407197),(1811,9335178533708785746077),(1812,1139543212379906244),(1813,91882494816277030928498725),(1814,14647169687227289714692),(1815,7221300421399992323735570958688292),(1817,8053089726611606090079232778870813),(1818,36573732731534774081331241),(1819,8892375579807966347400),(1821,8892371071810292359304),(1823,4464643543925759844381),(1824,13909331477518141374500),(1825,25390246441303525124358148),(1826,2454463747326441660207795185958948),(1827,940927521757140250348646473773),(1828,4612231007312170688537),(1829,118211795796121),(1830,7859218300090709074056),(1831,299614134341569300789526421540),(1832,7221379650771543236786418746949652),(1833,1711436585059000380),(1834,11363649242107258019859),(1835,959366238043406493),(1836,126035128867282862048190484),(1837,299612924972964776347271864349),(1838,693275741144415467583859531796),(1839,1441214007192494121),(1840,1121523315305283753),(1842,139104060407996),(1844,8117526769666905841817),(1845,125905424130194),(1846,8375812720143709257879),(1847,10330613570576129925140),(1848,8560194574893215719588),(1849,37783433377474536360345636),(1850,70125113957525223174865049),(1851,6789217065776431997076),(1853,68916741670855888258367620),(1854,12080062489),(1855,13134590746619634556964),(1857,13134590743870720876589),(1858,35893476559417857741561012497716887612),(1859,309517654618958859791048974396),(1860,66498890031626628634001540),(1861,12080840761),(1862,11543650353),(1863,128657693253789),(1865,7859263336088862007444),(1866,4381456082568430915963916080717860),(1868,75566940541931965434724498),(1869,32040260867454665727688722),(1871,119697676230361337964535868),(1872,8117346601489333903500),(1873,9445872513899741094076),(1874,122060220711059),(1875,127008962560169),(1876,8449581680390569533588),(1878,1126029112076771482),(1880,315819923882036185917635382057215989063816),(1882,1153060608667246805),(1885,72846304040972138493558980),(1887,1126020859833065525),(1889,8117346604238918361236),(1890,136904701575337),(1891,1693419986855059512),(1892,71335183677954748685951124),(1893,71335183677956398759051412),(1894,140754200363224),(1895,1062977070777917636),(1898,8117553784115227164812),(1899,89766911556991165378666532),(1900,99517413499026),(1901,75263602228335191608819848),(1902,20106967028006567832216418427947294761),(1903,1787958191875989522),(1904,9187586566721136828600),(1905,309521885268959629844599250964),(1907,14020088501504527933500),(1908,387334858734755858),(1909,8892389116999154548900),(1912,14610384316261884182573),(1913,8117553784115428565132),(1914,7221379654700699738004498948890644),(1915,1031441424804323485),(1919,140754468700348),(1920,1153060607928795293),(1921,1042382087253784138944807772196),(1922,51177732276707787242508639621372739604),(1923,9187509993982599512265),(1924,9335083946572678275229),(1926,126035128795207673676472340),(1927,990895282651873428),(1929,1153060609606656188),(1930,1153058409308135593),(1931,136903761911961),(1932,18135953568272864036233241),(1933,1031445275377049801),(1935,1080989268317118505),(1936,4990047236500270537724165036253369),(1937,8707709974640019669149),(1938,959366238043398301),(1940,1139541012484030637),(1941,76473782444563979448983709),(1943,132506923622573),(1944,1121531561441304745),(1946,8560320675682312306834),(1947,15680218908594258329668),(1948,990910679573217413),(1949,140754468642973),(1950,7221082577807133477003678033133604),(1953,117108861280405),(1960,228702445568032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1798905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14642fa8c4707b5 0x285c46f88d1111a 0x22a45b385bd0b6e 0x23c063800b0eb6) (w 0x220446c820709e6 0x21ac2508bd31866 0x12443a088bd0766 0x231c14f869900a2)) (q (w 0x107c4598059007a 0xf40288741117a 0x14602c88c71166 0x3b45cf80c10241) (w 0x34a46fd44919466 0xcac5308a4511ca 0x37e446888c71152 0x164459803d053e))) (q (q (w 0x13ce440889b0502 0x1442488699184a 0x164459803d053e 0x22a419489668923) (w 0x231c20f8433117a 0x1d6e087886a8e83 0x2204463889b0922 0x22cc01e80510e82)) (q (w 0x2604435449180b2 0x2f4445e88df1152 0x1ecc24485a50b56 0x23443a084911866) (w 0xa7c34c80511bf2 0x16446388b3007a 0xf6c04d80e480a3 0x1f3c49089050812)))) (q (q (q (w 0xbcc17c84e109ba 0x369c24087a50f4e 0x237c29083971556 0xc8446886bd0b62) (w 0x81c07988a9119a 0xa7c34c888111b2 0x231c02583b3083e 0x1d6c02c803d005a)) (q (w 0x226c06d88bd083e 0x16446388b3007a 0x234206dc0511102 0x22f445485b11d2a) (w 0x2a5c5b3884d030a 0xa7c0618bd119ce 0x39661988d90d32 0x21321a6c34d0659))) (q (q (w 0x37c446885b10302 0x47c691808f03a2 0x81c45481e901ba 0xa7c34c888111b2) (w 0x21ac250816900d6 0x259c45e841f01ca 0x14406d8c33069a 0x231c4598059007a)) (q (w 0xa7c34c80db0c76 0x36e02c88b3007a 0x292c17b87a70685 0xc7c19488a90b26) (w 0x23443a088c712ce 0x13ca072c29f1bf2 0x43c43580e50096 0xb444088c71136))))) (q (q (q (q (w 0xf406d874100a2 0x369a072c0591166 0xecc1cb82f70942 0x22f446f88a910d6) (w 0x15cc2d285ab17a2 0x39461987b30912 0x36c6fc874111a2 0x231c02c8051005a)) (q (w 0x22cc01e8699053e 0x30a43af8a6c80a3 0x17943198b2f07b2 0x312c6c08921120a) (w 0x4ac1cb87a50f4e 0x223450586bd11be 0x3a5417b81850342 0x146446685790642))) (q (q (w 0xa7c34c8e0311a2 0xecc463841f11b2 0xf47628bc5117a 0x36e459805900a2) (w 0x79c06d80690d79 0xf4028829f0d32 0x22f206dc0591166 0x22a419688cd12ce)) (q (w 0x234406d802d009e 0x236414f86991c06 0x22cc01e80511d8a 0x158c44640db80b2) (w 0x22f46c483970642 0xbdc4b386fd11be 0x1aec2b985bf0866 0x2dac61988a9065a)))) (q (q (q (w 0x236428c80db1136 0x1447018ec511a2 0x22cc01e829f0d32 0x27201ec8c700b2) (w 0x34a4437840901ba 0x3cc09a80c50232 0x1f3c01e83cd00b2 0x24241a5888d1056)) (q (w 0x238c1408e1b106e 0x392c45e8321063a 0xf4454832d087e 0x236470d88371212) (w 0x14614088e3118e 0xc7407680c500fd 0x236470d88371212 0x1fe44088c70502))) (q (q (w 0x36e1fb83c317c9 0x396062830d0622 0x98412782511b29 0x23440cd89e5163a) (w 0x46469480e5021f 0xf3402c80f3026a 0x20b44e98585007a 0x1e1c484834b111a)) (q (w 0xa0446c8e1b106e 0x242418e805111c6 0x231c46c8e1b106e 0x962028c28111c6) (w 0x102403d8019150a 0x123c4378f0d14ae 0x4641fd88e51a52 0x1640798135018a)))))) (q (q (q (q (q (w 0x24842c2803d079a 0xd2c446882d1256 0x2e1c41b87871212 0x238c70d882b0f9e) (w 0xc7417888c70502 0xc841a183450726 0x1d4c41b89090b0a 0x238c4638e1b106a)) (q (w 0xc3406d40e58502 0x464694810f018a 0xf3402c80f3026a 0x20b44e98585007a) (w 0x1e1c484834b111a 0xa0446c8e1b106e 0x22a4022831d11c6 0x22f4028802d01ca))) (q (q (w 0x20dc484807f1062 0xf402c88d91c36 0x238c46388810502 0x314076809c80a3) (w 0x2761d28d2880ff 0x155434483e71709 0x178c360818505a6 0x295c36f86db04b2)) (q (w 0xc5c4c940db818a 0x36c24783fb07ea 0x223408c818311ca 0x3cc291809d0ad2) (w 0x4d434e8281079a 0x94405840db818a 0x2c741308c03049e 0x36c468819b1c6a)))) (q (q (q (w 0x3cc454832b0b36 0x1dac3c38135079a 0x20b449589d3106e 0x238c14088310d4e) (w 0x36e02c803d013a 0x134c2f186df11c9 0x16846df8ec9091e 0x643a840e5818a)) (q (w 0x14f429d824f04a2 0x38d458e8261021f 0x39446885910336 0x24ac04e80db0662) (w 0x20dc416878713a6 0x16403f88310d4e 0x238c140803d079a 0x166c48a8aac80ff))) (q (q (w 0x5a41408e1d1152 0x20c45ae412b8576 0xa040b482bb0256 0x12fc274412b918e) (w 0x1d4c1a182f107f6 0x10fc2cd8aad106a 0xefc454831f082a 0x231c0768e1d1c96)) (q (w 0x9620c0c0c50d3a 0x66c71a8261021e 0x24ac07288d10b22 0x20dc416878713a6) (w 0x20c406d86a70662 0x27403f802d0302 0x238c028812b10d6 0xa0401e83cd00b2))))) (q (q (q (q (w 0x1f4c6d840519102 0xbc446f807f8812 0x2d8445c86f10762 0x223206dc321084e) (w 0x96433987b911b6 0x16c4468819b0502 0x226c34c829f130a 0xa7c062873881cb)) (q (w 0x1722087c03d00b2 0x261449486f110b6 0x1712095c699053e 0x156c72982370bfa) (w 0x210c0fc8853170e 0x66c3e789210e32 0x1df43c188fd0a32 0x19042d880e511a2))) (q (q (w 0xc8409588e50dfa 0x24a414088a9084e 0x1a644c28573118e 0x22f4087802d013a) (w 0xa7c01e80c5152e 0x226c02888d900b2 0xd4445c40e59102 0x16408780e516ce)) (q (w 0x1a6401e829f130a 0x37d2072c89b00a2 0x8e46c788ed0b9a 0x1cdc3f88d650ca2) (w 0xe5c17787910f26 0x43e21381690486 0x96441e8679196d 0x333c6fa412b9b9a)))) (q (q (q (w 0x1c642fe85eb0816 0x1e0c42987cf1af2 0x48406e812b0efa 0x3c347a841818336) (w 0x7a615d82810307 0x17f42f58df50815 0x4ac3be88530f9e 0x244408f823701ba)) (q (w 0x23c0c0802d00d6 0x23940cd84a703d2 0x237c2d886f111a2 0x22f42138321021e) (w 0xa04454832d12ce 0x26142b980591252 0x236434c803d053e 0x21ac15d88c702d2))) (q (q (w 0x93c2f98e42821f 0x274c12c8e7f0a7a 0x1e34008809711e6 0x66c1778911142a) (w 0x237c46882430a32 0x43c1988ee10b6e 0x39443581690576 0x220414083cd11b2)) (q (w 0xa7c4c28573118e 0x226c0288699007a 0x1a6442a879a81cb 0x23b43da410f853e) (w 0x1fc43bf8c6311d6 0x1e343c988f313a6 0x43c435816905de 0x22a40cd84270486))))))) (q (q (q (q (q (q (w 0x234445e83a511be 0x155c3cd85a50b56 0x26142b980e51bf2 0xa04028829f0d32) (w 0xf446380591136 0xb3444640519102 0xadc587823d01cb 0x212c1fb410f851e)) (q (w 0x148c1868b990c16 0x22a446c88d11d92 0x15cc2cd85850b22 0x5a420d88df021e) (w 0xa3c41889f310d6 0x9b415b8a97118e 0x21aa087c2970196 0x3664253812b859e))) (q (q (w 0x236444685190bfe 0x2344472879b059a 0x26142a488af0ae6 0x43c47186991252) (w 0x14414b80cb04da 0xf446380591102 0x5c0bb80b080a3 0xeec51882590abe)) (q (w 0x37420486790cea 0x3cc2c183211586 0x1e1c41589210f9e 0x43e1428ec7106e) (w 0x20c408787671151 0xf3446c88ab117a 0x6ac44d88c70536 0x38ba087c0c5026a)))) (q (q (q (w 0x22e444682f10342 0x46647182850232 0x474021887f0015 0x4644728e47111a) (w 0xcac6a388d10b1e 0x274c49588d31152 0x20dc41689090f0e 0x2d4c45e80e91d8e)) (q (w 0x43c34e81e107fe 0xa1446380c5013a 0x1440d5889b11c6 0x245a04ec059007a) (w 0xa14454843f0b06 0x6ac44d82bb02d2 0x27a44da410f91b2 0xa6c34f80ed152e))) (q (q (w 0x2a08ec04f0233 0x205c187888d1792 0x3a4039835b06aa 0x226c14d8121024a) (w 0x279a0c0c04f0356 0x324130800b030a 0x274c0c0808f0172 0x20dc41682310f0e)) (q (w 0x20c41978ec71492 0x43c027811d117a 0x238c142829b11b2 0x21ac15d88c702d2) (w 0x1440d5889b013a 0x3b1a087c059007a 0x43c1ff88bd122a 0x27443581690576))))) (q (q (q (q (w 0x226c46388e3050a 0x16401e80510356 0x2d4c06e80da813b 0xa6c4c280691252) (w 0x4f206dc1e70d32 0x2c404802b0ea6 0x8040e881dd166a 0x39ec01483f6821f)) (q (w 0x22ec322855a823b 0x274c39982eb0303 0x1f643e887d51212 0x61408e83b10812) (w 0x3a40338071021e 0x36dc090812501ba 0xc8421388df0ae6 0x234428c81e700d2))) (q (q (w 0x6ac44d83a51c06 0x1bf406d886b02d2 0x1a6414d89850b7e 0x23641e988bd1252) (w 0xf4028809d1d8a 0x32da033c8c700b2 0x47c3d283b101ba 0x10c03583451cf6)) (q (w 0x380c6db8067005a 0xe5c19084270ae6 0x16fc0f3806911be 0x22f434c829b130a) (w 0x27476288d907a6 0x164463803d00a2 0x3a346d58e8280cf 0x27a408581a9111a)))) (q (q (q (w 0x2e4064800b03ba 0x36c435816900ce 0x22f446f86fd074a 0xf4c2df88d111b2) (w 0x24a44c28e031d8a 0x6ac44d809d0d32 0x231c01e80510536 0xf1c25a403d80b2)) (q (w 0x2b1417b887c80a3 0x19e17f853c80b3 0x2763e4866f1e6d 0x150206dc1850a79) (w 0xbf44e4810b86f6 0xae4608834a821f 0x4865e08324823f 0x22b20d4c0eb00a1))) (q (q (w 0xaec5ae41e99476 0x6a605a81a88403 0xc42103ccc50c0d 0x7041384311808a) (w 0x19e0ce80668697 0x6761bf802906b1 0x17c0e28ab106d5 0xb5c63d84c109aa)) (q (w 0x3ab41b5434d8d96 0x16ac6ce4351825a 0x30c1528d8686ff 0xeee4c886e8874b) (w 0x1aea1e9c6eb1e26 0x1bc44ca43e7854a 0x12060638c6e87ff 0x3072244c4330ff1)))))) (q (q (q (q (q (w 0xdc4103449185be 0x12d62db8a54840f 0x253a279c52b12e9 0x84c60645218572) (w 0x9aa109c5f50482 0x35ea2abc2a1037a 0x18442a745638542 0xe5c5fa45698a4a)) (q (w 0x135a2e2c58b0bea 0x6d413445f3836a 0x1c3c71981388c77 0x34946be41398e5a) (w 0x9bc0de88508d83 0x32c5f083c30e67 0x1d0615b826c8e73 0x45a3adc3c11ae5))) (q (q (w 0x14944e0411785aa 0x1e6e05b826e8ecf 0xfda0aec15d0271 0xc3413887b39386) (w 0xc343d98a928f73 0x23c4486800a8f67 0x1f4e15089d1137e 0x266a3eac1850a81)) (q (w 0x17cc4464809846e 0xa8416182c110d6 0x10c18b8a228be7 0x1d04061886a902f) (w 0x30c73b48318586 0x21344df8ed8909b 0xdd4085485185b2 0x215640e82588217)))) (q (q (q (w 0x307c38287210075 0x216e33c824f04a2 0x213e01d80df109d 0x2f32437c8f3167d) (w 0xbb43c688f313a6 0x1bb243ec2430b1a 0x221626a887f8c52 0x97a2a7c5250a9d)) (q (w 0xe5427f425f8ce6 0x1ddc122449d893a 0x22ae2608ef28eef 0x28a2456c48f10dd) (w 0x26dc5a148af8b86 0xa0c11e819305ca 0x23363ce8300916f 0xf4e36582d707a5))) (q (q (w 0x3c3412d84971931 0x92c39a48d391e6 0x3b7a46dc61b0497 0x23cc4958dfd1bc2) (w 0x338454f878d0bce 0x266a2f3c2430332 0x1b2c51b48ed8bde 0x15a62dc8568921b)) (q (w 0x9b248ac6230dd9 0x274464a49178532 0x259e0f28b009237 0x10662dc86250831) (w 0x9b24c0c2951b11 0x4cc64a426d852a 0x245242fc85f10da 0x166c0fc44d589aa))))) (q (q (q (q (w 0xb3c134486d806a 0xf1c0778414922b 0x8a60e282289323 0x26d669789d119d9) (w 0x115634b845516cd 0x9ac42f80251369 0xadc16082c30e82 0xb340e1826a8e83)) (q (w 0x26d60968f0e90bf 0x26de1d9842307b5 0x37c24e0c5f115e9 0x169449249c38af2) (w 0x125c36d49c98dee 0x3b140a287d693bf 0x22c6d447d78b5a 0x1a647628451028a))) (q (q (w 0x10845c7408b83c2 0x10e435149e78766 0x209616188249447 0x25ba515c1b51099) (w 0x28ce1688b49137e 0xbdc2f88d07114d 0x12e43708e98946f 0x2cd2289c5130a1a)) (q (w 0x3582370c921168a 0x27bc7584a458482 0x291e2e18b6b009e 0x3942524c4c90dcd) (w 0x1b64421871b0ff6 0x28da525c5f105ee 0x23c5254a378b16 0x292e2c5874104de)))) (q (q (q (w 0x29662e0824d1ce1 0x2a412c92d1049 0x36d4469492d804a 0x299c17c88d39256) (w 0x10ec4ac84a9014e 0xd44366836a92b3 0x12ee25d84cb06a3 0x12ec530c05b1d41)) (q (w 0x29b601a8ca894d3 0x29b2542c01b1039 0x3f607e80f91916 0x2a536ced71a99) (w 0x2de45b481c114d2 0x219e43388890266 0x22263a287651885 0x2da2534c15f0e1d))) (q (q (w 0x34cc5d24aa58382 0xa7c35d4aab88ce 0x2b0e266890c955b 0x18a626486290ddd) (w 0x1bbe34c829917cd 0x10ec5258185146d 0x108457047418e82 0xba411d815c946f)) (q (w 0x576484878705ce 0x22ba525c15f0e59 0xa740454ae388ce 0x2c5e37b8dd48117) (w 0xc843e78b7d0dc1 0xecc57087c30dc3 0x1fdc06d8ce695c3 0x146457086e1011e)))))))) (q (q (q (q (q (q (q (w 0x36e1d982f70d32 0x8924d7c5c3135d 0x119c6004ae185ba 0x2cfe30f8366967b) (w 0x73a5a2c1bd1861 0x2d4e2dc82a3037a 0x280a5b3c6f31bb1 0x1a7c55442a7854e)) (q (w 0x2aa621e86a69407 0xa845268d2f10c1 0x28ae1508a2a90c3 0x266a5b4c0dd1725) (w 0x378a5b5cc7918ee 0x2840814b79849e 0x6c1ee4b9f82ca 0x28c454d867916f2))) (q (q (w 0x20b448288370f0e 0x2de6053843d0d4e 0xe62100c1650401 0xe66326864f06e2) (w 0x26c5d6c25104b5 0x235634e88d49783 0x34ca5e2c67507bd 0x27bc0fd4145828a)) (q (w 0x19b634e866c83f7 0x2e824c8c69f1321 0xc71f4ba18006 0x36614180d8979b) (w 0x3c2242cc43f10b1 0x16dc0f74bd38982 0x122e2ce848a83df 0x38725b7c2c316dd)))) (q (q (q (w 0xb4c1a84be18892 0x2cbe3488b2e86a3 0x279a47ac0bd11e9 0xb5c45549e78d22) (w 0x221616f88849157 0x270a25dc2d30975 0x1a341c349c38d22 0x104e2918412870f)) (q (w 0x2025a6c4571699 0x27243eb40818502 0x148614085208faf 0x2c72518c0031461) (w 0x1a7c5bd4b1d8006 0x2f960998ec296f7 0x3c624fec29313f9 0x1a7449f4be78576))) (q (q (w 0x2276169889c927f 0x47a45ac2b91169 0xc3aa411f8502 0x1ce615087388eab) (w 0x291a2f9c2b70be5 0x2c5c0454a4788da 0x2c5e0018b728117 0x3b725b9c2831bcd)) (q (w 0xae445b4bf58af6 0x8060018200916f 0x3c825fdc4931bed 0xb044764bfd8892) (w 0x2ffe3358cb891db 0x21025a6c5af1699 0xa2471a48418516 0x2f9e1418be69803))))) (q (q (q (q (w 0x106a282c69d0a09 0xa0445a441b851e 0x291e1508a46916b 0x3c0a603c2c71c8d) (w 0x1a345fa4c118be2 0x18f62c7863c97eb 0x2c1a51fc441147d 0x10cc4814b078af2)) (q (w 0x80614182009207 0x2f525fec69d17f9 0xaec0ae4bd5835a 0x23b611988ec82bb) (w 0x179a5ffc3b317fd 0x19dc29c45e7857a 0x158e16b8562982f 0x1f5e3eb86fd1e29))) (q (q (w 0x5a417589890911 0x3bc02849898942 0x306e0be827c80a3 0x3c2536c19714d9) (w 0x2052078c2950d3a 0x71c13748158ebe 0x1ff436d4c1d818e 0x1ff62bd85190a7a)) (q (w 0x273a46ac69911a9 0x12fc1a84c1f85b6 0xf2610c9b509a2 0x209a612c46b040a) (w 0x2a3c1f948278192 0x1a1634286cd0d9e 0x2a385c70b1539 0x15343368a9d8052)))) (q (q (q (w 0x30b6291859d1612 0x30d618b80c907f5 0x2f7a0a5c6cb0295 0x14947754bdf8d96) (w 0x272459c85029877 0x3362621c6f70532 0x311e14682c10bfe 0xee623d83b90809)) (q (w 0x2bf41b2847f0d81 0x1b0622583bf1a72 0x2a57ec2cf1635 0x314679c8b1b817a) (w 0x1fbe27e87ef0689 0x2442629cf391d11 0x284c1744c55847a 0x284e1418165013e))) (q (q (w 0xfd262cc0cf02a1 0x24c5eb4c5198a2 0x21c262ecb731dbe 0x228a438c57f0b02) (w 0x21c643888790b32 0x156a43cc1b91289 0xa0c62e451f8a3e 0x18642a648a3857a)) (q (w 0x1cac3de839c98bb 0x31961678952873b 0x2f9a637c19718a9 0x22d2638c2410342) (w 0x27c5914c75813e 0x8f46a88aec98ff 0x2a3c3648ca495db 0x2fb47148a8707da)))))) (q (q (q (q (q (w 0x325e37885b10d2a 0x326634a85ad0d6d 0x1edc43182d31105 0x32863788a349107) (w 0x328e343852b18a5 0xc341ac806f06a5 0x32961a8800a86b3 0xfca654c19b1685)) (q (w 0x244b34caf860e 0x1bc460549678532 0x30cc46e8c40996f 0x1a6414c8c31122e) (w 0x11842db835891bb 0x1a6460289989883 0x32ee6b8882a9973 0x33061ee86791461))) (q (q (w 0xbdc352882d120a 0x227a661c58f0872 0x10b4351489f815a 0x6342414cc58b1e) (w 0x982663c707103a 0x336666380af033e 0x178c445859114b9 0x124637a84909117)) (q (w 0x2976750806106a1 0x29820a7c05b029d 0x1b347564a618176 0x1246266849099b7) (w 0x2a6a664ccc90a79 0x1b144ef4a85950a 0x2d062548b4093bf 0x1b7a66ec5910d55)))) (q (q (q (w 0x394c4cd84a90bfa 0x219c45f4ced93be 0x17c455048678f6e 0x6140e188670b1a) (w 0x2cea3dbc7b71862 0x180c36f48678d1e 0x71c13844a98952 0x3341a541c7819a)) (q (w 0x1a3c59b8d828697 0x22561468894917f 0x1aaa06dc0db1179 0x15cc06d41ed83da) (w 0x249459c88d10876 0x1bdc6e888a911b2 0xa645558c431392 0x303c54289c481b7))) (q (q (w 0x212442187870e36 0x277c48049c5814e 0x2a163c388a29393 0x2aae4ac87d113cd) (w 0x6644958b4111a5 0x10f451841998f1a 0x2362469c0a70506 0x16f419487830cca)) (q (w 0x10465483a9174a 0x1bdc46886b11102 0x114405383cd0616 0x19960e889c28617) (w 0x64c5338bbb1119 0x2b444ae8743030a 0x29c63485b11152 0x4ea358c6f70d32))))) (q (q (q (q (w 0x19d4324413b8942 0x255400a83dd0ce2 0x42427284fd1b1e 0x192639887e318c2) (w 0x83c6c780010075 0x424630864909ca 0x1cc43f1870f0e46 0x7c2107c0630ede)) (q (w 0xf6a324c58d032e 0xb747804723876a 0x1dbe16d89ba8e63 0x2c72297c52f0d11) (w 0x28724aec1a11c9e 0x3bd24ddca090c46 0x270e2c786a913b2 0x1a9a504c451134d))) (q (q (w 0x2d5a533cc370cd6 0x187c468888d0b22 0x106e20d88df0c2e 0x37ac65b86170081) (w 0x95c16e86ec966f 0xa5448d4b3b90d6 0x26cc4fd491b84da 0x1094376848f0d4e)) (q (w 0xb7448d4b578d1e 0x3743a28b9e974b 0x12a44ef88ec9777 0x23b6484892b05ce) (w 0x2f8e5a089df17c5 0xba433386210f1d 0x2f8a310c16b125e 0x310e17482e702be)))) (q (q (q (w 0xb9a653c527194d 0xcf61218597067a 0x1b62310c43d0c41 0x123c28849339266) (w 0x136c07a839113f6 0xc844f38409068a 0x14460ac83b30d22 0x220e2fc8883122d)) (q (w 0x29b225dc4bb14c1 0x16045724a618bea 0x2b9611d8b7894db 0x8ec5f189c514d1) (w 0xd14179839c938b 0x7dc0eb82f38686 0xe762c387630f4e 0x102427180f518ed))) (q (q (w 0x1e943f387cf13ce 0xecc21d82f30e26 0x144207ac6910642 0x1d843b487cf0ea6) (w 0x241407a81d703ee 0x10ec277815f073a 0xe761908587006a 0xbdc77a8a0f07c1)) (q (w 0x5ac54045118b1e 0x1e9e41282e88ec3 0xb961728ab319e1 0x1f9e17489131551) (w 0x1e9a412c61d1491 0x1e9e0b287e70cce 0x25cc3c6890514cd 0x90c17249138f1e))))))) (q (q (q (q (q (q (w 0x28420742e582ca 0x262e4c582e8881f 0x1fec48488431885 0x5ac3f34a499002) (w 0x1e841928b9294cf 0x36e34c80da9567 0x8dc1798ce501e9 0x13bc2c38321073a)) (q (w 0x3d60af8035084a 0x15b2179c48509d9 0x3d446c852304e6 0x1042d88dd10d62) (w 0x355c0a288811152 0x190434c83cd1bd6 0x226c18588bd0dee 0x4ac13640db81b6))) (q (q (w 0x27c444d808f0142 0xba4472878d01b2 0x5ac34c829d06ae 0x3d647180db118e) (w 0x2bb44358c811119 0x22a44688035160a 0x5ac34c8c0b1ba2 0x4ae14c80db118e)) (q (w 0x41c1c981571011 0x1b0c36280351a02 0x1d943f8898b09fe 0x127c49788a90e8a) (w 0x239422a878f0f26 0xa6409586f105d2 0x36c463843702d6 0x1bc459b83668257)))) (q (q (q (w 0x36445b88e5111a 0x2204095889b014e 0x231c0b583cd01ea 0x11c2095c8e301b6) (w 0x51649289a70b7a 0x23c43582cf122d 0x1e3448289f1186e 0x51437882e911ca)) (q (w 0x231c0b583cd01e6 0x51645e83b301b6 0x239444686f1167d 0x226c05380d9116e) (w 0x3d40958881028a 0x238c06d88c702d6 0x18a430a825481b7 0x2bd446c40f58dd6))) (q (q (w 0x380c599806911a2 0x4ae34c81e70116 0x51621d80351111 0x1b7c44684ad0f6d) (w 0x234446c85f114da 0x5144548cef18d6 0x334c3c6878f1256 0x292409588810486)) (q (w 0x28246198a790ae6 0x237c34c80f30532 0x238c22884ef01b6 0x29e4524812a84ab) (w 0x3cc14e8a291672 0x114427780db11be 0x664689412b91c6 0x66605388df19a6))))) (q (q (q (q (w 0x276c17281931575 0x22041e688a90082 0x345446840418d96 0x239453c804118d2) (w 0x226c09588810332 0x237c471869904aa 0x2232095c4ef01b6 0x594120886b19f6)) (q (w 0x237c47182e905ce 0x250c2af425581b6 0x1e2c3c68921120a 0x744673808f04aa) (w 0x238c5a981bd0b72 0x22a406d88df0afe 0x9544e088d084ab 0x236428188a90642))) (q (q (w 0x3cc524808b15c6 0x22f421280db11be 0x236212ac8e30256 0x21ac46888a91bda) (w 0x1cc45b389af1e2a 0xa8c12a88e514f2 0x13bc06d88df11c6 0x51212ac12b117a)) (q (w 0xb3c46e41458b32 0xa640a288a908ce 0x1e3c482840f10d6 0x1a640798cd30f1a) (w 0x90c09588bd11c6 0x36c46f82551102 0x22a423386ee828b 0x29e4398886b05ca)))) (q (q (q (w 0x954440814511ca 0x13bc06d88df11c6 0xb9c63c89c4828b 0x25643c687431502) (w 0x23446ec8a791556 0x2b8c46c88a91872 0x237c47180f30116 0x29c21284ef01b6)) (q (w 0x4ac45e81451136 0x30545078c4e8117 0x1e143c189391216 0x2cf446888d91952) (w 0x1b2c020846715aa 0x22040cc88e514f2 0x51444d80a70116 0x4ac45e83b3084a))) (q (q (w 0x237c471869909de 0x2ccc491404181b6 0x127c37e889b0dbe 0x231c34c86d101b2) (w 0xa8c16e82e28117 0x83431885d68257 0x15c181851b0bda 0x1c8439387970f5a)) (q (w 0x11f4007803b12aa 0x31e424483e1168e 0x4ec09f897b0212 0x1d3c3c580a10942) (w 0x1e3c3a2878d120a 0xba43c987f1093a 0x1582007c43702d6 0x2364317803b066a)))))) (q (q (q (q (q (w 0x9f439081d103c2 0x2b1c4808705053a 0x19e4127801301ba 0x2bac0848c610cee) (w 0x29c6078a9b1782 0x21ac095889b0006 0x79c04588e5001e 0x1e2c49088e30d32)) (q (w 0x1e34495890511e6 0x1fc424e878f0e8a 0x36c46f82e90f26 0x104463843702d6) (w 0x23c0508882801f 0x238c24f89f1131a 0x231c0b582e90f1a 0x3c44082430082))) (q (q (w 0x15e12980db11be 0x28140e089670015 0x2364536888d142e 0x237c6338c2711a2) (w 0x24b2045c2991102 0x30c448b8cb902fa 0x4ee14c82dd180a 0xecc09d8c3710d5)) (q (w 0x15c472808b117a 0x274c48288e301e6 0x22a40b582e90f1a 0x237c007888107ae) (w 0x15e02088c701b6 0x1b2c16a848f18f9 0x5ec65488e5111a 0x226c05380d9116e)))) (q (q (q (w 0x23cc007888100ae 0x5ac21b82e90f1a 0x23b2007c041118e 0x1f9c41b882d02be) (w 0x106007843d0d4e 0x15e43582cf1235 0x1cd206cc00f0f4e 0x2a6c36c81850bc6)) (q (w 0x20b444687871256 0x1043398231106e 0x29c4698acb0d4e 0x10f406c889b0006) (w 0x36600787a710d6 0x2ec55e8cb50015 0x2344585861b0386 0x223467682d90696))) (q (q (w 0x44c0af8231046e 0x242449582e905ce 0x22a452f8837105a 0x237c3d3886b079a) (w 0x10f406c8881067a 0x33a400540db801e 0xd2c0e18941027f 0xc24020888d05b2)) (q (w 0x21ac31088c70b66 0x220419e88df0f4e 0xcc4007843d01b2 0x84005404181b6) (w 0x33ac75d835b0cda 0x169c1d4844f0652 0x57c11b8cec8043 0x242449582e905ce))))) (q (q (q (q (w 0x16443558837105a 0x29a206dc00f087a 0x1f9c11b8837150a 0xc0538acb0d4e) (w 0x36c46880411136 0x3c21e80d91102 0x274c28888a88083 0x1e3445e8021120a)) (q (w 0x1f9c174868f159a 0x1cc443581650142 0x1b2c007843d0dea 0x3c206cc04111ca) (w 0xba4566878f1776 0x2e9443581650fce 0x104472800f087a 0x594398886a81b7))) (q (q (w 0x299c3f388c7191e 0xc644684145801e 0x1bd441280d90042 0x2b3446f86cb079a) (w 0xcf40a2868f117a 0x239421e80db1102 0x15ba010c00f0082 0x22a471386ed17b2)) (q (w 0x25cc4358a5f05ba 0x106c174878f1226 0x22f401088c702d6 0x237c0a2868f159a) (w 0x1b2c007843d067a 0x36c440804111ca 0x2b0c5728c8e8043 0x2b2c3f3886b02be)))) (q (q (q (w 0x104472843d0402 0xc53388c7014e 0x3e00780211136 0x37ca010c2d51119) (w 0x3b8c20783210cde 0x1144435808f117a 0xb3c37e81d119ce 0x2d4c5a281bd1c06)) (q (w 0x15fc47286991bb2 0x22a446f87d711b2 0x19c43e580568083 0x39f413f87410be2) (w 0xb84454843b11be 0x3cc1468881055a 0x15e007829111c6 0x380c02085df0df9))) (q (q (w 0x1f5c02b88d11bb2 0xab473e827f11ca 0x3cc146888105c2 0x3c14888e30d32) (w 0x2d9c4c488c68083 0x15e095886b1152 0x22f44638a791411 0x23442fa8c391042)) (q (w 0x28446c857f00ae 0x223443581010482 0x10436889810256 0xab417088df1152) (w 0xa4473e888111c6 0x3e079800f051a 0xfe01f81b70055 0x14ba020c9030fd5))))))))) (q (q (q (q (q (q (q (q (w 0x4cc09683c719b6 0x3663378e0a80af 0x1eb206dc1531dd1 0x1cac0c584df0bd6) (w 0x1efc3de82fd0e0e 0xf3c66a83d90f82 0x251c70781eb006a 0x10f424f809502d6)) (q (w 0x4c01d4145846e 0x83c38f8c73146e 0xee630872b0e5a 0x22320a9c191109d) (w 0xadc47282c119c6 0x315a0ccc8e3001e 0x8363788e270776 0x1e344e9808b0275))) (q (q (w 0x90c61f82ed1152 0x231c0b5820d11be 0x1b2c0958ae11102 0xadc07988e30332) (w 0x364c015412b801e 0x88c2f1806d1b36 0xdac4e98217044e 0x4c424784cb105a)) (q (w 0x16440a38be50d56 0x234414a888102e2 0x17c06681c704d2 0x4cc25d800b0382) (w 0x33614a863a80db 0x19c470487bf19a9 0x396436b818b19ea 0x5ac4a38591093e)))) (q (q (q (w 0x24ac4e98905087a 0x51406d81068277 0x17ac2fe8b6b1bea 0x25470782370276) (w 0x274c05287f112ee 0x20d4484871d120a 0x16443558837105a 0x226446880cd1102)) (q (w 0x231c0b5849f192a 0xb04446813300da 0x4ac21e800f056e 0x33666780fc80db) (w 0x11cc3ce83311909 0xf1424287dd0a26 0x2544ba83dd0966 0x11e46498277076e))) (q (q (w 0x135462d852706d6 0x4d41e680f311a2 0x13345d288811472 0x23942778731191e) (w 0x32ac32440fd82ea 0xf2209dc23d14c2 0x322c09d88d101fa 0xadc04780bb192a)) (q (w 0x57c0ac86a1001e 0x2afc4168905128e 0xe4432688370ed6 0x1aac41987370ca2) (w 0x4d459d85e3087a 0x323c2cb823d1472 0x2e94440812b09de 0x2ee03688e50e62))))) (q (q (q (q (w 0x9c40c280cd03f1 0x1cdc328864d0176 0x20b4419876b120a 0x165c0af86ab106e) (w 0x2cec64785e3128e 0x3c15b84ef0e62 0x28e4095843d026a 0x23945d28881047a)) (q (w 0x15bc53940bb80da 0x22f445488d117b2 0x3b1c2e88acd0b22 0x25cc7138aa90d56) (w 0x25dc4a3878f11be 0x8f405d88c702d6 0x10f4350800f056e 0x2e944408a390256))) (q (q (w 0xd4205dc06d11ca 0x325400589b50982 0x223409988850696 0x1b44728a390176) (w 0xd9a036c00f056e 0x260444040bb81ea 0x1bcc471843d128e 0xadc52d88df0176)) (q (w 0xafc4468a3902ca 0x1b443582c311ca 0x27ec45e40bb801e 0x1e3448289d30116) (w 0x30fc12188a905da 0x307c69b88df1102 0x28e447280a102ca 0x3c15f888d0586)))) (q (q (q (w 0x21ac05d88c70942 0x36c5cf408b80da 0x20dc41a871d0fe2 0x30dc04a866b1552) (w 0x422066c4a1086e 0x241438e882d03da 0x187c5ab80cd0f9a 0x22044a3823711be)) (q (w 0x238c48982ed1302 0x2ec46384370116 0xafc4728a39111a 0x21ac0b282c30142) (w 0x1b600782b700da 0x4cc5e9834d1949 0x123c357890c8117 0x2c56f8b7b1b4a))) (q (q (w 0x381402b88a9065a 0x234411288c70266 0x78436588850116 0x15e14e869904fa) (w 0x15c077827b10e5 0x26d202bc29d0266 0x1854005836b010e 0x123c0348e651b4a)) (q (w 0x22f427589fb146e 0x2344112813300ae 0x220414e88850116 0x31e438940578d96) (w 0x191c27f84fd1852 0x1fb421b816b0476 0x23442ae862f0e36 0x74400188850116)))))) (q (q (q (q (q (w 0x78446c87c31242 0x1c7457580dd04fa 0x231c05380570f9a 0x1a6415d886b044a) (w 0x273c46f8881053a 0x34a436582b9111a 0x3c15b806d1136 0x15c3e6890905da)) (q (w 0xae4446816b014e 0xaec4358225118e 0x226c69482b70d96 0x399202bc00f00da) (w 0xbb42f1878d115a 0x15c0cd824310fa 0x5ac21b808b11a2 0x273c46388df110a))) (q (q (w 0x1b2c05382b7044a 0x223415d886b1a52 0x3c036889b0572 0x21e0d18e2c80af) (w 0x6dc43d8ab1193d 0x534455812d0016 0x4cc463825702e2 0x286123886b00b6)) (q (w 0x19e442d8015158d 0x6140dc825d11a2 0x54a05dc881014e 0x8ec782803b05fe) (w 0x237c2c48e511386 0x178c312861f11a2 0xbb45aa80bb0e6a 0x24244158247014e)))) (q (q (q (w 0x20b44e989050f0e 0x1c7457588350fe2 0x238c21e86a7106e 0x21ac050800300ae) (w 0xaec15c888d1102 0xadc036889b1a52 0x2204050816b001e 0x223415d8d29056e)) (q (w 0x3c036889b0572 0x29a466783988077 0x90c12e881d0f82 0xce42c480a5128e) (w 0x124475f88df0336 0x1b2c05388c704ae 0x1dac3c3882d087a 0x2aa441b88330e6e))) (q (q (w 0x15c471803b0006 0xaec43582b9111a 0x3c036889b1a52 0x29cc01281cc8143) (w 0x2104158848f029e 0x237c44581eb0496 0x25dc4a38b550462 0x16c05084ef02d6)) (q (w 0x20dc48487870e3a 0x10f401d81e71552 0x2234099805711c6 0xaec15c86cb10d6) (w 0x226c0018d29014e 0xee00782b700da 0x325444682bf10d5 0x30c448b8141036a))))) (q (q (q (q (w 0xa4473e888111c6 0x3c15b803b051a 0xee0d088ba801f 0x1ed202bc093198d) (w 0x15c12d406d998e 0x19cc25187b500af 0x2862f786d90dbe 0x23cc495825b0146)) (q (w 0x2a7c3c686730d8a 0xb042fc824112c2 0x15e40e8056814b 0x2ee3da86c51bf9) (w 0x9044b0857f1a79 0x6b410140cd872e 0x3d65478c5c81b7 0x366207ec5f11305))) (q (q (w 0x4ae25385190af2 0x17040dc830d1771 0x11e023873c825b 0x153a09dcd5f0015) (w 0x85c11141418c26 0xb4c02f802b0046 0x6dc02f80468047 0x11e25f8ed48057)) (q (w 0xba20a2c2d31841 0xf94767414782d6 0x1bac25e8c86829b 0x66616a815386ce) (w 0x26b20dbc1b90ad1 0x24240a341c78d1a 0x2dca0f6c83703d7 0x18d202bc057033e)))) (q (q (q (w 0x66c0fc42039026 0x83e0b9803c841b 0x14fa111c96f1525 0x2254337878d13a6) (w 0x8960cb85ff188e 0x39ea113c5ff1541 0x1222125c4651b6e 0x162c0b484a10082)) (q (w 0x25cc5b786a68083 0x9563c6878f1256 0x51212ec4a7107d 0x17bc6fe426d817a) (w 0x9de11f864884e7 0x1a9213dc44b1af9 0x16343fd89730bb6 0xa2c48788fa8547))) (q (q (w 0x1a92158c0030b12 0xb3e00185890516 0x97a170c44b0655 0x1a9212fce7310a6) (w 0x17c415842e38b12 0x31044f78ad48563 0x3c42e42e588c2 0x27fa184c8b30607)) (q (w 0xafc177430b8aee 0x147a19cc169066b 0xa744cf433d8c5e 0x1b7c25187b48697) (w 0x45e3658116869b 0x3cf21a8c69b11c1 0x98412c808f0cee 0x24144958bda8733))))))) (q (q (q (q (q (q (w 0x1b0c2f586d6873b 0x17e416586de8777 0xdfe34a837e8793 0x2fc21ebcb2d0dad) (w 0x149c4a243e58a4e 0x1a6414f8adc881f 0x10962d88bb88837 0x10de3df839b09ed)) (q (w 0x10ee067831707f5 0x9f20f8c19303e1 0x29da227c3b116fa 0x11464de890f0cee) (w 0x22f4471834b1101 0x150222ac00f1166 0xde6300821f06f2 0x1942233c9d90a71))) (q (q (w 0x11c612086ab16fe 0x882239c58912b9 0x2fc399447d8572 0x53e098814e8913) (w 0x105a248c5bd1449 0x2402075c3c701d6 0x1ed20c3c187032a 0x6562f784a913be)) (q (w 0x466027844d0231 0x272224ec5231591 0x24c5d644a99782 0x132e14b8a968977) (w 0x13de2d386390cbd 0x101a0b3c16718fd 0x38409045039bea 0x14e2090c407080a)))) (q (q (q (w 0x2dca202c5f10b16 0x65c1134407810e 0x32ca113c92b13a6 0x16dc5d545118a8e) (w 0x182c30c836a8a27 0x4c41698f0e8a3f 0xf0464e452f897e 0x153e1f98cb30ece)) (q (w 0xf22aeca9506d5 0x134c73445618de6 0x17c42284569861a 0x175e02f8c588adf) (w 0x7b622181ed0d4d 0x176e0b482bb05dd 0x177e00480e9164d 0x18862c882271239))) (q (q (w 0x95622182550551 0x387a314c9b3136d 0x34c13446318bfe 0x191e363836a8c77) (w 0x19265688afb1831 0x1b5a32fc5f917ed 0x2952335c6c50926 0xa9449346b18b66)) (q (w 0x4c478745498a92 0x1bbe14281468263 0x1c4e220803518fd 0x36a139c05704e5) (w 0xc01e40db83ba 0x5ac15c84d88e4f 0x1cc6221828b0006 0x2772399c24319c1))))) (q (q (q (q (w 0x21c3da473d88ae 0x1d3e66381948e83 0x2bc660801b04c1 0x1ede48488e68f4f) (w 0x90c2ed47bd906e 0x1efe2318ba88bb7 0x25a23e5c2df1e55 0x21d43fc47d785be)) (q (w 0x1f9e27786fc8fbb 0x252c0d085f5179d 0x15cc57888709027 0x20fe4da800a904b) (w 0x1a9424d8f0d1059 0x93c0d185351202 0xc25d825b1686 0x126e04f85eb0bfa))) (q (q (w 0x26c3c3892b0e9d 0x28c441b882d015e 0x205431b48418d4e 0x20560018d268c6f) (w 0x34d2139c2c704e5 0x149403a484f8146 0x125c39140758386 0x1f1c04e83d8892f)) (q (w 0x27617b8433093e 0x23623e3c98f11b1 0x167446c45a58b4a 0xcb62ac832c8b3b) (w 0x18fa2e3c5590b8d 0x1564197463f8ab2 0x148e29188d8865f 0x2362294c52911b1)))) (q (q (q (w 0x15b446c45678ace 0x15c62b888d88adb 0x23620f2c55903c9 0x168446c45a78b4e) (w 0x16ae2d588d88b43 0x236234ec69d11b1 0x16b446c45af8b5e 0x168e2d188d88b5b)) (q (w 0x23622d4c5a911b1 0x1a6c46c46958d2a 0x167e2cf88d88d37 0x23622e4c5590b91) (w 0x14ac46c41e183c2 0x15962b288d88a57 0x236231cc63911b1 0x78c46c43298652))) (q (q (w 0x77e0ef88d883c7 0x2362429c9a511b1 0x2a4c46c485b93ee 0x21ce5f688d890e3) (w 0x236243acc5f11b1 0x37e446c487d99d6 0x22b650388d89107 0x236245bcd6911b1)) (q (w 0x2c2446c48bb9632 0x23765ec88d891a7 0x2362470c9d711b1 0x30bc46c48ed943a) (w 0x244e66b88d8921f 0x2362080c10111b1 0x36e446c491b97e6 0x249e53d88d89247)))))) (q (q (q (q (q (w 0x2362496cf1511b1 0x2ff446c492f9e5e 0x250e6ea88d89273 0x23624a5cec511b1) (w 0x2ec446c42b38566 0x104e20988d892ab 0x2362282c50511b1 0x19b446c4959969a)) (q (w 0x24fe49f88d88cdb 0x2362403c559100d 0x122c46c48ef91de 0x1bee37d88d88917) (w 0x23624aeca4f11b1 0xc6446c496797c2 0x25d651e88d88633 0x27b24bdcbb711b1))) (q (q (w 0x13cc46c49818ab2 0x1ece3d988d889e7 0x23624c1cea711b1 0x3c446c498b9cc2) (w 0x263661688d881e3 0x23624c7cbeb11b1 0x328c46c49a5950e 0x26ce71d88d8935f)) (q (w 0x23624dacc9711b1 0x26ec46c49bd9932 0x88e11188d89377 0x23621a8c35111b1) (w 0xdfc46c449d893a 0x27062ac8c3c86ff 0x177a27bc4f711b1 0x156441245df8ab2)))) (q (q (q (w 0x19c433a83d68ab3 0x162c17b85f1013a 0x2d1c36e409d893e 0x1a740f0856c87af) (w 0xaf451845a98b52 0x1b140c881a48dbb 0x1b6c36f8259109e 0x394c25d8c0714ae)) (q (w 0x209604f8d52834b 0xfda427c4490821 0xc5444848d988c2 0x232616288c89123) (w 0x20ba4e1c42d1545 0x14e2417c49f086a 0x248466549c59d36 0x15ac4bf49c98f9e))) (q (q (w 0x1a5e34b844b1846 0x275e30885250969 0xc14287bd1359 0x26b615c88128f7b) (w 0x7c24edc2b91bbd 0xb1411041f1847e 0x20b442b886e8443 0xdaa42bc8370f0e)) (q (w 0x53e30a8f43029e 0xc2bb8a1f08f9 0xb5c4b4486f850a 0x4641968e4a93bb) (w 0x27be34e868893db 0x184453e49f18a56 0x27ee4838cae93ef 0x18ea4ffc4bd0261))))) (q (q (q (q (w 0x216a31dc00b11e2 0xafc5924a078892 0x283e2268a969413 0x7443e7894d1a45) (w 0x108c3548e451056 0xa5c60e494d8d1e 0x287e2cd8aa6943b 0x2424176813705cd)) (q (w 0x4de4168905106e 0x1eca176c1971819 0x34c2111c223017e 0x3a44e04a258d32) (w 0xf924e0c2a50d32 0xa9458f43e58366 0x262c6cb8af49473 0x28f6337855e9317))) (q (q (w 0x292616484ad0dbd 0xe061c2838106b9 0xe1616380031081 0x21063b189d31719) (w 0x11424dcc46d1371 0xb1c2ff81a10aee 0x1ece23187b2949f 0x1fcc00d84ad1199)) (q (w 0x14e429d86df095e 0x20b433789d31256 0x1fce2c486a511f6 0x199c3378e410d45) (w 0xb2c25683d6919b 0x9ba1ebc92b120a 0x148c3584a5b852a 0x298624d88fa94bf)))) (q (q (q (w 0x12ec0d283751c85 0x1e1c4e9892b0a72 0x20b40d181910cde 0xb3c15888fb106e) (w 0x17c40078003057a 0x9b40054a678b12 0x29ce2e08e7494d3 0x29de4ba8f171105)) (q (w 0x2f5c76f80af10a9 0x16340cd8450815f 0x34c55248558be2 0x3664e980d894f7) (w 0x26aa53ec2c315fd 0x31fa4d5c30d08c6 0x2172542c19b0592 0x1d043024a879c92))) (q (q (w 0x2a4e15e81ec8e83 0x21744638003050a 0x2172550c003007a 0x2a02551c003007a) (w 0x1a9c41b89090572 0x110c0b58003050a 0x2232540caa3118e 0x22cc2698a81022e)) (q (w 0x2394551800f0d42 0xaec37741179542 0x20dc484811710d6 0x231c55184430d4e) (w 0x215208bc003050a 0x3cec540c8e51a52 0x66c1218be710d6 0x3b3456a806911a2)))))))) (q (q (q (q (q (q (w 0xcc451a846111be 0x238c34c82531cfa 0x18fc330836a9543 0x17c02387e5042e) (w 0x4cc0a282d30016 0x237c0478231111a 0x2154591891118de 0x21ac79d88e51a52)) (q (w 0x39f40cd80351aaa 0x15e4220816b04a6 0xc2442e8aa11152 0x45c4638003007a) (w 0x92443d800a8c7f 0x237c09982d304da 0x178c2ff85f1111a 0x388c3ed887a8cc3))) (q (q (w 0xbc401f47db8492 0x1f6c46f83971896 0x2c067805f008e 0x223409982d304da) (w 0x198422881850342 0x11041298e7d0612 0x15e4001803d10ba 0x239469483210a32)) (q (w 0x37ac46f426d918e 0x9b443540fd81fa 0x238c4728d2901fa 0x22a431f84551102) (w 0xf4184885d1542 0x3f608b88c70006 0x21ac63881991119 0x238c6f588df1e76)))) (q (q (q (w 0x21aa0ccc6cb1102 0x66407e41438286 0xf4184885d0c7e 0x34a207ec1170006) (w 0x50e15b82bb0286 0x1b9c46f85e30199 0x278c269888d1a86 0x376444040cd8d96)) (q (w 0x5ac47188b50333 0x29fc1b5426d813e 0x16c426784bd07da 0xffe34c83ff1a86) (w 0xdac12181b71101 0x1b9c24784cf0fba 0x9b444686251d6a 0x33443583ff11be))) (q (q (w 0x1104471816b0d96 0x1fd44848760819b 0xffe220816b0ff2 0x18fe08b819911c5) (w 0x179c3c886d31a19 0xd4121891119c2 0xe5c2bf83ff0c7e 0x50c06688e502d6)) (q (w 0x2a8445480fd11a2 0xc2442e82531cfa 0x231c08b8003007a 0x24843d48d0a819b) (w 0x11040a3878b0f1e 0x64c62a43ff806a 0xd41ff861b111a 0x22f40cc816b0b0e))))) (q (q (q (q (w 0x237c2d889950896 0x3f44688143019a 0x94c73e8aa11152 0xf418488c710ba) (w 0x45c47186990006 0x3f63c78146819b 0x17bc329414391fa 0x1f443e7892b0fd2)) (q (w 0x1c3c07184e10816 0xc845fd814300ae 0x8cc220816b0006 0x22f42258a288333) (w 0x8f444085bf0332 0x2820ccc85d118e 0x17bc13986c51de2 0x1e34479892b00ae))) (q (q (w 0x5ac0cc8ce117de 0x15e42e88c70882 0x2861c984a309fd 0x30ec547852f10d5) (w 0x16fc5d9808f013e 0x614440825b11a2 0x2dcc451881d080e 0xc2447188c70176)) (q (w 0x94c73e84bb111a 0xc01e811710ba 0x4bc275848c8333 0x2a3c628800b0896) (w 0x10943418687062e 0x2202119c945081e 0x8cc0c281b91a8a 0x1b6c24784a710d6)))) (q (q (q (w 0x172c72986c311a2 0x24ac3f880a10332 0x2fbc3c6879311e6 0x231c220816b19c2) (w 0x1b4437e8057111a 0x94c73e88e3019a 0xc01e830910ba 0x6c453443ff822e)) (q (w 0xc01e8309038a 0x10944cb82328817 0xf4184840b0467 0x123608b88e30006) (w 0x13ae253809f178d 0x23442bc85eb08a1 0x231c275886b091a 0x1b4437e8057111a))) (q (q (w 0x94c73e88e3019a 0xc01e830910ba 0x123636185cb022e 0x1b0c0b585eb1265) (w 0x129c04f818289d7 0x8ce119886b0a5f 0x12340c284eb11a2 0x2234463816b0b96)) (q (w 0x33436886fd00ae 0x21741298e7d11c6 0x45c001803d0612 0x16c461d8232891b) (w 0x14ba119c8c702d6 0x34ac0a344eb82d6 0x20c3c2452f845a 0x37c0498129077a)))))) (q (q (q (q (q (w 0x207438387ad0976 0x9143bb877b0ef2 0x20e220816b0142 0x24ac0d284a30331) (w 0x20c3fa87eb0f0e 0x66c0c881a30a5e 0x8cc46885790a32 0x223432088c7030a)) (q (w 0x33436886fd00ae 0x21741298e7d11c6 0x45c001803d0612 0x21aa041c48d07fe) (w 0xc2444084eb0cc2 0x94c73e8451118e 0x24e001803d10ba 0xdac26883a7071d))) (q (q (w 0x2ca43f28029042e 0xb4c005805f008e 0x21ac04781450266 0x24c01a87131646) (w 0x5ac2bc84510bc6 0x15c44688c70882 0x238c06686d10dfa 0xc2442e82531cfa)) (q (w 0x8c408b8003007a 0x21aa049c08307fe 0x6e420588810e26 0x94c73e83090466) (w 0x45c42e816b11c6 0x4a64638003007a 0x20c094809311a1 0x1b4437e8057111a)))) (q (q (q (w 0x21741298e7d0612 0x45c4718003007a 0x1e3c3b04057819a 0x312a041c26111fa) (w 0x2cac6fa837506f6 0x24e1cb84411b1e 0x1fac49089d30301 0x22f419080930fd2)) (q (w 0x134c041808f1c2a 0x5ac0018a1310d6 0x20e28c823b0afe 0x1794631862f0c95) (w 0x20e2bf83970106 0x14642f2862f1005 0x191425d89c48253 0x35e43c389d3170e))) (q (q (w 0x1fa43fa87eb0f9e 0xc8468e81290126 0x6440d186c1117a 0xc29885190106) (w 0xcb442e844102d6 0x15fc46383970662 0x12f40a540838476 0x23440db8419151e)) (q (w 0xc2412188810106 0x178c5ef408391c6 0x123c3c887370ca2 0x223404187dd05de) (w 0xe5c42e844102d6 0x1bc446f857f118e 0x22f2041c8e311ca 0x24e26d8d391bea))))) (q (q (q (w 0x363c2fd85e90c66 0x1cdc3f886510c9e 0x9044b087910f26 0x237c1cb857f0106) (w 0xcb402b88e50de2 0x94c73e83310882 0x21740b5830911c6 0x231c001803d022e)) (q (w 0x241c0f74057819a 0x212c783408393ae 0x275c04186e30c46 0x6c0c88e428107) (w 0x194429c8e7f072a 0x2202094c5750a32 0x27c654814b915e 0x4a42f187d710d6))) (q (q (w 0x1cdc74184bb111a 0x1e343c888f313a6 0x1b2c0b583cd05de 0x52a094c8a908c2) (w 0x20c46881290486 0x94c73e86410dfa 0x118406688c710ba 0xf418480571152)) (q (w 0x4a608b88e30006 0x6060cd857b08a1 0x21741298e7d0296 0x237c65088e508c2) (w 0xf418486990252 0x238c02b88a90006 0x14b822e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,974901),(7,696345),(16,16980090924),(17,41875550172945382252318836693843116165),(19,4706083593994918255770734557307016),(21,64382716264812289597800581),(23,693273020434064477219677478917),(29,107598382906348209667743789),(30,15033639030),(31,7231902892548345135237),(32,34155881083312061513236509),(35,8080633274370043838604),(40,118208037290131),(43,1008862946279260213),(44,36573806527532013210501156),(46,9334975842585475784852),(49,27179466782),(51,107598235323386772274356229),(52,136904834613288),(54,51177813401390209529198842585312018436),(58,1058471819668267181),(63,160632054621451792834739132748391990722582),(64,1441181020836929568),(65,9482766001497001599177),(67,1787984580960362514),(68,117658147291287),(69,1139536613497741469),(73,616558522169401943985490591790),(74,12544200349672429264915),(78,4612194980717128228937),(80,106390084249003342296588320),(82,37783101263997773805887513),(87,983017481616919004014505697298),(88,25388696716618210033680388),(93,119697676230352541602906172),(102,140752521584693),(108,126035055102833362311913508),(109,8560320675682782093475),(114,12685058092),(117,9076770979995400216723),(120,99517144940646),(122,596757829656321447083443396813),(126,1891565173836546073),(127,1217083241523095607623700879409160),(128,136900540334182),(133,13134550210374026240036),(135,7220837431825299677094896910925860),(137,1441220603993759785),(139,15033376821),(140,968391031363281049),(142,68916741670855888258506900),(143,29140413947945),(144,465525886129820184426455963180520165285892),(147,94565584183397),(148,1008868445850665013),(149,41375892851411802041773893950288502813),(150,8892362084954150379689),(152,990912327162503316),(153,11611168925),(155,113944505508486824658862109),(156,762601591790601038288946184221),(157,70126147105793891342983314),(158,812148209537253565572877721670),(159,6678500567589219180676),(160,1058473471150235812),(161,1391665615198421017),(162,959361838923022483),(163,1441205211099496473),(165,8264627790413262454837),(166,8707908163813104066771),(167,5132036479801273198126651325825181),(169,9445872513898264363181),(174,15975389330119460298781),(179,1967611627137079826317532117278728),(189,1032469801304868081667202785300),(192,309517654618958839448137539625),(193,37782326334113491791904788),(195,32039854976019254292553746),(197,13134568226422339739683),(202,14611532742961547149357),(206,574473094970082794893888233608),(212,118208037331091),(213,972894629648474265),(227,1693419987928932408),(229,1026915284316102803),(231,1044936279962468516),(239,92919941062758),(240,11342766182),(241,11208515686),(242,92370185240679),(244,1139511872942522521),(245,1950111968992362521),(246,4464643543924082147353),(247,9187541524128263217353),(248,732894659248524234065264844838),(253,1121523864859893944),(256,544983936980459545),(257,504464188274753566),(258,1474679),(259,37480832969676654895570988),(262,732891939054749636707565772808),(263,10805780598),(265,34155881083312061513310244),(268,1085478021652226092),(272,93091014604860054992822292),(273,8449581680389965389926),(274,309515538777264966174125662233),(275,126035128849273409461657641),(276,8892362071208375713925),(277,732891937394511141577309847560),(278,108203214755541699262816303),(284,13577312601638340780073),(293,41377211406133045817544436341045100676),(298,4612231007312372015129),(299,139103052759068),(302,2535603294400404379152103252656157),(303,20771479613851007510316186828466847764),(310,633894515544943094262829129753),(313,7708078258235267860740393927024665),(315,89464680070537568997154854),(316,1878069772077072444),(317,1121517267924459716),(337,127243907135467845337849897),(339,9335174025162698072217),(340,1441220606745313309),(341,1031428229658083491),(342,1121528809709043769),(344,309521583996807468466944901145),(345,9187550529676975063142),(346,12986944728738264948765),(359,13872496541113680044057),(368,1121515618522693831),(369,13872496543863264813112),(370,1153058409174180041),(374,107598567364772951415431209),(377,14967029971),(385,1245269),(387,1053962173867958469),(388,1736856),(389,36574359938870219509268516),(392,8449514104402369257605),(393,8560320691627646886052),(396,76473450452709699896279142),(398,1441237649175543861),(403,6653437518339196809129379049799688),(404,118210990497894),(406,13423403111),(407,14362927207),(409,1441237651054927928),(410,11806168435144545009693),(412,11806353087127515144221),(414,108203214796076295335501894),(415,1950120765085360169),(420,5132068668660256978251992396046493),(421,1153058408234655913),(422,980563363679057032959473958972),(423,13135162738956682698805),(424,1126024166086713446),(427,9335174032860353331369),(428,8560320693277451428038),(433,222658218901580),(435,140754468831405),(441,74355727069313478316703893),(444,7221280614359363798183568682098724),(447,1121506820281802854),(448,8560284664479895593096),(450,309521583074398204988406251565),(451,4464598511229094789156),(453,1153058408234418329),(454,6789163013784072274068),(460,484613270235919058512575861197286719004708),(462,126035128795223068785475604),(463,93093302455990407146053652),(465,5192923331760982463072209833967816),(466,1139547607070384281),(471,1441218405238964249),(476,103367511427536988922372166),(477,1711436585059000412),(484,14020088508101261893661),(485,1139527816062607513),(487,107598235323379625314517013),(488,85768417288277),(489,140754468872349),(491,1032479775680763189848315240468),(497,1139547609486499993),(498,70126147101307335420960900),(499,9445854497300932894873),(513,14362271847),(514,107599010140682713744089156),(515,119997251354106832988872722),(518,54503702640835042062978554688285376516),(519,9187564042123245551779),(521,8449437541010284519526),(525,140754200223897),(530,9187564042124789129380),(539,65139311478969251879728877127806287904),(541,8449599696438547423365),(551,6937193214725825826238439625515078),(552,309517654655852327595556642852),(554,1152987481076203545),(563,13909331477518141374532),(568,299615645646431282466163982381),(569,2454451369135454385487377970143277),(571,9335178527112722489501),(574,11363649243757330931732),(576,6936804533563640979589),(577,93091900048575593386975268),(580,534854480019712089810678390931),(581,1085493415888887910),(584,9445854494551147217049),(587,12544348970109601751060),(589,51177813438534154027758640054657064985),(590,1062975417483559014),(596,517280375533227853162701345636634838974468),(599,14020088508100255383581),(600,32040076413534074370097180),(602,9187541524128665870537),(605,11363464596172608577555),(613,972895729159970964),(618,9335178527111715979421),(619,6936804533563037032601),(620,299617156988101168500916461600),(629,37782510801554228887396377),(633,1139545959749148774),(635,77380144848958513351098470),(641,56826890406610992490392865864277147670),(642,92919001432166),(648,8449590678241492107427),(649,9187509990133503131796),(655,132507057823962),(656,1387137825644060713),(657,15369789542),(660,15772442726),(661,15235047526),(673,1153060608197230636),(675,130307497607341),(676,9187586560124066898073),(679,626466878999115643682066563235),(680,1391674411291418665),(683,1031427680908943513),(684,616568495291184184576745218151),(686,9335106460721517985940),(688,1157564209166491766),(689,1139510222869733529),(690,131406874861670),(691,9076870068534930620518),(692,9335083942723179487385),(693,136904835653801),(694,9076843043636752203878),(695,309519165813126845882025025572),(696,9076870065234516426854),(718,132506789388390),(719,136904835899494),(720,128108474212454),(721,128108473950310),(722,136905372803174),(723,132506789159014),(724,1085491768299167846),(725,136904835670118),(726,136904835407974),(727,128106594902118),(738,13577312600539970215981),(739,9150666052578913353831),(740,8855486619451510816871),(744,1693419986854944809),(745,13134581738870691110980),(747,66498779238551853317988485),(749,96718234970210946072780829),(751,9076613328166899048551),(759,1711436585058664493),(761,815244451555287101),(763,14020088508101597700156),(770,33853944816854227697106988),(775,959367887847719065),(784,309521583554027063902961246249),(788,13909390017715287793684),(789,34155881083312061513310249),(792,940942028866989159238418792493),(795,1328622920084013102),(796,132507192090726),(797,64382236699012566925721746),(798,299617156803692288304013049892),(803,139105067024588),(804,18777069626034419564964533640733335572),(810,1693463419175051305),(811,10469482549),(814,9335137994716479037604),(815,111225787599528249327460393),(817,10872832005),(818,50476453453101349036695572),(821,1711436585126076507),(822,127556637712486),(829,15237560108916392214578),(831,616565474747797331647309054101),(834,1130529415317094613),(841,13577312605487772540969),(842,16712130662),(843,9187446939737579135126),(845,16577650790),(846,2023526),(856,8892393618949313044681),(858,89464237222579010401542152),(864,75264044995232806007800006),(878,37783396371370556512419860),(880,68626385210756381818766094365203513417),(887,11806461196059365777433),(893,1139545961427255398),(896,30224768984008544149979140),(897,213862125879372),(898,216056316706820),(900,207184276570128388),(901,1254513718196753809412),(902,220459195646028),(904,224852409729028),(905,16118370213362903162159385742875533337),(906,2454429084098647435464511446089748),(907,93394131665626430660116500),(908,3481897),(909,3449173),(910,3547417),(913,12544200351321898524692),(914,3318025),(915,15033638965),(916,3350797),(917,26105724958),(918,26307051550),(919,3481929),(920,4464621025925475442713),(921,96718234970213145297362969),(922,1062946280693858461),(923,3481969),(924,7969952816526467080345),(925,3252501),(926,7933005276386017091720),(927,3252503),(928,2271899778577406276405672693506066),(930,3449113),(932,7969952819276252684436),(933,117110136283164),(934,11806461196058359046173),(935,63144577091452130386294810275813146628),(936,32946327961800136819097604),(937,3514697),(938,36573252940546272940761107),(939,3350821),(941,1139531116745236628),(943,3350823),(946,3449129),(947,1139539913710534820),(949,3547433),(950,3186987),(951,9445872513899338047661),(952,3416365),(953,3481901),(954,3547437),(959,119997251061348118198296605),(960,111225344855152483302449200),(963,3547445),(964,7933045818128042238071),(970,1445722008759107640),(971,3219781),(973,828761848245592211),(974,3252549),(976,3252551),(979,6896781872879020791529866147569669),(980,3449161),(981,2924887),(982,216061149134924),(984,1139548708931281097),(985,69218862391235961693569126),(986,217710416576588),(987,1950120764816924717),(988,69218973125754596944683156),(989,224307486343244),(990,544997684231446573),(991,8449568162993812086937),(994,113945870599076777038479420),(995,1153058409173942374),(997,9335178521064938774685),(999,3383639),(1001,103366241099929),(1002,13134824933800324931652),(1003,9335178530960543424669),(1006,2292152473388800928568575630114848),(1011,141304157569121),(1015,2109610787560398836092710112460808),(1016,3514721),(1017,20771641897889357776948764154737917981),(1020,106389641527147773028802592),(1021,3449189),(1022,2535603288959610947528625515470884),(1027,16643973223),(1028,3911115109377618812958),(1029,752181410979061879),(1032,109958746873937),(1033,7221300424120186246951716562313261),(1034,36573843236356631646584852),(1035,69218862265128575325905029),(1038,218256615301124),(1039,75566940555442764249710789),(1040,279807093712985200344504336413),(1042,693275741697817796392014520342),(1043,7969952807728964640901),(1044,109961364316249),(1047,309521584181306454744544804920),(1048,828761847507165245),(1052,999920078253891741),(1053,812120101274010199155186147398),(1055,8117414158233127518340),(1056,10957928986368522166313),(1062,6789217065776431997081),(1063,74357129229059453252870342),(1064,828761848849604761),(1065,1153058409174204518),(1066,37783101282014371540017193),(1067,62645062224691685086989914163395198996),(1068,1117001565749321801),(1069,7969961829224621981798),(1071,125906430894253),(1072,815244451554623516),(1074,99516876472364),(1075,36573474427592991599689750),(1076,217706389577757),(1078,732897075956465328004574511129),(1079,4464575992128224993300),(1080,1031441426146426982),(1081,1139547611097399398),(1082,1062975419899781222),(1083,732915213238365811758548197384),(1084,9187564042126802395305),(1086,972895730502099046),(1087,9335178522163913654445),(1089,1121522215793655910),(1090,1139548158436941981),(1091,8560320675682312282248),(1092,573076383388142291436861485813310595211272),(1093,419269917689193576359480880153552862126100),(1096,71334482607099954548801669),(1098,11806353089326337040409),(1099,89464237222579010401542169),(1100,125906229502100),(1102,779210707002622099),(1103,11363577186163292930077),(1104,17784225822),(1105,14648101971933647937561),(1106,1139539363418030237),(1107,107599010140684363212816420),(1109,1139531112986681484),(1110,8560050448708479811686),(1112,1441205210831036445),(1114,238715522013986836),(1115,1153058406153920614),(1116,9335025395927688126617),(1117,1153058408100339814),(1119,36573474427592991599804472),(1120,119311441272952),(1121,1697919185952612393),(1122,103366240968852),(1124,93089354384378223936118804),(1125,1107986674544222355),(1126,37178933551661625973080100),(1127,25390430926758660729356297),(1129,1085497267937640550),(1130,16576872550),(1131,25691629174821564790792213),(1132,9187437930890198024340),(1133,1085493415888847005),(1134,1085496717242605670),(1136,1085460429197607014),(1139,1441214006924058669),(1140,8449599696438547857609),(1141,106389051204313617468227613),(1142,1062977070777794662),(1143,1085468676608557158),(1144,99517145063570),(1145,3416373),(1146,117108525703315),(1147,3088727),(1148,309521886523486864888958820437),(1149,309521886523486864888958517304),(1150,3449141),(1151,7140274767832844158814675718635550),(1152,3911115109376611991556),(1153,1032473428561996332260836057124),(1154,3416405),(1155,139103926198485),(1156,3547457),(1157,3481957),(1158,140754468700317),(1159,74357793397424946150948966),(1160,257509664124904848196626546696),(1161,1085493416425791590),(1162,828761848245624980),(1163,136901815607444),(1164,9445854497302610641065),(1165,75264081834669508272357478),(1166,1873563972419649592),(1167,72846488526425624830746772),(1168,3383655),(1169,1121527163528749158),(1170,140754200363189),(1171,968389382095708262),(1172,140754200207513),(1173,3416445),(1174,1153058405952594022),(1175,132506923147366),(1176,2924865),(1178,18777536198221188249475163589616123972),(1179,9445854497302610616489),(1180,70125962647384545375494246),(1181,89070979195029),(1182,9335174032860353724600),(1183,137454323122278),(1184,8892375604547783336099),(1185,140754199847014),(1186,9187564042126802395300),(1187,544997683224715296),(1188,11400632837985580810296),(1189,136903694557286),(1190,2743238049276857254324939890394483258646929444),(1191,93089501971846011145265193),(1192,106390084249006641569333277),(1193,959370086870974621),(1194,8191327264457543041126),(1195,990910679572750483),(1196,7933005282983690838118),(1197,6641530511650326749316),(1198,101166009729126),(1199,9076798002144061595846),(1200,96718234970213145297395737),(1201,1126035161941237973),(1202,7969822190145161576581),(1203,968391031363149926),(1204,9335178530960543547549),(1205,9187478430294515327049),(1206,117110136389781),(1207,125906229436562),(1208,11806425146920106434585),(1209,3449209),(1210,75264487739606923034017894),(1211,1441205210294067225),(1212,1441205211099430941),(1213,8449369978218438787174),(1214,959370087072440467),(1215,9076770979996407218326),(1216,9076626838966385164391),(1217,125907370319974),(1218,9187586561773334364313),(1219,9187586561773334339737),(1220,34155733455309678366294045),(1221,338957130341522730926192142923107425394748),(1222,8892393618947433447526),(1223,1153058409979510886),(1224,122060287959187),(1225,117112149655684),(1228,9076761955751567753362),(1229,477431043625173022),(1230,11053922017856247124002884283639241614580957683748),(1231,1153058408234655928),(1232,1126035162545143971),(1233,1044961020786016419),(1234,9076883580983482826854),(1235,140754200232117),(1236,959353042360238227),(1237,8449631219985866236036),(1238,881506399428733672723329753133),(1239,8375812720143709413478),(1240,13872496543861519851576),(1241,8892123369981422403686),(1242,76473745654667421230350438),(1243,12544330956260780974100),(1244,9187586560123261616281),(1245,77380587633865029775368294),(1246,1153058408301404262),(1247,846777897163366547),(1248,75262310749060806359539815),(1249,113643491687322366851489848),(1251,12544330953511867547668),(1252,8376927351593282970459234346778646),(1253,959359640101134483),(1254,990912329042010260),(1255,9335178538109248176301),(1256,846777897163497635),(1257,3416421),(1258,3023205),(1259,9335174026812234309833),(1260,3088741),(1261,1950089428534165549),(1262,1139548160517644445),(1263,1711436583985127484),(1264,299484376366985252406441711015806212939812),(1265,1153060607123366045),(1266,13134626772667739963428),(1267,12618036868861838139465),(1268,1107986674745630870),(1269,8560320698775009566884),(1270,968391029215666279),(1271,137454121795686),(1272,137453047668838),(1273,12147990681),(1274,1126035162142490787),(1275,9335110973117842399401),(1276,1873563973359304792),(1277,76473192148755271688798409),(1278,36574175336292354722398233),(1279,9335038906726033367188),(1280,1121523865061220536),(1281,118209849376921),(1282,1139511872942612644),(1283,7933059333877948137574),(1284,299615645498785248639728197657),(1285,75264524430411644664053896),(1286,77380587593332631719485609),(1287,968391030222299284),(1288,1153058409979617496),(1290,18135953568272864036257812),(1291,1139511872942612643),(1292,846776247359135892),(1293,1139510223138218132),(1294,125906229338245),(1295,13872496519120427491353),(1296,1139528917520195737),(1297,13872496543862660702281),(1298,9187442418544759038104),(1299,8892362069009352695944),(1301,815246651652546713),(1302,13872496543862190956600),(1303,8117540287063797285010),(1304,36573252940546272940933140),(1305,1139536612155629721),(1306,9445854497302610878665),(1307,12544240881519320178708),(1308,1121513417821560985),(1309,99516675203221),(1310,108203399286033381233049638),(1311,34155733495842074542809113),(1312,13872496543862190940216),(1313,9076761955751769170072),(1314,13577312605488242532397),(1315,75264044941181911750221977),(1316,14020088505352013127709),(1317,215507366322201),(1318,101167217746073),(1319,37783396438949290135953453),(1320,99139628415845147576139784),(1321,8117526774614708166803),(1322,8707908163813708046537),(1323,1711436584052031539),(1324,1085478023464296612),(1325,99517145055380),(1326,8117549272269262586003),(1327,8892393618948440531046),(1328,3434484922030357832495526284368193734297493529),(1329,304564685462062108636824903716),(1330,13872978430670982946872),(1331,309521583996807475064216133657),(1333,8449581673792694198425),(1334,13134590743870720811049),(1335,8707894651364685750405),(1336,11806479219252693016601),(1337,72845197051658138817953945),(1338,1391681012522385468),(1339,616566683562859913493735481446),(1340,141303955292256),(1341,117110136479877),(1342,1441220603993628697),(1343,1085496718383685828),(1344,9297667975436602613801),(1345,990912329042010308),(1346,20771236175403653164075874172019089416),(1347,5608373214888088477725),(1348,77380587593335932066791632),(1349,8560320698775009304709),(1350,972878684850667668),(1351,1053968221517553861),(1352,11806461175717393932320),(1353,37783396506501085523255321),(1354,1139531116543770772),(1355,972895729361297556),(1356,309521886523464343041457225784),(1357,93090424327065744601022489),(1358,108312969625746),(1359,309521886043776916988835004441),(1363,13872496536163998695449),(1364,13872496543861385396249),(1366,1153058410315055257),(1367,95119098536089),(1368,1139539909952176268),(1369,8052963399303659569202288833134614),(1370,217895582867772674451313967112),(1371,40877493244775926623789363320915697684),(1372,3514649),(1374,71334187369106840803901597),(1376,1441184869865873449),(1378,13872496535615048327224),(1383,693273021061321334668216442900),(1385,16711622696),(1386,9445854497301805596873),(1387,14361993299),(1388,279792584832064211142947635220),(1389,693275741144415467583658205204),(1395,139100905775148),(1396,102767107337414175651274781),(1399,107598567396306945705582628),(1401,972895731106496665),(1402,13134568225872584286281),(1403,12544200349672563974212),(1404,2924841),(1406,117110337872029),(1408,118209849376915),(1409,141304224751712),(1411,255046176864330879080394727460),(1413,1031427680908976276),(1414,36573843380488864300204052),(1415,299612925157436706940099362845),(1416,76472122102469014796402845),(1417,7859159753297432486053),(1418,7969961814927749578888),(1419,299609298047922958926921244701),(1421,959355791609077892),(1422,299612924825269210624536494116),(1423,959370087072440473),(1424,36574175475930881474142233),(1425,1785000614852978234564148115701768),(1429,106389641527147772021833753),(1431,13208332683068834390054),(1432,9187509997279993208996),(1433,1121524411662311533),(1434,108203214751036998446268454),(1439,140754468872365),(1440,14020088508100792393788),(1441,11363464594522200285204),(1444,139100570427556),(1445,102763306790159455309414420),(1447,9187383881097264046233),(1448,267426484283635823224025587732),(1452,6789163013784072274053),(1453,74357129229059452648472713),(1454,4464643538976279822368),(1455,990910129817329812),(1456,9335025395928627650713),(1457,1785000614852978297614542898888712),(1458,732894659137843769623208861704),(1460,103368729025234195102474310),(1462,9187564017383965507720),(1464,828761848245592197),(1465,14648101971933647896601),(1466,116551789551637),(1467,11363446580124294914068),(1472,13872496541113680330839),(1473,213857293451268),(1474,8117414164280441512084),(1475,103367511445551387431854150),(1476,309521583221985670576189382676),(1477,72846230213461798211363014),(1478,13134644787066249257001),(1479,846786653983331405525146026057),(1480,4783844718827385991529109553223353022906834964),(1481,103367511405016791560798230),(1482,1032479775274808703494756999188),(1483,309521886523486856091791753272),(1484,1085493419445952713),(1485,13872496543863264444457),(1486,126035128795223068785541180),(1488,1693419987928522793),(1489,8560284664479895593158),(1491,29140078370836),(1495,178677753790540),(1497,8892375604548789969065),(1498,58492968690803916469930165103328043077),(1502,1693419987928932440),(1503,65289410679062857581273236),(1504,11363577188362517651475),(1505,999917878962077849),(1506,12544231877068844466196),(1508,828757450534707336),(1509,113643491687314119574618153),(1510,544988886930464797),(1512,139100368904345),(1514,125906766340259),(1518,13134626775416653520932),(1519,139104060407981),(1522,990887036516016276),(1523,238717170945859609),(1524,8634049121127664689300),(1528,70126147164364328548991108),(1530,299614134304675812642107269161),(1531,111225344855152482161369129),(1532,99136086609449551411879961),(1533,309520676712101926535529283644),(1535,487303126885849985665942617435662641807364),(1536,4464566983829928452137),(1537,107598235323386771469148165),(1539,114859316620744659197927469),(1540,846777897163530403),(1543,93090424327065744601137177),(1544,1042383296474774176751472156708),(1545,2695465),(1547,13134568226422339960883),(1548,732894658104826098746225098777),(1549,1107986674477195414),(1550,1031425481885556869),(1553,1121523864994226360),(1554,136903761756313),(1557,107598235323386772274618404),(1560,136901815607460),(1562,8449599696438547390597),(1565,1085496718383685796),(1570,107598382910851810972770345),(1572,4132548103554900525128),(1574,2109620692289638907222691686940680),(1576,8117540287063797285021),(1577,8117540287063797440674),(1581,1139539913710731452),(1584,12544222869320035377172),(1585,13134590746069945851940),(1586,117110136406173),(1590,107900466539568310081847304),(1591,257522055762165881731721461768),(1593,973128469445687188618243383332),(1594,1955557556338580234265),(1595,12544213862120780636180),(1597,9335178527112722612397),(1601,12544182333624451440660),(1604,1139514621720625180),(1606,141304224686176),(1607,141304223629408),(1608,106389051208818866430148639),(1613,12618117933655130808342),(1616,9335174032860353568969),(1619,1062975417148006469),(1620,93091014622874453233836052),(1622,886400735498763035597200547881),(1624,732891939054749633958316810245),(1629,113945612425733335698653254),(1630,207261968826416),(1631,12544673261168609632338),(1633,2454463746419636691600172789440532),(1634,13872496543862459392073),(1635,983017483092640513862955843588),(1636,7220795340956863731536012347850756),(1638,13134568228071808999492),(1639,89464606297072073175277604),(1640,13134563722822712401961),(1644,8052879221495981032252856479358994),(1646,13872496534515737886761),(1647,6896281737849742154170767683862548),(1648,11806353089327075295257),(1651,136901345706132),(1657,8449514110450958409861),(1662,402935699645688325389375637773768901074952),(1663,402935699645688325389375223438204666552328),(1671,2892057),(1672,1873559571420086313),(1676,1022435876964696212),(1680,3911101602428839280644),(1681,1107985025276780694),(1684,16911933493),(1691,136901345779881),(1692,1121518367436087494),(1693,3023169),(1696,299612925157432203340471992349),(1697,1153060609002873052),(1701,125905692565650),(1702,10920981438528873594905),(1703,16783288479585856710620094892066676758),(1706,3246865667546287382536),(1709,765081099126245985893602328601),(1711,8560320691625230835845),(1712,111225344864159682825420845),(1714,111225344864155832655675433),(1715,279805582334304714428468559919),(1717,886400735498763035597200875593),(1719,693275741144415474181533311001),(1724,1022571721747150195846537592854),(1726,990910679707459780),(1735,106389641527148872540430368),(1736,1441220603993784365),(1742,9187586561772529033369),(1744,812122821726039217393512292360),(1750,75264081708555525170733222),(1752,812122821726079750339444654148),(1753,9187586561773334503608),(1754,1711436585461702716),(1755,9187586551327168594089),(1763,7969822190145161461781),(1764,108205022599515166208704582),(1765,693273021061321341265286209541),(1766,940927521757140248149421752349),(1768,9445854497302611009720),(1769,940942028867007175288410570820),(1772,140754200338601),(1773,7221300422609028972433430093930532),(1781,140754200436905),(1783,13134635782615975370820),(1786,3911146645022921293870),(1790,119697676230361338300080188),(1791,1711436583984922653),(1792,1711436584387829820),(1793,9187586560124268249257),(1795,8117540287062857719961),(1797,107598567396306946577735716),(1801,1765463836863447070),(1802,1121517267924459668),(1804,13171520269061697765432),(1805,1693419987257458729),(1811,9335178533708785746077),(1813,91882494816277030928498725),(1815,7221300421399992323735570958688292),(1819,8892375579807966347400),(1825,25390246441303525124358148),(1826,2454463747326441660207795185958948),(1828,4612231007312170688537),(1829,118211795796121),(1830,7859218300090709074056),(1833,1711436585059000380),(1834,11363649242107258019859),(1835,959366238043406493),(1837,299612924972964776347271864349),(1838,693275741144415467583859531796),(1839,1441214007192494121),(1842,139104060407996),(1845,125905424130194),(1846,8375812720143709257879),(1847,10330613570576129925140),(1853,68916741670855888258367620),(1854,12080062489),(1855,13134590746619634556964),(1857,13134590743870720876589),(1858,35893476559417857741561012497716887612),(1859,309517654618958859791048974396),(1861,12080840761),(1862,11543650353),(1863,128657693253789),(1865,7859263336088862007444),(1866,4381456082568430915963916080717860),(1869,32040260867454665727688722),(1871,119697676230361337964535868),(1873,9445872513899741094076),(1874,122060220711059),(1876,8449581680390569533588),(1882,1153060608667246805),(1887,1126020859833065525),(1891,1693419986855059512),(1893,71335183677956398759051412),(1894,140754200363224),(1895,1062977070777917636),(1901,75263602228335191608819848),(1904,9187586566721136828600),(1905,309521885268959629844599250964),(1907,14020088501504527933500),(1908,387334858734755858),(1914,7221379654700699738004498948890644),(1915,1031441424804323485),(1919,140754468700348),(1923,9187509993982599512265),(1926,126035128795207673676472340),(1929,1153060609606656188),(1933,1031445275377049801),(1935,1080989268317118505),(1937,8707709974640019669149),(1938,959366238043398301),(1940,1139541012484030637),(1944,1121531561441304745),(1946,8560320675682312306834),(1948,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1798905 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c72184930ff9 0x32a4339824f0f6a 0x50c25d82591146 0x17ac14e88810336) (w 0x39f4463814b0bfa 0x3b841e6885d04a6 0x4a446f8ca111ca 0xc01e83090d32)) (q (w 0x45c47180571152 0x123c04781828297 0xc3423081ef1d96 0x3540428b5a8307) (w 0x236425f847f003a 0xd741e0832f1e0e 0x186432d836b06a6 0x23441868a7f0306))) (q (q (w 0x32842de88e50296 0x22a4230812911be 0x5ac1298e7d00ae 0xf418488c710ba) (w 0x45c47186990006 0x4cc0a7401d819a 0x1b2c4ee84d3110a 0xaec694888d10d6)) (q (w 0x7402bc2b70572 0x76001803d0612 0xc01e80570611 0x238c34c84f280af) (w 0x68459888d0819b 0x22d450a8881030a 0xfac3e5888d1d1a 0x2c29580cd0782)))) (q (q (q (w 0x23c36580cf017a 0x237c0b582531cfa 0x35647288e30de2 0x20c2cf832b0cd9) (w 0xe6423088a88253 0x1cdc0d085f50b8a 0x1e343c888f313a6 0x1f2c446414b92c2)) (q (w 0x4a4468814b029f 0x134c37888df10ba 0x118418d418391ca 0x60c1b289cd152a) (w 0x134c70a86cb0252 0x148c487418391ca 0x6661b283690636 0x207c446814b11a1))) (q (q (w 0x1abc19581990f96 0xf0c1fc83f508c2 0x1a6442e81830016 0x385436586f111be) (w 0xc2447188e509a6 0x243c2ec88ec8307 0x148c18b832b0ace 0x66637880830b3e)) (q (w 0xb7c02f80470f95 0x664468814b111a 0x35470a86cb0306 0x94c73e88c709a6) (w 0xc01e830910ba 0x237c02b801d0d32 0x45c47288e30de2 0x22040cd8ad8808f))))) (q (q (q (q (w 0x356435809f0202 0x66400583c30d11 0x238c34c83090252 0x35446886cb0a46) (w 0x1bc446f885d02d6 0x148c1a8412991c6 0xdaa0c1c3090d96 0x66626784bd0df6)) (q (w 0x112c43e41a59e72 0x28fc4918880836f 0x1594042841509b6 0x6dc45486c11cf6) (w 0x60c0d2800b0d12 0xefc22586cb019a 0x1bc446f80470252 0x231c42e82531cfa))) (q (q (w 0x1a64001803d0612 0x239402b801d11c6 0x66c4884047822e 0x237c4688243010b) (w 0x21cc4298f1f006a 0x5ac1fe844b08aa 0x33647188bb1152 0x234412180350109)) (q (w 0x214c46f85731102 0x5ac4398ecd137a 0x134c0a5888c810b 0x3560b580d513c6) (w 0x184437383ed11d9 0x23442cf8523121e 0x1b2c34c864101aa 0x21645d88a9010a)))) (q (q (q (w 0x83206ac69912c5 0x164c11e8c4515f2 0x145c6f58881006a 0x1874446836b01aa) (w 0x241c37385e30c3e 0x26d42d288d1134a 0x334195808511be 0x11c45d86cb1152)) (q (w 0x21741298e7d11ca 0xc01e8309118e 0x7408b88e30d32 0x394c1a6404780ae) (w 0x3360f58848810b 0x23f425d8407010a 0x101a042c47901fa 0x1ed40a180d58976))) (q (q (w 0x231c04285fd0bd6 0xf442e82531cfa 0x11e402380570006 0x1b3c344408591a2) (w 0xf0400e80850a46 0xf418488e30d32 0x2232042c1170006 0x23b446f8627014a)) (q (w 0x167c2918a8f01ea 0xcac48740a586d6 0x22ec440834b0b5a 0x1a6446f86fd1502) (w 0x21405288d10da2 0x39f4471801d008e 0xf4184885d04a6 0x3d608b88c70006)))))) (q (q (q (q (q (w 0x7ea07ec01d0b52 0x169418480fd053a 0x45c471801d01ea 0x1d2207ec003007a) (w 0x2a14591886b011e 0xc1c1d0835d005a 0x4a60cd836b08c2 0x2af41d388910399)) (q (w 0x8c409982d300c2 0x31bc48885e3111a 0xd42c9886b08a2 0x66c09488a90e26) (w 0x22f421580fd1102 0x23441b5805702d6 0x39f40238085014a 0xf4184885d04a6))) (q (q (w 0x3d42d288c70006 0x3f608b88e3003a 0x21ac591808f17d1 0x22a42208713006a) (w 0x5ac440819b1272 0x21405288d100ae 0x21741298e7d008e 0x308c22583bf118e)) (q (w 0x7407a85a501fa 0xc01e830911c6 0x2fa443540f5822e 0x3d2094c08f013e) (w 0x7407e844b1296 0xc01e830911c6 0x252c44040f5822e 0x7442e803501fb)))) (q (q (q (w 0xc01e83090896 0x3a7a0a1c11711c6 0x9443a180871256 0x2d8c0848b230ce6) (w 0x22a409481430297 0x294468805702d6 0x39f400e8047010a 0x1a1c463885d04a6)) (q (w 0xf4184844b01ea 0x4a608b88e30006 0x216c1948ba31cd9 0x112c29586870b56) (w 0x22a422081288287 0x217418488c70286 0x744718003007a 0x3d408b808506d6))) (q (q (w 0x50e0a2888c8253 0x2db4044806b0291 0x250c0f086fd04fa 0x8940a14089853a) (w 0xe2400580891102 0x13441fc82f1062a 0x52c047809f10d6 0x1b4402b869902d6)) (q (w 0x21405288d106d6 0x94c73e88e3008e 0x3d429586870612 0x217445e842b003a) (w 0x231c001803d022e 0xe2404441438252 0x27c43584d107f2 0xdac3688699011e))))) (q (q (q (q (w 0xc244718047010a 0x4a400e80f50d0e 0x22a40a180351102 0x45c001803d10ba) (w 0x8241188ab68113 0x16b4044829d03c2 0x50c01680351102 0x5ac1298e7d1152)) (q (w 0x15c00e88e30d32 0x217409488bd0856 0x231c001803d022e 0xe04016814a8113) (w 0xc1c68c83f3011e 0x10ac04484610b56 0x3d43438129117a 0x2141b580a511a2))) (q (q (w 0x21740b582531cfa 0xc01e830911c6 0x11c02b801d022e 0x21544684085918e) (w 0x16942cf888111be 0xb8435b40898b5a 0xa7447140a59176 0x1a4c69d8ce081eb)) (q (w 0x18b407a88810486 0x1ae405288a90ace 0xc2446f86fd1176 0x21429486d10d32) (w 0x15c02388c70112 0x94c73e88e3003a 0x45c001803d10ba 0x964339827281eb)))) (q (q (q (w 0x2043c688f31256 0x5ac497888d0326 0x3f442e82531cfa 0x26940fd80a50d66) (w 0x11c042808901ea 0x238c34c801d00ae 0x45c184885d1cfa 0xc12988c7007a)) (q (w 0xf60018a92803b 0x295202bc42d171d 0x270a042c5b31356 0x29d202bc05711ee) (w 0xa9c3934089858e 0x1bcc02340a58b86 0x6e424e40478d72 0x178c600853a81eb))) (q (q (w 0x3f637586e7056e 0x3f200ec6f50039 0x1a9441689d30336 0x3f600182890b22) (w 0x231a08bc6391511 0x1174463412988b6 0x51623588c68287 0x231a0a5c4c5118d)) (q (w 0x1bdc463418388be 0x6de26688c6834b 0x231a0b8c171118d 0x131c463416f82de) (w 0x7ae26488c6839b 0x231a104c4c3118d 0xea4463420d8a02 0x8961d588c6842f))))))) (q (q (q (q (q (q (w 0x231a118c469118d 0x1424463423388a6 0x9ce22388c6848b 0x231a153c4b7118d) (w 0x12e446342e18a0e 0xd3627388c6862b 0x231a0b9c173118d 0x142c46343698a2a)) (q (w 0xe2628788c68703 0x13a21c7c50d118d 0x13bc37f439989de 0xea62778474874f) (w 0x2eca1d5c4ef08dd 0x12fc41c43bd8b6a 0x102e09487b087ff 0x2252023c6d1008d))) (q (q (w 0x1a444e144158582 0x10ae1438d6e8833 0x27ea223c691171d 0xa3439944538252) (w 0x116e2fa847288ab 0x4c222ec2810bb5 0x1a4402b445f897e 0x11a60018cc280af)) (q (w 0x1fca235c2870e25 0x1a44370446f8be2 0x11d60a586ea88e7 0xe0223cc24313f9) (w 0x88a1c4c38900e6 0xa4c56742238252 0x11fc24283f2891b 0x2374183835288ff)))) (q (q (q (w 0x85c094834d0652 0x12761498a1e890b 0x115c025822506b5 0x12e60de879a896f) (w 0x193a25fc28f0d49 0x329a11ac633046a 0x24141eb83e10bc6 0x15410f43d7895a)) (q (w 0xf7417c8241034e 0x94c2fc86d90ce2 0x2d043dd87570e52 0x218415b8db5092e) (w 0x155c15b839d095a 0x2429881e701ae 0x241441b877502ea 0x168c5de882d1256))) (q (q (w 0x149c0de83cd17e2 0x1e04780070662 0xd5202ac2151e45 0x356c46440d7844a) (w 0x69e143823f0326 0xda210ac285111d 0x240e442f982b2 0x5f40f241c9800a)) (q (w 0xf760748d2283cb 0x125e1d9842107b5 0x1ada261c1431d99 0x242467081431606) (w 0x16e415c86511046 0x1a644598881111a 0x22a2262ce8d001e 0x30640a18b0315aa))))) (q (q (q (q (w 0x1a64484876b19c2 0x1942263c00f1166 0xae40c984c71046 0x9fc2628e8d111a) (w 0x151423f836a898b 0x1b9c76686230c22 0xe5c0a581430702 0xe4436582e51152)) (q (w 0x2c0c041881085cb 0x131445982e508ff 0x3c45942e5801e 0x52c136886a898b) (w 0x11fc136c6e709a6 0x1a8436584c5111a 0x1b2c136447f8bc6 0x8d404984fc84db))) (q (q (w 0x1e4c22087370fe2 0x3384454832d0f22 0x9b4581808302d6 0x223415c85fb0bd2) (w 0x11fc2f186a11d1a 0xd42041c27f05ca 0x2ebc1804093935e 0x16742fc88de84db)) (q (w 0x23c44c88ed111a 0x1b7c1ce82f10bc6 0x2fe2172c92b173a 0x25e21a8cc191826) (w 0x27cc172886b0f1a 0x1bc420e88e5093e 0x220c53b82b7034a 0xdfc15289bf0f8e)))) (q (q (q (w 0x238c4598309047a 0x1e6c0de85df1102 0xb9634c85490d42 0xb9460e83e50015) (w 0xb9634c85490b62 0x1af41ec845915ad 0x3a1c42185a50e36 0x128447285ff0dbe)) (q (w 0x1a640d286f10866 0x1fec176439d85ee 0xf244c588431102 0x208453c8145095a) (w 0x237c120858b0bea 0x21aa176c2bf073a 0x1f9a1cec2ed149a 0xb8409243e5874a))) (q (q (w 0x7cc54e802d07f6 0x18b42b881d102fa 0xcac3b18819148a 0x72c34383bf044e) (w 0x61408e88810b92 0x22cc065826f0e72 0x51441886bd073a 0x90410d869914f2)) (q (w 0x22a446888df0b16 0xbc43ea826e823b 0x32c23286e507f6 0x274c17688b31472) (w 0x17141f2881910d6 0x162c2fa811d0fce 0x47646888a911be 0x169444087fb1719)))))) (q (q (q (q (q (w 0x261c23287391086 0xbb425388b30dbe 0x20c42ff89f310d6 0x4740d286f111ca) (w 0x476454869911a2 0xafc4c441cb85ca 0x22cc3f383a510d6 0x237c12086990a92)) (q (w 0xf2442f888c83e7 0x197c44642e1895a 0xf7c1ed833710be 0x125c45e8af30762) (w 0x210c422871b0e6e 0x30c43584ad05c2 0x1af42b9826f011e 0x29e40d288df1102))) (q (q (w 0x6cc2a488b307ce 0x220c2ef8a1d0016 0xcb434c81451c06 0xb8645481451106) (w 0x7cc0058a171119 0x380c2d885df0fce 0x287434c83e70d7a 0x6f44e0800a83e7)) (q (w 0x28f2172ca1d0366 0x74477185731242 0x21ac13e8bf10f86 0xadc47285271696) (w 0x2c04780c3021a 0x1e6c137826b07c6 0x100c1d9832105ca 0x10cc0f98459117a)))) (q (q (q (w 0x1a642a488b305c2 0x22320f9ca1d1152 0x29dc3e381c30396 0x152450e81f31236) (w 0x27c0d341f38d32 0x25a415b8454834f 0x8d40b0899a85c3 0x25d4053864918c2)) (q (w 0x234436582e11166 0xddc2f185f50bd2 0x1e3c40d83470ca2 0x1d9447189050ea6) (w 0x27f418f87630ed2 0xe5c1a88c1910d6 0x19040d3823f0b32 0xd41988193050e))) (q (q (w 0xd9c44640a78882 0xa4c464888b034f 0xa1e04f88df003a 0x2344186861711d9) (w 0x22a42b985850b22 0x23cc4168bcb0d52 0x22cc14988df050e 0x114a143c003001e)) (q (w 0xe041df860d069a 0x85c0a588bd0dce 0x107422188290862 0x21aa170c6cb01e6) (w 0x74170828707a6 0xa1e00788b311be 0x25a4306845f06d5 0xb7406886cb1c4e))))) (q (q (q (q (w 0x226c00788b311be 0x1aa2143c8e3050e 0xb863508585100e 0x29c2172c5a70909) (w 0x1b5c43588491212 0xbb62f8848f039a 0x78c18385dd0ae1 0x314c04989af1afa)) (q (w 0xd3417288df05da 0x23441df8329109e 0x226c41488b3117a 0x3cc34586670006) (w 0x10c421e8443083a 0xca4172884e85db 0x237c172c3bf0d36 0x3cc183c829117a))) (q (q (w 0xbb45cd84310886 0x201c35242ed8526 0x1a8445982ed0b0a 0xdaa176c43d0526) (w 0x3c6c53f8209054e 0xcde2d98209861a 0x226a1a8c2931c35 0x20a418382231742)) (q (w 0xf0415388e88447 0x29fc1b3c36b054f 0xd44111439d9732 0xbb4218844301e6) (w 0x2342111c43d1166 0x22a4224832906b2 0x127445e85730b22 0x1314353868f0d56)))) (q (q (q (w 0x88e149822305c2 0x2554170c3c50731 0x3b434684570f12 0x259405b880a85db) (w 0xa5c50180ed152e 0xd66243839886a3 0x1a3c45e82ed0ca9 0x1a9a176c22310ba)) (q (w 0x32c54b43a5851e 0x386c13f82891136 0x22cc45e83bf124e 0x10fc21a84291152) (w 0x217417683a5083a 0x32c26542ed8446 0xa3c35280031136 0x10b421c88bd1166))) (q (q (w 0x1074111885d1152 0x22f434784be878b 0xf14111885d12ce 0xf1440384be878b) (w 0xf1646885910d42 0xc44d817306a1 0x22cc21188bd097e 0x88c42e841d078a)) (q (w 0xf16468859105da 0xd421efc28f0d55 0x1a3c44d88bd0466 0xf141ef43518006) (w 0xd421e2c8d10b22 0xbb425f835182e6 0xe721efc22310ba 0x12da1cec523061a)))))))) (q (q (q (q (q (q (q (w 0x22cc21188bd0652 0x22a411883a5073a 0x16142cb859b11be 0xf141a883df0ae6) (w 0xbb6111885d05da 0x24bc0e4817f1539 0x29fc30586cd0bc2 0x5fe29186391876)) (q (w 0x7261bd85cd0c09 0xf721adc21706b5 0x1b2c3b7439d8d3a 0xb8c4ec8e0a874b) (w 0x210c36b86670cde 0x27ba1e2c5f11822 0xf7629d8bdd0a2e 0x89c147878d0225))) (q (q (w 0xf8e11e886c87bf 0x36421f2c16f0249 0x117e35288371212 0x32ea23fc21706a9) (w 0x10662c184190642 0x121628280e912f5 0xc641b58217022d 0x16744dd814b062a)) (q (w 0x1b9a08bc6cb1a86 0x45c46843198296 0x2c5a08bc5850b22 0x1ba42478257056e) (w 0x743658d430c2e 0x9641c28740890f 0x1b7c52b86c306ee 0x24ac4ef8b970f8a)))) (q (q (q (w 0x20dc3c38bc1105a 0x2f921c2c0030d4e 0x65444681331276 0x3c42e8a31103a) (w 0x20b448287a71256 0xc35388370f0e 0x2f944464497850a 0x125c047874f093b)) (q (w 0x123c256886b02de 0x34a45e087a7070a 0x2414495848711ca 0x1a9c41b882d0f0e) (w 0x217432082850006 0x6a40054487801e 0x13c218885c8353 0x12de5e08cd8892f))) (q (q (w 0x98225cc2a10971 0x380a00dc01b0032 0x183a25fc699028a 0x13c44344c78542) (w 0x1c51988e48993 0x6f4150826f0186 0x22a421c85b511be 0x1e2dc88e30b76)) (q (w 0x12e40038a1d0015 0x149c2648bf0800f 0x12e40de8a1d0016 0x1e1508007079a) (w 0x6f4003860f1165 0x97443540078542 0x1464190899c84bb 0x3c445486910aee))))) (q (q (q (q (w 0x10740c18463117a 0xa840d58a0f01d2 0x614065800711a2 0x131c0da888d11e2) (w 0x238c34c824a8357 0x3a4c26381bb0356 0x6ae00382a10196 0x24dc0a2821311bd)) (q (w 0x2344150811d07ce 0x291c45486991166 0x22340c281ab000e 0x5144c541bb836a) (w 0xc842fa89348497 0x51446f85750a32 0x24dc49688bd083a 0xa8408e838b07ce))) (q (q (w 0x291c45482f70d32 0x1c46881ab1166 0x2742f8824a8973 0x1af408a826e8497) (w 0x92c46f8a0b0b7e 0xb6c43588e5095a 0x6ec25c888d1456 0x291c45487d3056e)) (q (w 0x1c46882a10d32 0x240208ac1ab1166 0xedc05583cf031e 0x274c1ec83e1076a) (w 0x8bc101418f920a 0x78450188bc8377 0x238c150868d0d1e 0xb443e9424b822a)))) (q (q (q (w 0x22ca1e7c8e5076b 0x23442c781ab1446 0x92c08a88e3000e 0x28ac318888c8973) (w 0x17cc3e284ad10d6 0x1c468858f05ee 0x238c0d588b30872 0x20b449589d3022a)) (q (w 0x126425587ba898f 0x5c04c83d90e22 0x150466686750a3a 0x163c17b85391dea) (w 0x323437344ab8872 0x237c0c7848f0942 0x178c2fa86010bda 0xb74446886b0956))) (q (q (w 0x239436587d305b6 0x20b448289d3098e 0xbdc2c784390972 0x6ac459800711a2) (w 0x323a0c7c11511c6 0x1f4c37382db024e 0x12b425088e50d96 0x22cc00388d1091e)) (q (w 0x2c52093c5e30356 0xecc04788bd08ae 0xa8409383d907c2 0x49e02781ab1166) (w 0x22342ff856311c9 0x12ae00388d11456 0x49e255812710d5 0x22b225cc9d313f1)))))) (q (q (q (q (q (w 0x150428c81850b5e 0x13c00388d10a72 0x45447181270972 0x49e0c788a90496) (w 0x115c24f8af71179 0xa8471b44b98462 0x162446f8573009e 0x454471800711a2)) (q (w 0x13261078124898f 0x92c26381df1476 0x234408a88e30aee 0x77e150804f000e) (w 0xecc2b183d107b1 0x115c25c88bd11ca 0x22cc09381df0462 0x49e0c788a90356))) (q (q (w 0xf462bb88ef11bd 0x1c46882a10b12 0x22a4027811511c6 0x61448a44b9831e) (w 0x158c47288f9119a 0x234415080c30956 0x238c0d588b3000e 0x46a255c24b022a)) (q (w 0x23c407484c7841e 0x12844db808f14b6 0x22f425c84ab10d6 0x22cc150823108ae) (w 0x92c08a88e30356 0x12e60c788a9009e 0x2402265c20f0e79 0x1c8c1ed8175076e)))) (q (q (q (w 0x13241dbc08f1476 0x20b449583bb099b 0x12841da88e50d46 0x238c15084ab10d6) (w 0xbf4027824b022a 0x1c468812705fe 0x12e40ef81ab1166 0xd721dac18f1152)) (q (w 0x1322255c5c1042e 0x22a425c804f0542 0x2562267c24b031e 0x5d428d88bd17fe) (w 0x28ec1db89b707b6 0x20ac49084cf011e 0x92c08a88e30d46 0x1c46882ff05fa))) (q (q (w 0x237c0ef81ab1166 0xbc425c83b50956 0x63c454804f024e 0xede06183e4824f) (w 0x21ac09384ad079d 0xa8425c83b5076e 0x22a402781ab1166 0x77c3514127831e)) (q (w 0x77e125811511c6 0x22f43518b8107a1 0x241441681df08ae 0x1c46882a1024e) (w 0x13c125811511c6 0x132a003c18f1152 0x22a4027824b0542 0x1c21188bd031e))))) (q (q (q (q (w 0x45447181ab1166 0x174c3218202800f 0x2bd41a08157045e 0x279c5c98b2f0ab6) (w 0x1f3c49089d30ea6 0xbdc415882d106a 0x1a208ac3210a32 0x2c4c5a44069813a)) (q (w 0x734435412785a2 0x25f44e8863a831f 0x3742bb80f08357 0x1d144b981030d56) (w 0x3c43c78a7c81e3 0x11ba078c29102ca 0x237c3c685f104f2 0x20a42228a5905d2))) (q (q (w 0x6ac15b829101e2 0x21ac0b2808f052a 0x3c4598a5b01a2 0x2232078c00710ba) (w 0x242417582411a6e 0x35f417884051002 0x16fc46f87e7041a 0x267c1df844b0822)) (q (w 0x146419688a9039e 0x1a640808db7144a 0x6ac15b80f111c6 0x21ac0b286d1052a) (w 0x2fc00581dd01a2 0x3c4598a5b01a6 0x2342078c00710ba 0x2fc00580f117aa)))) (q (q (q (w 0x22cc0d58a5b01a6 0xa54003885d001e 0x73e53e886a81e3 0x1a9c41b890915fa) (w 0x2c0445e84310d1e 0xa54148838703c2 0x1c42e800f1166 0x22342ff88f1030a)) (q (w 0x3c40de88d1036a 0x21ac095810083bf 0x22342ff81ab04ce 0x22a40de88d1036a) (w 0x1a646db84890286 0x22cc07888f10786 0xa54003885d001e 0x22cc57e81df11c6))) (q (q (w 0xa54003885d001e 0xfe4094831a81e3 0x1400480bf18a6 0x3c409388e4800b) (w 0x217414a800f1166 0x173420c4007800e 0x2636186d90b9e 0x24fc2d183c31e69)) (q (w 0x16ec4f5412783c2 0x6ae2c4856e8257 0x22f4178849706b9 0x1074172853f042e) (w 0x1a9c459866f094e 0x20b452486d90dbe 0x23f4479890b1086 0x6ac46f80030f06))))))) (q (q (q (q (q (q (w 0x16444408573070e 0xb24228858f1152 0x217402788e0836b 0x22a40da8261013e) (w 0xe1c2c8858f1102 0xb240d588df08a2 0x23bc02788a8836b 0x1a9414d85770b1e)) (q (w 0x210c04f897310ba 0x237c0018dcd04c2 0x26ca0dec2c90356 0xc1a0efc249009e) (w 0x77c42e8a870862 0x1a9c2bb858f1152 0x6f4479882d0d4a 0xb240d588df0006))) (q (q (w 0x6ae0da85ff111a 0x20b438b85330d49 0x2b42568f0d04c2 0x23420dec2c90006) (w 0x82c51381851b9a 0x9242e0804f0536 0x24ac41b8787111a 0xc14286a5105a)) (q (w 0x19cc53088d083bf 0x27c459825b025a 0x1e1c0ef885d001e 0x223400186a5106e) (w 0x1b620efc2850576 0x19cc3c3892b0936 0x1a9c36e8837105a 0x95417288bd0862)))) (q (q (q (w 0x27c14282bb0006 0xdaa125c00f1166 0x283475a84f70742 0x92c472801d0c3e) (w 0x22cc09688d10aee 0x4b612485c1001e 0x92e0d085ff0369 0x15dc42e804f1159)) (q (w 0x86c0ef85c1025a 0x66c440818511ca 0x14e404b8e9a825b 0x1b0c36289d3102a) (w 0x23ec41686730cde 0xb24001858f0d4a 0x4b446f41df850a 0x6440ef88a908de))) (q (q (w 0x23941648003036a 0x25c40a412d850a 0x24ac6ff874104a2 0xc29a86a5105a) (w 0x17ac2f882850592 0x24ac6e641b58bfa 0x77e41b882d0f0e 0x77c17681ab1101)) (q (w 0x4b40da81bd1166 0x2394142824b111a 0xdd474d8e42825b 0x14e436f8a49012e) (w 0x1b144e9892b102a 0x20b4339866f0d86 0xb2400186a511f6 0x4b6368812c8357))))) (q (q (q (q (w 0x185c446873111bd 0x6f672488e50c4a 0x6142b9894904c1 0xfb429287670a9a) (w 0x1ba437382b7120e 0x27c001841d037a 0x392447286cb0516 0x77e00e83a6837b)) (q (w 0x238c72488e5037a 0x39240ef88e4837b 0x6840d3424b91c6 0xadc145809f04c2) (w 0x1a9a0d3c6cb0dd2 0x69c13cc8f3105a 0x3924472828b0006 0xc20e8278834f))) (q (q (w 0x241c77f42798516 0x884446861505aa 0x234412581a704f2 0xa2c72488e5037a) (w 0x69e471841d013e 0x22920dec5891025 0x309455642218982 0x2f4442e424b8612)) (q (w 0x226c0038881050e 0x19041e986f1003a 0xa1e14c8cfc84f3 0x1d143b28e6f011e) (w 0xce455a878f01ba 0xa3401a8699057e 0x11040038881047a 0x1d94143429582d6)))) (q (q (q (w 0xbbc55a878f01ba 0x1c440828d0d32 0xa1c15b8916850f 0x5ac14a886b01a2) (w 0x220411e80350882 0xfc45854287800e 0xb6c376890700ea 0x114203ac6cb0c4a)) (q (w 0x264c62842958342 0xb640a18f250bae 0x21ac15288508543 0xb560b5816910ba) (w 0x26fc2408c090015 0xa94183c2cd05d7 0x21ac0e682a086bb 0xd7442e830902ca))) (q (q (w 0x54a150c15905aa 0xbf448041538d96 0x1b5c337853900ce 0x19a16ac3bb0316) (w 0x2ae05582ff178a 0xe041e083bf09d9 0xbf60a1814b0746 0x9fc60c8aad10b9)) (q (w 0x8fc34c81970d76 0x51418442ff8ed6 0x2bbc40082ff06eb 0xbfe2fa81971166) (w 0xe8c1df82f30711 0x1b2c17f81430296 0x237c198853114f2 0x158418442f391ca)))))) (q (q (q (q (q (w 0x1f2a1c0c00305ff 0x136c435888d07fe 0x90c51f8be7014e 0x158442e40a78336) (w 0xc37888df014e 0x29e00186cb05fe 0xa1c42e82a50239 0xb6c446862b1166)) (q (w 0x1bc446f83310a62 0x2172143c0a71136 0x208c51c876b1a9a 0x18ac2e281971166) (w 0xe26484897685ff 0xe221d0c2431046 0x100445e43898486 0x14dc247827b1a9e))) (q (q (w 0xd1c59584fd05e2 0xe243d787f517f2 0x110414683a10ca2 0x162c51c885d006a) (w 0x22341508243072e 0xbaa150c89b05fe 0x22341508309054a 0x29c143889b05fe)) (q (w 0x226a053c6f111be 0x29c44080070702 0x1f2c1e08348850f 0x1acc02342a18d96) (w 0xec4a542a58d5e 0x17142fa881913a6 0x359a01dc0071136 0x5743fa423b8476)))) (q (q (q (w 0x5a409c84e11b1e 0x146411d84270576 0x1c0c38f4139872e 0x300c1a0803705ea) (w 0x274c3d48b87067a 0x1fac3f687cf1242 0x13843f78d8f0fd2 0x146400183970b16)) (q (w 0x31320aec321084e 0x40bb82f5006e 0x2cbc19e81d91336 0x162c3e78921170e) (w 0x2204003889b0006 0x1c7c19084270a32 0x6031875d0e56 0x1fdc6d08c03006d))) (q (q (w 0x1cac38f80010f4a 0x1c44d83970b16 0x57421385191102 0x226c0b481391cfa) (w 0x146411d8881000e 0x113c1f94001872e 0x13fc0e882f1091e 0x1d4c3f88b2f0682)) (q (w 0x1df43c287cf1242 0x162c21383210002 0x1c44d8003072e 0x363a000c1691102) (w 0x110414188251a1e 0x257c42e80dd09b6 0x445e89ed12fe 0x5a4080832d053a))))) (q (q (q (q (w 0xec44682a110d6 0x1c44d8287054a 0x1bc446f80a71102 0x619886990a62) (w 0x381a01bc5ff0529 0xbdc4598183039a 0xf04794403b85e2 0xe8c3738383111a)) (q (w 0x14c458182fd05e6 0x2394365814b0662 0x3b3432c86e68203 0x14c458182fd0202) (w 0x2394365814b0662 0x453c41018286 0x10fc351400191ca 0x5761188bbe8273))) (q (q (w 0x5de0c1814b12ad 0x8ee094821706d1 0xe120d5c1b50355 0x6520dac435093e) (w 0x20b43c3892b096e 0x6440d54195906e 0x20dc3c38dcd0346 0x6ae14280030d4a)) (q (w 0x1efc143c32f0909 0x113a08cc04f0232 0xa6c09381dd0642 0x6b409541dd8d02) (w 0xa8614288b0852b 0x175a175c2f1182d 0x2a5423a831b048a 0x91616f814b0d92)))) (q (q (q (w 0xb7e28c85791855 0xbce1908b930f56 0x6ee4e481bb1af1 0x36a17ec34f1135) (w 0x22a206dc29b049a 0x1e9c38042ff8b06 0x93c380431b849e 0x227c12d87a708d2)) (q (w 0x2414459886b0576 0x2e405a841d0f0e 0x48c41b882d011e 0x86c10786a50236) (w 0x1e4142829b03ce 0x237a1a4c04901d2 0x23443de8bcd090e 0x107443788b310d6))) (q (q (w 0x48c04780b9016a 0x1a34446820f0236 0x1a3414d80490692 0x2d607488a905fe) (w 0x2e62e289d51d05 0xd26431893b0719 0xa6c34f80ed06e5 0xc107811b10d6)) (q (w 0x3b402489e90692 0x226a1a4c69f0536 0xd2600383490576 0xf1c04683591d49) (w 0xa6c54b823301da 0x1a9421a8214869f 0x5cc09142158d46 0x3b414d82330092))))))))) (q (q (q (q (q (q (q (q (w 0x1240914359917a 0xdce45e80ed0536 0x238c1c0c68d0995 0x280c0f0832d0ad6) (w 0x2a5c08880250416 0xdcc038829b117a 0xe241708af28713 0x224a170c8bd06b2)) (q (w 0x157c1748519050a 0x20ac41b89211212 0x33cc471868d042a 0x2f0c18f832d0ad6) (w 0x94105857305c2 0x5641ac8349018e 0x2a5c08881d100e2 0x280c0f089ed06e6))) (q (q (w 0x2802012c8bd0536 0x78419688e30b86 0xe0445e829b1406 0xdcc54b8111065a) (w 0x22f414d8a0303c2 0x31c075800a818f 0x1a7c07689e9004a 0x2304012c29b117a)) (q (w 0x1c44d40c7917a 0x31c4358359179a 0x22f4012844d1166 0x22f4076829b16b2) (w 0x1a7c14d89e90016 0x226a063c8bd01da 0x2dc0f08457016a 0x31c14d8b01069e)))) (q (q (q (w 0x116447188bd004a 0x280a05bc8bd004a 0x115c05b832d03c2 0x9614d88bd004a) (w 0x2de027823106b5 0x31dc063c7ad1c25 0x1d7c3dd40eb9906 0x39fc4ea8a448223)) (q (w 0x1e54174420b8bea 0xa5c4dc81f2842b 0x65c63641f38d32 0x2232170c57b14da) (w 0x90c170834986ba 0x48c2de802d11be 0x2204236837f1b3a 0xa5c54642e183a2))) (q (q (w 0x1f9c05388a8869f 0x83c34885a506fe 0x47443240a782e6 0x261c05388d086b7) (w 0x24a40658a0f117a 0xd7614b869903e6 0xd6c1ae804b0249 0x1194673834f01d2)) (q (w 0x7cc14b80cb1252 0x12b44f9886a86b7 0x140a1aec8310dbe 0xd7453c841f072a) (w 0x1f3c421881b0ca2 0x1fdc3fd862f0c66 0x223453685f50416 0x90c2bd8185035e))))) (q (q (q (q (w 0xdce45e83b30806 0x14c53c8df50569 0x1fc4421821f06ba 0x1fec31786330eea) (w 0x17d410588010ffe 0x90c2bd8a6d032e 0xadc061886b01ca 0xa5c1b98c3104de)) (q (w 0xf9c0f988d106fe 0x36742de88df08da 0x14e06e88bd0d32 0xa409280731db5) (w 0x2c51d804516e2 0xa6236829700a6 0xa413e80a705c1 0x7cc4688297117a))) (q (q (w 0x3674440835b1166 0xdfc2ef846d07ce 0xb443f340298d32 0xb840f281731862) (w 0xf9c01480ed1406 0x11b41bf8d9d0b7a 0x7cc4688699052e 0x474183888c8053)) (q (w 0x2572022c1f3052e 0x23c086827d0cca 0x1e6c5b8826f0016 0x306c51d4053852e) (w 0x2232039c297021a 0x169416688df0426 0x61434c827d03ca 0x27464488e4814f)))) (q (q (q (w 0xbca020c2130082 0x10446f85a50806 0x1cc48b80a701ba 0x51445e8053030a) (w 0x24944d3838b083a 0x22cc01488a9008a 0x1a640f988d106b6 0x2392014c881052e)) (q (w 0x2574481849f03d2 0xeac2e880ed105a 0xcc42c883cd052e 0x106471828f00b2) (w 0x7d401681730235 0x11634e827d03a2 0x12cc0aa86d505d1 0x1f843ef809909c6))) (q (q (w 0xcc3d6870d1202 0x3a464d887708f6 0x147428d804501ba 0x274c1ec853d06f6) (w 0x1f3c484876b120a 0x20ac41b882d0766 0x8cc5e5863d117a 0x16414b804106a2)) (q (w 0xa3c21c8715011e 0x238c17b81850b22 0x21dc01684c8808b 0x1a3c5e588370ed6) (w 0x2a5c1a788bd01d2 0xbdc38a808f008a 0x164414782970872 0x237a022c18511c6)))))) (q (q (q (q (q (w 0xc942d3879f18e6 0xeb41aa40599152 0x16418585c705e2 0x2e4c26e831f033a) (w 0x22f4016868f10ce 0x37407480ed10ee 0x22a40c28531079a 0x1dac41587cf008a)) (q (w 0x1aac41689d3106e 0x238c14784350b22 0x48a04cc8810052 0xa5c403804b041e) (w 0x28ec1a7409d8052 0xa5c04c809d12ba 0x220401480451152 0x178c37688e48133))) (q (q (w 0x2c345fa848f095a 0x223445e867d0846 0x6bc4ae8a031a46 0x28ec133886b02fa) (w 0x164414b808f0186 0x238c147834f013b 0x11fa053c8810052 0x14c44f285c705e2)) (q (w 0x126405584cc823b 0x47402c835f06c2 0xb41db819d10d6 0x274c5c98877063e) (w 0x20b43e7876b120a 0x108c354882b106e 0x37407480ed117a 0xa5c04c8351014e)))) (q (q (q (w 0x164429883cd051e 0x114454818511c6 0x1ed202cc8810052 0x46c26e80dd1566) (w 0x90c631820f129a 0x20ac3e7868f052e 0x1aac41689d3021e 0x26634e8591051e)) (q (w 0x1eb40e08cd11119 0xc94336879f0016 0x219c5c984dd063e 0x1f3c34780dd01d2) (w 0x20b44e9810f1056 0x131c0c285910d56 0xa5c04c88df0b4e 0x1a3c4548185051e))) (q (q (w 0x107434e80730096 0x22a422b88bd0462 0xa5c04e84c680e7 0x1cac2e68cac8133) (w 0xe4390871f0f5a 0x219c43b84e109ba 0x12c04c80dd01d2 0x1cc28c8bdd00ce)) (q (w 0x24843b589d3021e 0x1a3c4158837105a 0x8c422b88bd0d56 0x1144548059083a) (w 0x164414780f3030a 0x11601488e31102 0x2814426833311c9 0xa3c11e8059911a))))) (q (q (q (q (w 0x1c7c033803880e7 0x13846fa872b0a36 0x21ac061826e80cf 0x9a204cc297056a) (w 0xb9c13e82b7021a 0x26403381d70d3a 0x43c72281f903a2 0x274c3b5868f01e6)) (q (w 0x20d43f88073105a 0x107435588371212 0x8c422b88bd051e 0x19e14b85911152) (w 0x239443582c3161d 0x65c4468a05109a 0x20dc484807300ce 0xa5c45482310d56))) (q (q (w 0x19e20e8591051e 0x20dc0cb890900b1 0xa3c14b85d10082 0x14a020c8e300ce) (w 0x1aa445e81150d3a 0x19c02083510466 0x238c2c8828f083a 0x271c047826e8083)) (q (w 0x2392029c905052e 0x21ac02ccb49095a 0x2a5c04780c307c2 0x20b44828053117a) (w 0xa5c21c82f71796 0x12c2654067851e 0x2da204ec2970133 0x5cc06b8123063e)))) (q (q (q (w 0x14c17880a78096 0x1aa4415882d0f9e 0x22a404e88bd0846 0xa3c14b835100ce) (w 0x11402088e30b22 0x21aa029c8810052 0xb9c09b82b709ae 0x20dc48483b300e6)) (q (w 0x19e14784350d56 0x21ac5a482a911c9 0x19c45e8a970186 0x10d435588371212) (w 0x1644022804100a6 0xa4471828f052e 0x161410a40419102 0x3b4501895d1016))) (q (q (w 0x3b1a022c28f052e 0x5a402288bd0c52 0x30c15b886b0942 0x9bc135800b011e) (w 0x11614782970f36 0x14e1478cbd1d8d 0x23429182af13dd 0x22f434f83c70bbe)) (q (w 0x231407482b700a6 0x223451d800b047a 0x220402281c30366 0x234450e802911c6) (w 0x8cc54b40458082 0x3a41a74053852e 0x2e4c0ab870880cf 0x279c0eb81d50066))))))) (q (q (q (q (q (q (w 0x1dac1ce81f90642 0x20ac41b81d10f9e 0x22a42cd8bcb1c8a 0x22f421180670462) (w 0x2c11e807900a6 0x70c0d9888d1476 0xd4450e828f030a 0x161402c8b0c8067)) (q (w 0x14e137808f051e 0xa5c13581e30555 0x23941eb888c80b3 0x2f2c5a4885f105a) (w 0x22f404e88a90872 0x30c435805900a6 0x1e6c137800b011e 0x287402283510066))) (q (q (w 0xa3c14b804111a2 0xce440802911c6 0x2392020c2970795 0x22342c8804107be) (w 0x9bc0d981af11a2 0xa5c58f82b70196 0x23443d988a88083 0x32c2c8859b0b0a)) (q (w 0x24241478112808b 0x3941768053906e 0x52c54e83fa80b3 0x8f46a0818302ee) (w 0x2f4416d886b111a 0x104022805911ca 0x283c13782b7117a 0xcc45980cb163e)))) (q (q (q (w 0x220401488e3051e 0x256c1fa4033852e 0x5041b340419e72 0x1162dd81290626) (w 0xcb202cc2ed11c9 0x1fa033ce4b0132 0x12f4541407381ba 0x1eb40718e1280ff)) (q (w 0xc841dc8409088e 0x98c6d9408d885e 0x16dc23085130f72 0xca41cc895e8133) (w 0x2ae2698c50813b 0x3ba2061c5270255 0x6c3a840cb846e 0x38bc6ed824f04a2))) (q (q (w 0x232c79a40d784b2 0xa6c34e85a303c2 0x1b3430889dc821b 0x1a242938c50821f) (w 0x4561df869f04e6 0x156c2af822f03b1 0x1e7c3ac83230237 0x24843c384bb0e0a)) (q (w 0x20ac41b81a30322 0xc15e86a50616 0x15dc2228431050a 0x9cc6be411d8a32) (w 0x146411683ae8247 0x4de4618b9a8257 0x37fc3bf8db50f69 0xd1a0a0c4af0592))))) (q (q (q (q (w 0x2720aac37706e2 0x32fc092409d8892 0xecc118804b014e 0x4e4481882c8097) (w 0x1b143da40a78b1e 0x350a0d9c6c302fb 0x58464841c3803a 0x15dc70c89e482c3)) (q (w 0x6400a810883ab 0x4a415340198602 0xefc13983f48213 0x23ec4e98dee83af) (w 0xb8c2f88589105a 0x27634d809c83b3 0x78e18685a111d9 0x15020f2c6ad0549))) (q (q (w 0x316c2ae41e98342 0x152c4a941f389a6 0x25a426a80d103e6 0x1b1c75141f38d96) (w 0x23c142881483eb 0xc0ca8aa88417 0x1b2c0db8476841f 0x203c26f87ac8427)) (q (w 0x156c11786350406 0x1d72101c519166a 0x8ce08d840d0e4a 0x8de27f847b09f9) (w 0xc12131c2d108e9 0xbf44684267975e 0x9ae0a186ba84d3 0x24ac04a866b05a9)))) (q (q (q (w 0x25624f890513a6 0x2232137c8410d69 0x2684055427d884a 0x25fc1a6804108a6) (w 0x52c20583bf0822 0xa5e2ca81388157 0xa340b582430fb9 0x6e444642a58882)) (q (w 0x6c60d8888c8373 0x2262fc80890905 0x238a153c2cb044d 0x237c44d885d0e62) (w 0x21740d3886a8553 0x69e094846308c2 0x30a155c61b1119 0xf0c4c9832b1cd6))) (q (q (w 0x31ec44640c3877e 0xad609488e8855f 0x2d92161c5f517ed 0x1c8401c872d0456) (w 0xb2e11f8d608457 0x502166c2db1119 0x23fc27e41419256 0xb56288888c85a3)) (q (w 0x4fa16dc6170631 0x34a209fc5d71e4a 0xdc410142e18da2 0x279c1a08af50776) (w 0x2484397890b1086 0x1f0c3e4871b0f9e 0x127c17b857907b2 0xb8e190841f0766)))))) (q (q (q (q (q (w 0x652024c0490249 0x331c0d942c7858e 0x130409842f38c06 0xa3c16086208263) (w 0xb6616c888c85fb 0x2232169c2d31119 0x91c44642498492 0x7160e2888c848f)) (q (w 0x22320e0c1c11119 0x189444641af835e 0xc1e30f888c860b 0x2232030c0611119) (w 0x184c446405f80be 0xc9630a888c8627 0x223202dc05b1119 0x286c4464333944e))) (q (q (w 0xd3e558888c869b 0x22321aacb851119 0x2abc446435b8e6a 0xd864a0888c86bb) (w 0x22321b3cd4b1119 0x395c44643739b5a 0xe06792888c86ff 0x22321c4c5471119)) (q (w 0x4cc446438b9616 0xe36245888c8267 0x22321cac9e31119 0x273c4464399913a) (w 0xc46188888c873b 0x22321d0c9451119 0x221444642298452 0xeb646d888c8747)))) (q (q (q (w 0x22321d7c8791119 0x22c44643b59dee 0xede1de888c8117 0x223201fc03f1119) (w 0x286444640238046 0xf1e5e4888c877b 0x22321e5c40f1119 0x2c4444643cf97be)) (q (w 0xf4e2eb888c87a3 0x22321ebc9131119 0x3d444643db9812 0xf7e3eb888c81eb) (w 0x22321f0ca7b1119 0x15444643e5902e 0x1d603a888c80ab 0x22321f3cb3f1119))) (q (q (w 0xac44643f194ba 0x916122888c8057 0x22320a9c1531119 0xe9444643ff94de) (w 0x100643f888c874b 0x9a2041c21b0105 0x114446421b8436 0x84e109888c808b)) (q (w 0xfd209fc13f1119 0x9a60e680d10286 0x1aea201c1af1539 0xdd634c826b06ea) (w 0xef413881c11325 0x102616c80d1080b 0x6be0e081af1325 0xf6c4be81c10015))))) (q (q (q (q (w 0x39607282991862 0xf6e5958d0f1cb9 0x1e32202c40507f1 0x90c22a8a9f01b2) (w 0xd2418440d9851a 0x1a4417140e581ca 0xd262da8c3a85c7 0x2c40958a4b0429)) (q (w 0x1f425481ab0e0a 0x9642fe801b049e 0x293c1c3830b04c2 0x248441b87871212) (w 0x24ac15e8e531056 0xc2bb86a5105a 0xb9c1168e2a80fb 0x20dc484881d0ef6))) (q (q (w 0xc352882b1242 0x4ae0d185190aee 0x5141a084f1160d 0x3a5421083b313ce) (w 0x1fdc3e782f70642 0x66c16f87ff0ea6 0x8562c38d6a8357 0xf2a116c09f1729)) (q (w 0xae41ce42df8362 0xa7c24842e7856e 0x234414f81aa8617 0x106c45e439d8b0e) (w 0x103649488b28797 0x123c24f89e11165 0xc33d86db0762 0x96447e88430efa)))) (q (q (q (w 0xc841018bb4881f 0x3b8403388a9117a 0x80e14f86990c82 0xbdc45482190639) (w 0x19c436982031166 0x24843f8878f081e 0x1df43c288fd0f9e 0x66c001851904b2)) (q (w 0x15ec01b8253184a 0xa040c085fd0bd6 0x86637888e51a52 0x22f41cd84dd09e9) (w 0x2a5c3e082f707aa 0x23c40e89011166 0x1fc4130801b0406 0x211c3e789210f0e))) (q (q (w 0x15ec36d883d1092 0x30940cd8003053e 0x6042fe85eb04a6 0x239469486410502) (w 0x93c33c86730de2 0x381c435420384a2 0x123c24f84a71166 0x309417882190406)) (q (w 0x80e37888e504a6 0x24044ab81330cc5 0x93c12888b310d6 0x123c24f84a70926) (w 0x80c53187fd081e 0x60401b85eb0bfa 0x309469488e50502 0x94c2bd85190de2)))))))) (q (q (q (q (q (w 0xe7445441818336 0x60418583cb081a 0xa444d418191a2 0x29ca0c0c1e70302) (w 0x22a4027819d049a 0x2394459832f05c6 0xd5c612898507fa 0xa7c00385bf004a)) (q (w 0x190446886991102 0x249461241818302 0xa20cec29f0d7e 0x309435e4203800e) (w 0x169434a829f0406 0x6ac44041818302 0x6742b985bf0b4a 0x22a444d840d053e))) (q (q (w 0xc2c46882030796 0x226a0c0c181034a 0x72c07241ab81ca 0xa7c35e89b9184a) (w 0x6042d88699033a 0x1d9467f8e5c8303 0x2ad43c780dd0e8a 0xa3401a8415047a)) (q (w 0x5ac34c80071102 0x28403641cb8582 0x12ec70085ef1b96 0x23cc49587450fe2) (w 0x51c3c6878f0f26 0xb040e5889b1cfa 0x10741848ee11152 0x16c449e88e50d7a)))) (q (q (q (w 0x1a646e881a502d6 0x26a2036c18110ba 0x41c047898d01ba 0xc2401a8e5d042a) (w 0x39473e82ab02d6 0x1e2c490818110ba 0x37220e5c78f0e8a 0x9241c683730642)) (q (w 0x7242e781cb1102 0x2ec0d986db0db2 0x1fc4700886b0142 0x1e4c490892b045a) (w 0x22a4320878b0f1a 0x22f40fd85311dc2 0x6940b586bd083a 0x81442e8e7d1ba2))) (q (q (w 0x23940c083091846 0x1b4072889b1a52 0x51c34c85b1127a 0x217473e8dd1034a) (w 0x39444d8d290302 0x1a642d8893d00da 0x37440a381a48393 0x34a40c0885d1cfa)) (q (w 0x24f403680e51136 0x5220e5c6990b62 0x1ac032812f825e 0x19fc34183ed103e) (w 0x4ec19983af076e 0x2dcc4358881030a 0x1e34479822d1146 0x53469481c90396))))) (q (q (q (w 0xaac16f889b1cfa 0x694472806d01ca 0x16c46e886bd127a 0x1a640c0830910ba) (w 0x226c69480d480cb 0x246400383570002 0x3b84454885d055a 0x234434c81810612)) (q (w 0x41f3406b80ca 0x39444d88a311ca 0x220414680350d6a 0x1e3c479876500d6) (w 0x3b84454885d0f1a 0x234434c81810612 0xb9c0b3406b80ca 0x60442e828d0336))) (q (q (w 0xcd2036c27910d6 0x1b444d80e5047a 0x9e40b5844110d6 0xa3447281010d96) (w 0x194468885d006a 0x6041848ee11152 0x6941ba40d58d32 0x53617081468293)) (w 0x105407281679136 0x21740a4828d01aa 0xe4c06b0302 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1157562001754202185),(1,974901),(2,564567156693471053442960220256),(3,1482921),(4,63140865400601117188541637225087467576),(7,696345),(12,53839413121880952480991123080560771097),(13,11363505130768479723525),(14,141304224686133),(16,16980090924),(17,41875550172945381920245913221071937580),(18,11342651478),(19,4706083593994918255770734557307016),(20,136901345738905),(21,64382716246791293414449196),(23,693273020434064477219677478917),(25,12148080793),(27,37782769240621044768088109),(29,5792966745419567145029),(30,4612231007312372211737),(31,7231884866604426633260),(32,544758907139085341219582312599),(34,69218862391229365361573932),(35,9335174032859749351477),(36,7969822195093433688212),(37,465562774214884617573615669670541819306069),(40,118208037290131),(41,1697925787115954217),(42,71335294173744665636085804),(43,36573806496007915934654520),(44,206725098446889),(45,10537246764),(46,9334975842585475784852),(47,86321126219820),(48,112710479093804),(49,27179466782),(50,136905372770488),(51,7933059319581075488871),(52,616564564105306909766318727208),(53,1788105540394426552),(54,42041906585665858469619243836980404232),(57,205550158025351989621433284755578574913604),(58,1139536614101786668),(62,37783396438949290135953444),(63,1139531116745236676),(64,1441181020836929568),(65,344407132190557748141435922564975568461849),(66,72846488526425624830746756),(67,1787984580960362514),(68,309521886228059706292514955300),(69,1139536613497610284),(70,465525886210972108179842804402898732654617),(73,75565981266202486929530982),(74,69288544848915680617545256597677482009),(76,75264709100536357371420820),(78,8043748807168727236705),(80,106390084249003342296588320),(82,9335174008116509614133),(83,299617156545419860722665988132),(85,42041825374315547384814062168846827616),(87,983017481616919004014505697298),(88,25388696716618210033680388),(90,60452526669359937777098805),(91,72846340826363997103267936),(92,34155954888309351930830893),(93,119697676230352541602906172),(97,8449568168491437334660),(99,3911142141423495249950),(101,3173060679601785856018),(102,1715924788369096729),(106,11807037735984828481577),(107,59156893052108737706391653047033307172),(108,2535581007550061107715562614849561),(109,8892375604546977947801),(114,16711589932),(117,6896281737547621393248951015292948),(120,12148088957),(122,1062975417483051052),(126,633901773896568221343680995369),(127,1217083241523095607623700879409160),(128,75263491142487951968641065),(132,1031444725486919776),(133,13134550210374026240036),(134,125905424031846),(135,1139539913710674077),(136,162185079373900),(137,1441220603993759785),(138,75566313325610212210745440),(139,77380587593271601911300137),(140,1031441426146467993),(141,7261830582517546880698291272876066),(142,2535600813079532363257276365340697),(143,29140413947945),(144,465525886129820184426455963180520165285892),(145,990910129817288800),(147,9224403478279781425254),(148,119311307448416),(149,2454448891744218414105552912539685),(150,563016480653221917),(151,66499000473371151367823500),(152,1139531114865729684),(153,10940031020),(155,36574359983883674989273129),(156,13872496543862660800585),(157,70126147105793891342983314),(158,812148209537253565572877721670),(159,544757999522252813377205411884),(160,8458527413570047458399929239937053),(161,136903762026592),(162,136903761535072),(163,1441205211099496473),(164,136905372401760),(165,139103053717600),(166,11806479210457606823961),(167,9335178521064938643500),(169,1153060607123488812),(170,99135939067030405934293000),(174,60755311598650549368684640),(176,106389051208818866430140441),(179,11806726923833026478105),(183,88521223381088),(184,10805813344),(185,10805780576),(187,1139527813981954144),(189,1032469801304868081667202785300),(190,1783494180170711116),(191,72846451646457070977613926),(192,16712081561),(193,119311307055200),(195,32039854976019254292553746),(197,13134568226422339739683),(199,121510329843740),(202,113945870567536184537817133),(204,9335160508315697037414),(206,140754200363161),(210,141303956250720),(211,977398230617915445),(212,968362990863851652),(213,16710533164),(215,959382731254702124),(216,125905155678252),(217,217711691915340),(218,309521583959895979665381589045),(219,139103053258848),(220,125905424130092),(221,562166078538220519483807506355934351048726),(222,7221300426538369927574301683654701),(224,99516876365868),(225,1139543212245614645),(226,125905155432492),(227,1693419987928932408),(228,1788065957438488617),(230,121510330343520),(231,1441237651054592025),(234,299617156619224849215849431076),(235,990910129816895584),(236,309521584181328974940564062264),(238,3813767749369129550716645575538957190238494793),(239,1157564209098924085),(240,11342766182),(241,1062975420436652134),(242,1157564209167015989),(244,107598382910851808959569965),(245,139103053652064),(246,4464643543924082147353),(247,9187541524128263217353),(248,732894659248524234065264844838),(249,9335083942722307268765),(250,1153060608600219836),(256,544983936980459545),(259,37480832969676654895570988),(260,72846340952474135471661152),(261,5497674726698989822002),(262,141302211256416),(263,309521582963605150555464638489),(265,1139536610342993964),(267,132505178546272),(269,13135162769748175675437),(272,139103926198429),(273,1693422187488550937),(274,14027399264),(275,126035128849273409461657641),(276,8892362071206161063980),(277,35810090778721415889126265341039179712273565548548),(280,119310501748832),(281,267917366215656006098630006159504758719096885375860740),(282,111225344837137533896089645),(283,12986944727089064575008),(284,13577312601638340780073),(285,77380144776888824685133920),(290,344403642764254628686905605973245791305772),(291,11879653420),(293,1153058410315022516),(298,4612231007312372015129),(299,139103052759068),(302,3164365420056184072998460666347580),(303,20771479613851007510316186828466847764),(305,9445872513898264305760),(307,32040223973972566092587012),(308,9187437930888855527520),(309,9445854497300731592800),(310,32039855012065095822385156),(311,309516143387771241877503025160),(313,119311441764448),(315,89464680070537568997154854),(316,16980517021),(317,1121517267924459716),(318,9187564042124789055532),(323,8449572665491981541512),(330,8449626716386238996643),(331,13872496543863264780361),(336,1441218407722033181),(337,127243907135467845337849897),(338,34155733486834875757830169),(339,126035128849273408454991901),(340,9150666023436754362413),(341,132507057823788),(342,1121528809709043769),(343,9335178527112722612268),(344,309521583996807468466944901145),(345,9187550529676975063142),(346,8449599694789079015520),(353,111225344837136434384445481),(355,13909408028263425941549),(357,111225344864159682825396265),(358,139100905971756),(359,13872496541113680044057),(360,871615572245188707933000826910),(361,12684861484),(362,8449590678240888119340),(364,103915996815404),(365,77380587633869977577758816),(367,1121528813735665708),(368,8389107765),(370,8892299034559366611040),(373,13134969048988400787507),(374,206716575621161),(377,6247291680113026431233113192546308),(380,9445723876418527166497),(382,4612231009513542885417),(383,109959283810407),(385,1245269),(386,139104127590444),(387,139104396091436),(388,1736856),(392,8449514095606007636012),(393,130307900350508),(394,139103053766752),(396,9445872513899808071776),(397,254446340282413411963176059080693267080762254111842322),(398,1441237649175543861),(402,139104127639596),(403,6653437518339196809129379049799688),(404,118210990497894),(406,13423403111),(407,14362927207),(411,8892362086054467543136),(412,11806353087127515144221),(414,108203214796076295335501894),(415,1950120765085360169),(420,1085496718181867684),(421,1153058408234655913),(422,1139510222467006508),(423,1139539909347999788),(424,84120760672352),(426,8117414155484080013356),(428,92919000989782),(429,1062946280089821228),(430,92919672545324),(432,8892375604547783254060),(433,222658218901580),(435,125905155538988),(436,9445723876418527690848),(442,140754199969888),(444,7221280614359363798183568682098724),(447,959366237439369260),(448,959366237372260396),(450,2535600815799283411502611927859253),(451,4464598511229094789156),(452,130307497607212),(453,1031427680908771372),(455,8191345279406278180960),(458,1153060607123234860),(460,720662261975375916),(463,93093302455990407146053652),(464,9187564042126802321452),(465,1139548158436810796),(466,1153060608197173292),(467,141303889133665),(468,9150562459340244189281),(469,9150562459341049888865),(470,1085493415284809772),(474,1031441424804192300),(476,103367511427536988922372166),(477,1711436585059000412),(478,846776246687924268),(482,309521583996807486059332313124),(483,828755251108577324),(484,14020088508101261893661),(487,139104060407852),(488,76472122102469014192365612),(489,66498779238544706290884652),(491,1085493416425209900),(493,2292152473388247449674723707002900),(494,881488873583094175945127141412),(495,9335178530960543293484),(496,117110136152108),(497,732897075956465326355307069465),(498,69218862247107579478057004),(504,8117549263472565575724),(511,8707894651364685422636),(512,9335178522163913654316),(513,887308643468460076),(514,66498779274588898083373100),(515,119997251354106832988872722),(516,959382731254636588),(517,1139548708729856096),(521,8449437541010284519526),(522,11806479210456868528153),(533,84628386370166254490329113),(539,65139311478969251879728877127806287904),(541,8449599696438547423365),(552,309517654655852327595556642852),(554,11806425167262346715161),(557,299615645388104792445418905645),(558,11806425167261876953117),(559,37783396506504933813911597),(563,13909331477518141374532),(564,299612018020282584204778577940),(565,1967574488935790530401647559155737),(568,299615645646431282466163982381),(569,8377244288421856478649538069545033),(572,4464621012730530529305),(574,11363649243757330931732),(577,93091900048575593386975268),(579,72846229785555504126926901),(582,693282995252812038763859615764),(590,990879889489035308),(596,517280375533227853162701345636634838974468),(599,14020088508100255383581),(600,32040076413534074370097180),(602,9187541524128665870537),(605,11363464596172608577555),(607,9187509974188436955232),(609,1153058409375506528),(610,1736729),(620,299617156988101168500916461600),(629,37782510801554228887396377),(655,132507057823962),(656,1387137825644060713),(657,15369789542),(673,1153060608197230636),(679,626466878999115643682066563235),(680,1391674411291418665),(684,616568495291184184576745218151),(688,1157564209166491766),(692,9335083942723179487385),(694,9076843043636752203878),(718,132506789388390),(721,128108473950310),(738,13577312600539970215981),(759,1711436585058664493),(763,14020088508101597700156),(770,33853944816854227697106988),(795,1328622920084013102),(803,139105067024588),(811,10469482549),(814,9335137994716479037604),(821,1711436585126076507),(822,127556637712486),(834,1130529415317094613),(843,9187446939737579135126),(846,2023526),(856,8892393618949313044681),(858,89464237222579010401542152),(878,37783396371370556512419860),(887,11806461196059365777433),(896,30224768984008544149979140),(898,216056316706820),(901,1254513718196753809412),(902,220459195646028),(904,224852409729028),(908,3481897),(910,3547417),(919,3481929),(923,3481969),(925,3252501),(927,3252503),(930,3449113),(933,117110136283164),(934,11806461196058359046173),(937,3514697),(938,36573252940546272940761107),(941,1139531116745236628),(946,3449129),(947,1139539913710534820),(949,3547433),(950,3186987),(952,3416365),(953,3481901),(959,119997251061348118198296605),(960,111225344855152483302449200),(963,3547445),(971,3219781),(974,3252549),(976,3252551),(980,3449161),(986,217710416576588),(987,1950120764816924717),(999,3383639),(1006,2292152473388800928568575630114848),(1011,141304157569121),(1016,3514721),(1020,106389641527147773028802592),(1021,3449189),(1027,16643973223),(1028,3911115109377618812958),(1033,7221300424120186246951716562313261),(1034,36573843236356631646584852),(1038,218256615301124),(1043,7969952807728964640901),(1044,109961364316249),(1047,309521584181306454744544804920),(1053,812120101274010199155186147398),(1055,8117414158233127518340),(1065,1153058409174204518),(1067,62645062224691685086989914163395198996),(1068,1117001565749321801),(1076,217706389577757),(1078,732897075956465328004574511129),(1080,1031441426146426982),(1082,1062975419899781222),(1089,1121522215793655910),(1092,573076383388142291436861485813310595211272),(1099,89464237222579010401542169),(1103,11363577186163292930077),(1104,17784225822),(1105,14648101971933647937561),(1107,107599010140684363212816420),(1109,1139531112986681484),(1114,238715522013986836),(1115,1153058406153920614),(1116,9335025395927688126617),(1119,36573474427592991599804472),(1124,93089354384378223936118804),(1125,1107986674544222355),(1126,37178933551661625973080100),(1127,25390430926758660729356297),(1129,1085497267937640550),(1130,16576872550),(1131,25691629174821564790792213),(1139,1441214006924058669),(1141,106389051204313617468227613),(1145,3416373),(1146,117108525703315),(1150,3449141),(1152,3911115109376611991556),(1154,3416405),(1155,139103926198485),(1156,3547457),(1157,3481957),(1158,140754468700317),(1160,257509664124904848196626546696),(1163,136901815607444),(1164,9445854497302610641065),(1166,1873563972419649592),(1167,72846488526425624830746772),(1168,3383655),(1172,140754200207513),(1173,3416445),(1176,2924865),(1181,89070979195029),(1183,137454323122278),(1185,140754199847014),(1187,544997683224715296),(1189,136903694557286),(1191,93089501971846011145265193),(1192,106390084249006641569333277),(1202,7969822190145161576581),(1205,9187478430294515327049),(1206,117110136389781),(1207,125906229436562),(1208,11806425146920106434585),(1209,3449209),(1211,1441205210294067225),(1215,9076770979996407218326),(1216,9076626838966385164391),(1217,125907370319974),(1223,1153058409979510886),(1224,122060287959187),(1225,117112149655684),(1228,9076761955751567753362),(1233,1044961020786016419),(1234,9076883580983482826854),(1235,140754200232117),(1236,959353042360238227),(1238,881506399428733672723329753133),(1240,13872496543861519851576),(1241,8892123369981422403686),(1244,9187586560123261616281),(1253,959359640101134483),(1254,990912329042010260),(1257,3416421),(1259,9335174026812234309833),(1261,1950089428534165549),(1262,1139548160517644445),(1263,1711436583985127484),(1264,299484376366985252406441711015806212939812),(1266,13134626772667739963428),(1267,12618036868861838139465),(1272,137453047668838),(1274,1126035162142490787),(1275,9335110973117842399401),(1279,9335038906726033367188),(1283,7933059333877948137574),(1284,299615645498785248639728197657),(1288,1153058409979617496),(1290,18135953568272864036257812),(1296,1139528917520195737),(1302,13872496543862190956600),(1303,8117540287063797285010),(1304,36573252940546272940933140),(1306,9445854497302610878665),(1307,12544240881519320178708),(1312,13872496543862190940216),(1313,9076761955751769170072),(1319,37783396438949290135953453),(1320,99139628415845147576139784),(1321,8117526774614708166803),(1327,8892393618948440531046),(1330,13872978430670982946872),(1331,309521583996807475064216133657),(1333,8449581673792694198425),(1336,11806479219252693016601),(1338,1391681012522385468),(1340,141303955292256),(1343,1085496718383685828),(1344,9297667975436602613801),(1349,8560320698775009304709),(1350,972878684850667668),(1351,1053968221517553861),(1352,11806461175717393932320),(1354,1139531116543770772),(1356,309521886523464343041457225784),(1357,93090424327065744601022489),(1363,13872496536163998695449),(1366,1153058410315055257),(1372,3514649),(1376,1441184869865873449),(1378,13872496535615048327224),(1385,16711622696),(1389,693275741144415467583658205204),(1395,139100905775148),(1396,102767107337414175651274781),(1409,141304224751712),(1415,299612925157436706940099362845),(1419,299609298047922958926921244701),(1421,959355791609077892),(1422,299612924825269210624536494116),(1424,36574175475930881474142233),(1433,1121524411662311533),(1440,14020088508100792393788),(1441,11363464594522200285204),(1447,9187383881097264046233),(1448,267426484283635823224025587732),(1454,4464643538976279822368),(1455,990910129817329812),(1456,9335025395928627650713),(1458,732894659137843769623208861704),(1466,116551789551637),(1467,11363446580124294914068),(1473,213857293451268),(1475,103367511445551387431854150),(1476,309521583221985670576189382676),(1477,72846230213461798211363014),(1480,4783844718827385991529109553223353022906834964),(1481,103367511405016791560798230),(1485,13872496543863264444457),(1491,29140078370836),(1504,11363577188362517651475),(1510,544988886930464797),(1514,125906766340259),(1523,238717170945859609),(1528,70126147164364328548991108),(1530,299614134304675812642107269161),(1533,309520676712101926535529283644),(1536,4464566983829928452137),(1539,114859316620744659197927469),(1543,93090424327065744601137177),(1554,136903761756313),(1562,8449599696438547390597),(1570,107598382910851810972770345),(1572,4132548103554900525128),(1574,2109620692289638907222691686940680),(1576,8117540287063797285021),(1577,8117540287063797440674),(1586,117110136406173),(1594,1955557556338580234265),(1606,141304224686176),(1607,141304223629408),(1616,9335174032860353568969),(1624,732891939054749633958316810245),(1634,13872496543862459392073),(1636,7220795340956863731536012347850756),(1638,13134568228071808999492),(1639,89464606297072073175277604),(1640,13134563722822712401961),(1646,13872496534515737886761),(1647,6896281737849742154170767683862548),(1648,11806353089327075295257),(1651,136901345706132),(1672,1873559571420086313),(1680,3911101602428839280644),(1684,16911933493),(1692,1121518367436087494),(1693,3023169),(1702,10920981438528873594905),(1706,3246865667546287382536),(1711,8560320691625230835845),(1714,111225344864155832655675433),(1752,812122821726079750339444654148),(1753,9187586561773334503608),(1754,1711436585461702716),(1755,9187586551327168594089),(1763,7969822190145161461781),(1765,693273021061321341265286209541),(1769,940942028867007175288410570820),(1772,140754200338601),(1773,7221300422609028972433430093930532),(1786,3911146645022921293870),(1790,119697676230361338300080188),(1791,1711436583984922653),(1792,1711436584387829820),(1793,9187586560124268249257),(1805,1693419987257458729),(1815,7221300421399992323735570958688292),(1825,25390246441303525124358148),(1826,2454463747326441660207795185958948),(1829,118211795796121),(1830,7859218300090709074056),(1833,1711436585059000380),(1834,11363649242107258019859),(1837,299612924972964776347271864349),(1838,693275741144415467583859531796),(1839,1441214007192494121),(1842,139104060407996),(1845,125905424130194),(1854,12080062489),(1858,35893476559417857741561012497716887612),(1861,12080840761),(1863,128657693253789),(1871,119697676230361337964535868),(1876,8449581680390569533588),(1887,1126020859833065525),(1894,140754200363224),(1895,1062977070777917636),(1904,9187586566721136828600),(1907,14020088501504527933500),(1926,126035128795207673676472340),(1929,1153060609606656188),(1933,1031445275377049801),(1944,1121531561441304745),(1948,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1798905 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246400381670001 0x1ac0e48881055a 0x21740a4806511a2 0x6041848ee11152) (w 0x3b9c0d9406b8d32 0x1e3449581679d3e 0x444d82e1029a 0x22041568919000e)) (q (w 0xc2477088a910ba 0x19446886990302 0x59a0a6c06b0292 0x6aa066c28d019a) (w 0x1b440668d290582 0x226c35a80e4819b 0x1b2c3c7806d0eca 0xd406688e501aa))) (q (q (w 0x1104035814d051a 0x22a403288d10292 0xc2434c885d1dc2 0x60442e40658302) (w 0xc240a18a1080d7 0x9ba036c1a50302 0x220451a88a9006a 0x60434c88d10612)) (q (w 0x1ac0d2806504fe 0x130c18440cd80da 0x3560d281810b7e 0x50c4c740cd819a) (w 0x3341848149834a 0x28d445440cd8302 0xc2434c88810202 0x60403680cd11a2)))) (q (q (q (w 0x3fa066c0d5034a 0x7344358165013e 0xefc4bf89e101ba 0x536099800a81ff) (w 0xfec0d5c0cf017a 0x313443582f1039a 0x22f421783211aaa 0xd408082bd01fe)) (q (w 0x66c28c832d1152 0x50c0a48a350af6 0x1b434c888111a2 0x19413f81810612) (w 0x226c06a806b034a 0x59a035c0cd01ca 0x1b6479892b080e 0x51a066c8f31caa))) (q (q (w 0x226c69480cd0f1a 0x9fc14e82991102 0x1b2066c8e510ba 0x192036c8f30976) (w 0x1ac13c8181019a 0x19413f8146819b 0x34a4035818110ba 0x26a206ac2791136)) (q (w 0x9d4130800b011e 0xb7c1d68185038a 0x60406688d10612 0x34a406a878d11e6) (w 0x19413f82791136 0x17bc3398dfc819b 0x217445180cd0a42 0x226c694806b0302))))) (q (q (q (q (w 0x24ac479827911ca 0x19456980d50f1a 0x192066c0650532 0x5ac45a40d58532) (w 0x35444d809f00d6 0x334435818110ba 0x328427588e481ff 0x1ac34c830904fe)) (q (w 0x21ac42e889b0576 0x60403280d5019a 0x112c07784168203 0x161c1a18321117a) (w 0xc5c0058687065a 0x9f41d088d305e2 0x1cbc46882ab05be 0x11ac3a381850336))) (q (q (w 0x22a4220842b006a 0x226c15d80ff0202 0x5ac184869901aa 0x21ac035818110ba) (w 0x1960328ad3019a 0x19cc49585370db1 0x1a9440a882d023a 0x824468857700fa)) (q (w 0xa2c00188810b82 0x22cc21888bd05ca 0x23940798829087a 0x1944718443003a) (w 0x66c15a88d080d7 0x1e1c7868261091e 0x1ac1118837105a 0x3cc41484430516)))) (q (q (q (w 0x22cc21888bd077e 0x239403288e3087a 0x4cc41f406b803a 0x293c1fd830f05a6) (w 0x3aa443588d1039a 0x2394035808f013e 0xb9420e828b003a 0xefc07988290886)) (q (w 0x10f44598431117a 0x8ea035c06511c6 0x27c43581cd02e2 0x110c21e88b300d6) (w 0x3cc03288e31052 0x1e1c095826080d7 0x19043528815106e 0x19447185770006))) (q (q (w 0x22f417288d10516 0x110c21e88b30862 0x3cc03288e31052 0x22cc19b806b00fb) (w 0x10c421e8829117a 0x19447180f30886 0xcbc30c887480d7 0x4241048a7f06d6)) (q (w 0x85c2d9830d1716 0x274c06b40cd8252 0xa2c0018b5c81ab 0x1ae035806511c6) (w 0xb8447282790cad 0xb04548406b80d6 0x141b283f081ff 0xdfc20484050806)))))) (q (q (q (q (q (w 0x242407f83b505b2 0x3444728223106e 0x1c44081cd04f2 0x226c262806511c6) (w 0x20dc48481cf00d6 0x98a080c2930446 0x1314646811d8d96 0x3fa095c06b1136)) (q (w 0x239207fc8371212 0x194471812b0202 0x1ac44d80071102 0x6419883a88203) (w 0xfe41fd879d077e 0x123c25182f10f6a 0x33442a0866b01a2 0x24ac43586d71166))) (q (q (w 0x233404a871d13a6 0x88c41b882d054e 0x1644221829301e6 0x1c440819711c6) (w 0x22041498896812b 0xdb427f412b800e 0x48426e826d094a 0x404221809d117a)) (q (w 0x3c459827910d6 0x526454806511c6 0x5241e086c907b9 0x1dac3f8802f0256) (w 0x20dc41a87cf0e3a 0x19a433a86a91056 0x334462285410316 0xa4c5fa81970b22)))) (q (q (q (w 0x22cc13c886b0886 0x40404a88e5001e 0x1c440806511c6 0x247204ac06b1136) (w 0x110c149809513a6 0x1c44085910202 0x194471806b1136 0x110c14986aa812b)) (q (w 0x52600388810b22 0x22f41788a950139 0x19a4346868f0a7a 0x27417881d482cf) (w 0xefc224875b07ee 0x125426e8436813b 0x6600c826d0f2e 0x60607080910205))) (q (q (w 0x19d428e84dd0241 0x644f2853d1992 0x59c04e88bd0302 0x20d43e789d30fe2) (w 0x16440a4882b105a 0xbc00788b3032e 0x1c44082930886 0x1f3c09040199152)) (q (w 0x240441581d509ba 0x60469086a91c86 0x241a04ec4430d1e 0x1a7c1f986890a5a) (w 0x281c40381d505e2 0x27445e83bf0892 0x40c00580dd02ea 0x23c06986cb017e))))) (q (q (q (q (w 0x65c2c888a90032 0x3c45985ed0c02 0x404221802f0c82 0x17fc472827910d6) (w 0x1c4408293012a 0x194471806b1136 0x1c6441981488033 0x1ac44d80190256)) (q (w 0x6603288e30202 0x6455c88350291 0x238c080806b1136 0x78c454401980ca) (w 0x8f458785850b36 0x185c43588b3057e 0x22041498279001e 0x238c0808443000e))) (q (q (w 0x226c00c88d100ca 0x2440c3401980d6 0x239407f8222812b 0x226c00388810032) (w 0x6603288e300d6 0x39745c884491151 0x32c083409d877e 0x1124454803510da)) (q (w 0x6140e0800b1322 0x23c048834d04e2 0x136c45e869f013a 0x1fc40b084f911d6) (w 0x1aac41b88350ed6 0x125403a88d10b22 0xb34007886b1166 0x1c440829304f2)))) (q (q (q (w 0x404221806b1136 0x32e00c806511c6 0x954005805110d5 0x23c1de82710382) (w 0x20d42218293013a 0x1c44088e30446 0x22f4262869f056e 0x1fc470084f909ba)) (q (w 0x124c41688351256 0x220406588e50446 0x110c035889b000e 0x6403288e30202) (w 0x1d466e88d080a3 0xbb4472800f1166 0x27600388810526 0x40c62480df05a1))) (q (q (w 0x240404881811cba 0x234401785910316 0x181c13c807510d6 0x1c440829311ca) (w 0x20d43f8882d13a6 0xd8c406870d0fc6 0x27441b871d00a2 0x226c08084430032)) (q (w 0x190403288e300d6 0xb440ab84fc805f 0x1f8c72e81031892 0x312427f40918e1a) (w 0x19044548b5f091e 0x55c27240cb917a 0xbec4f2832681bf 0x37c4a880b3002e))))))) (q (q (q (q (q (q (w 0x32c01a810700f6 0x274c1498091011e 0x20d43f88753105a 0x1f8c3da873b0f42) (w 0x20dc38e80510e1a 0x4042218019013a 0x1644459802f0c82 0x1ac44d80071102)) (q (w 0x332200bc06511c6 0x9c40c288091962 0x1c44080e101c6 0x41c01a8c4880f7) (w 0x34420282f100f6 0x13e4435848f05b2 0x1c44084fd12a2 0x2204404897680f7))) (q (q (w 0x5c03d84e1000e 0x274c3b589090b22 0x144459802f105a 0x20dc38e88350fe2) (w 0x4042218019013a 0x226c00388810526 0x1904035806511c6 0x1ee05f838a802f)) (q (w 0x22a2048c0d30715 0xd8404785b31cba 0x1ec048800b077a 0x1c7400388810526) (w 0x404221809d106e 0x1ac44d806511c6 0x129c435407b8032 0x1ec15b82d90dbe)))) (q (q (q (w 0xbc00b88d10c0a 0x1c74028882d1256 0x110c00c809d106e 0x238c035889b0202) (w 0x3c459864100ca 0xadc16c825c802f 0xf5c03d88070b0a 0x1ac44d80071102)) (q (w 0x238c00c81010886 0x1d2c202402f80ca 0xbc424784a7056e 0x17ac66683bb1ca6) (w 0x1b0c01788d10b22 0x24ac4e980071102 0x110c00c809d105a 0x22cc03288e30202))) (q (q (w 0xbe035889b001e 0xb3418389071cc9 0xbc47240518b96 0x6400788b300a2) (w 0x374a017c06b1136 0x22cc03d88d10b22 0x1b5c15b867107b2 0x13fc1b8836d0dbe)) (q (w 0x241400388810946 0x1fc4416892b13a6 0x110c00c809d106a 0x238c035889b0202) (w 0x146017801700ca 0x1bb400583e913e1 0x9c436580d3017e 0x14e42a08519030a))))) (q (q (q (q (w 0x164427f820706da 0x22cc252807b11a2 0xb34007830710d6 0xd7c02888e504f2) (w 0x274c3f8802f002e 0x6404e882d106a 0x1c44081010886 0x238c320806b1136)) (q (w 0x594435401780ca 0xbe00b82790033 0x3c0b2818f1165 0x4ba035c01700a3) (w 0xbc4528407b817a 0x246139812306d2 0x241a180f70375 0xcac4c185830642))) (q (q (w 0xb840af88a9117a 0x1d4c416892b1056 0x226c00186a7106a 0x3cc414829101e2) (w 0x2743678114813b 0x59443582f1151e 0x149c529800a8167 0xd2405985530d0e)) (q (w 0x239403288e30c82 0x357c066806b005e 0x594435800f1166 0x272059c5b5002e) (w 0x23c13983f905e2 0x6b45a1899318a2 0x20dc3c380b3030a 0x226c00182e10d4e)))) (q (q (q (w 0x190407885b51abe 0x20a4035802f11ca 0x3cc00788b3019a 0x21ac03288e30522) (w 0x16a04ec01702ca 0x74403d81f7047a 0x26942b6800b151e 0x1674291869d0cda)) (q (w 0x166c0eb88bd0642 0x19447180cd1152 0x226a03dc31f062e 0xfac0688c51073e) (w 0xd0c03d808f07de 0x334454859b05e2 0x2a03dc06511c6 0x34405e889b073e))) (q (q (w 0xb52059c08f019e 0x2f614881130362 0x15541ff818507c5 0xf0c05e800b0a3e) (w 0x2cc1fc86870782 0x1e1c3b5875300f6 0xd441b88351212 0x21ac04e88810446)) (q (w 0x5c0ac829102ca 0x22a4035802f11ca 0x3c45980cd1052 0x1ae079806511c6) (w 0x4cc16983d31635 0x1e1c4958c07093a 0x22cc1458837105a 0x1f203dc86b001e)))))) (q (q (q (q (q (w 0x14403d86a701f6 0xc14582e102ca 0x19447180f11136 0xbc472801702b2) (w 0x100a03ec06b11a2 0x10140d78061000a 0xbf416c813f02a2 0x226c0eb88bd0862)) (q (w 0x22cc435807b0166 0x564007816500a2 0x20dc3c3829311a2 0x1ac03e88810446) (w 0x238c01788e5002e 0x1600b816b00ca 0x36200bc2c1044d 0xbe16085f1032e))) (q (q (w 0xd4028c8f301a9 0x90c22a89110f1a 0x66c2c6816b001e 0x1ee0ab80c680d7) (w 0x1f614281950d4d 0x241441587cf0095 0x93c58e404b905a 0x2bc3da409d8312)) (q (w 0x2f044ef8b411b6a 0xf1408588ce815f 0x17c4328818b114e 0x3e405840bd8b2e) (w 0x2040fc801104a2 0x460c98b770a42 0x1a7c0eb89f512d9 0x20ea040c685077e)))) (q (q (q (w 0x2fe1dc84b106de 0x1a342be824108bd 0xe5c21f8346818f 0x62c31b81da8197) (w 0x274c13b8ccf19a2 0x65c41b882d0ed6 0xd4442e40cd8bea 0x1aac3528435087a)) (q (w 0xe1c40d864d019a 0x17d40cb85910546 0xefc0cc40cf847e 0x1b2c44d88bd0126) (w 0x16420e80030d1e 0x193406686ab0d4a 0xe1c459881b0d3a 0x17d411f80cf0546))) (q (q (w 0x52a049c1970b22 0x20dc07e89090e9a 0xc00e86a50d96 0x9e443580331136) (w 0x1442e859103ce 0xbb400b882c819b 0x3362c880cd11ca 0x17543cc876d0421)) (q (w 0x874180822f02f2 0xde42a082770596 0x16342fa85c51962 0x1dc415f800f032e) (w 0x1e3c3b2878d13a6 0xa3419c87910e6e 0x9944d140cf847e 0x2641868db312da))))) (q (q (q (q (w 0x17a404a40d38b6e 0x2b6c6a68237094a 0xe5c15284410f02 0x234406988a90b32) (w 0x1d9439b87f1019e 0x1e3c3c887930e8a 0x8fc34c82bf0672 0x238c03288df01ca)) (q (w 0x220414680f30612 0x7ca04ac16b000e 0x34ec3c040cf85ba 0x33c47285f9082a) (w 0x1a6404c88a90b32 0x220403288df047e 0x26606880e5000e 0xbc47282dd122d))) (q (q (w 0x21ac068809911a2 0x1c4408309012a 0x238c03288df01ca 0x2c0c08e402f81e6) (w 0x5c1608d10812b 0xc24146809511ca 0x1634072802f01e6 0x19446f80071102)) (q (w 0x25bc673401791c6 0x25606882690786 0x10bc24780811179 0x1e3c49588890792) (w 0x269c53c89710f1a 0x22a42cc80350532 0x19446f823f0d32 0x50c0038881051a)))) (q (q (q (w 0x25443580e5057e 0x5c468830901a6 0x238c34c80f3005e 0x5c014885c802f) (w 0xca00bc00711c6 0x14642334029800e 0x314c17889f11c36 0xc941b583c100fe)) (q (w 0x102c37684010bc6 0x54c1d381290296 0xa3c2c886a1059a 0x217400280071102) (w 0x7e2017c0170052 0x2c0c28079017a 0x21ac1c08c6507c2 0x1dac4e9873714e2))) (q (q (w 0x20dc41688331212 0x164401788e500b2 0x220412183cd051e 0x217400288df000e) (w 0x237c04980170052 0xa3c014885d000a 0xbe0038881002e 0x3c01ac03310b9)) (q (w 0x1c468802f1166 0x614632886a805f 0x237c459847914e2 0xbc4548005001e) (w 0x220417688371212 0xd400b88e5000e 0x642464035800e 0x1c74138808f01a2)))))))) (q (q (q (q (q (q (q (w 0x6140cb8837059a 0x237c4598479154e 0x21744148005001e 0x23442c8828f0052) (w 0x22a400b80071102 0xdaa00cc035005e 0x188c30888290212 0x2c840b283191412)) (q (w 0x3c45980cf10d6 0x165c00c86cb074a 0x220442e800511be 0x22f2017c017000e) (w 0x282441484311e36 0x52c067886b02ca 0xe9c00788b300ea 0x237c2cb80190d42))) (q (q (w 0x1c440885d000a 0xbe014802f002e 0x3c45980530769 0x2394176801910ba) (w 0x5c0038881005e 0x237a00cc02910d6 0xcc42e800514e2 0xbb441b89090032)) (q (w 0x220400b802f11ca 0x21a41744007800e 0x20dc48487870efe 0x226c14482c905da) (w 0x24241448ac1000e 0x226c16482ed106e 0x10d458b4017800e 0xa2400181368033)))) (q (q (q (w 0x226c15d80071136 0x297c4594029800e 0x23444548a410c2e 0x386c2c8859b022e) (w 0x7414480030d4a 0x22ca017c0071136 0x22a430b8a5f179a 0x16442cd811711a2)) (q (w 0x1c44d801d0b0a 0xd62ce817e8067 0x138400a870b0375 0xe4c27a83450682) (w 0x22f41908b870f6a 0x27401a832d1c96 0x1ac4454843f0eaa 0x22cc48385cb0a4a))) (q (q (w 0x21740f380030032 0x1d4c41587cf000a 0x123c01988350fe2 0x1ba415b877f0386) (w 0xa2430b801d0d96 0x20dc3c380071136 0x239401488df005e 0x61432e4015802e)) (q (w 0x10e429282611152 0x22cc1b580ad162e 0x540a581eb062a 0x185c374848f056e) (w 0x7436582890386 0x20dc3c380071136 0x239401488df005e 0x3345ba4015802e))))) (q (q (q (q (w 0x66c15b802104c2 0x1e1c003889b0512 0x5c472802f106e 0x22cc06681528033) (w 0x23440cd8019113e 0xbc41b8787002a 0x239401488df003a 0x1c44d8289002e)) (q (w 0x35c498845c802b 0x54c15d800114f2 0x19446f858d0da2 0xf34003889b0336) (w 0x2d940008038802f 0x21743b5871f1252 0x27c12788011706 0x253c40980970152))) (q (q (w 0x5c11f82c51192 0x19446f858d0da2 0x22a200bc0071136 0x18b419d85170566) (w 0xb2c5b2853b03a2 0x7c410d81e90586 0x237c2c6823f0bea 0x226c468819b00ca)) (q (w 0x117453c4019800e 0x1cdc3c7801902a6 0x1e0c47e87191216 0x237c003889b002e) (w 0xa0446886d100ca 0x226a00bc0071136 0x92a00cc0070502 0x764718699000e)))) (q (q (q (w 0xaec12181691429 0x2b400c801d14f2 0x23440cd80171166 0x19446f80071136) (w 0x22a200bc6d111c6 0x1e344dc817b0866 0xc2422e84a1053e 0x1a6453c82bb0502)) (q (w 0x1b44471806511be 0x1c44d88b3015a 0x760b488b48033 0x150c0fa836b062a) (w 0x2b400c8f130dd6 0x1b2c003889b1166 0x7d44834029802e 0x25aa017c6cb0dd6))) (q (q (w 0x109c26d88bd01da 0xe5c3fc885d09f6 0x241c4eb88a90856 0x1e3c3a28169091e) (w 0x237c22e87930fe2 0xce003889b00ca 0x15841578c7510b9 0xbc53c81690066)) (q (w 0x1b4400b86cb0052 0x238c003889b0006 0xb244798140802f 0xa43c68e5e8053) (w 0x19446f80298502 0x5c47282c911c6 0x226a00bc0071136 0x19446f80070052)))))) (q (q (q (q (q (w 0x544718017056e 0x21742b980828053 0x1aec7668853060a 0x226c58183191252) (w 0x19446f8699000e 0xc140f740358d96 0x2b6c5bb80539152 0x1c44d8281013e)) (q (w 0x173400d826680eb 0x15641cb87810682 0x22f46b28321084e 0x220c4dc80671152) (w 0x1cdc03a885d053e 0x1e4447987450f52 0x129424a878d0f1e 0xc1e6803508ba))) (q (q (w 0x226c140869903ce 0x19446f8243000e 0xc2203ac531091e 0x1a6403a8019155a) (w 0x1d64718017056e 0x2174182819317cd 0x1d40f28c250dce 0x90c003889b0d96)) (q (w 0x123c471806511be 0x1174028878c80eb 0x2ab40008a790942 0x66c5f3885d184a) (w 0x1a6403a88d10b1a 0xa044728017056e 0x237c12180071136 0x35a028c8e300ca)))) (q (q (q (w 0x285447989d3015a 0x29e422e81690f1a 0x21746128aad0002 0x1a642c6819b17ce) (w 0x90c003889b0502 0x22f203ac06511be 0x5a403387dd084e 0x26e453c80191152)) (q (w 0xc14f8aad1106 0x226c14088e50d32 0x19446f8243000e 0xadc03a88d100a2) (w 0x14a00cc8e3002e 0xd400e803307b6 0x2174184809f02ca 0x239403288df0032))) (q (q (w 0x144003889b0502 0x5c15b807511a2 0x1f74454401991c6 0xc240b28143034e) (w 0x6420e8c2510ba 0x226c140824300a2 0x19446f8135000e 0xa400b82b711c6)) (q (w 0x1bc1c74015802a 0x60c0e689cd09da 0x6615c833e802f 0xa7c61285610d75) (w 0x20dc5cd88e30d32 0x237c14080030032 0x21ac003889b04f2 0x22a414f89b88033))))) (q (q (q (q (w 0x165c2cc88d511c6 0x5400c401d8b02 0xbc40398a8c8033 0x22e41d88321084e) (w 0x30945b08883006a 0x1c44d8003053e 0x22f4062827911be 0xa62b488a91442)) (q (w 0x212436c8673023d 0xae414085f913b6 0x1c44d88e5047a 0x166c48f88a88067) (w 0x234436c80110bc6 0x2cc6038673049e 0x1dac49588b30a42 0x20b416389090f0e))) (q (q (w 0x19447182ed106e 0x64472803311be 0x5443582b9047a 0x46003889b0502) (w 0x108c09981a91179 0x21445981b5090e 0x19447182810622 0x226c13c8d2911ca)) (q (w 0x6646f82ab000e 0x226c0da8439090d 0x237c03288e3000e 0x2c02f82288067) (w 0x22cc169813311ea 0xa0400c88a90066 0x2394003889b1a52 0x6643588df04f2)))) (q (q (q (w 0x9442fe84a90161 0x96429d801b049e 0x16447178e5304c2 0x64468819b1802) (w 0x20b43c389d31256 0x239469482ed106e 0x237c032827911c6 0x1c44d828110d6)) (q (w 0xcfc44d401981e6 0x3094092401b800e 0x74c4504035853e 0x8ac5b287050072) (w 0x39140b1876b0136 0x10d44a3883710ae 0x238c0ef8b9b014e 0x22cc006801f006a))) (q (q (w 0x134c1a7800b064a 0xe641b5848f036e 0x5b402e835500b6 0x2b9c099893b0262) (w 0xc2c6819b1502 0x1c44d828110d6 0x4400c824301e6 0x4dc00c400d802a)) (q (w 0x1c44d80030502 0x1b2c1d1808a803f 0xe6003889b1a52 0x2b9c2a181df0425) (w 0xe400f88e280a3 0x24ac057401f90d6 0x2e4c3ec87d10f0e 0x5c19088b30842))))))) (q (q (q (q (q (q (w 0x49406e80ed117a 0x226c00180c112ca 0x260200bc16f000e 0x5c099800b01d2) (w 0xa040f388e50fce 0xe400c86411136 0x309444186bb10d6 0x1a644dc88a9000e)) (q (w 0x55200bc01f053e 0x23c3048125005a 0x8e40318cdf101a 0x208c0ac81630f02) (w 0x6c3ee87af0f9a 0xe5c45985cb0866 0x84c014848f0442 0x1b4457386cb055e))) (q (q (w 0x26e444188a9002e 0x7c34c829f184a 0x34468801d0072 0x21ac00880190486) (w 0x1c44d8281002a 0x1b2c26982ae801b 0x7b4471401195ce 0x149418988a9096a)) (q (w 0x123c74781cd054a 0x1446f82810006 0x226c00788b30072 0x17dc05d4017800e) (w 0x23cc49588a31b6a 0x90c1408ce10f1a 0xbbc0ac849c8033 0x237c01c85508037)))) (q (q (q (w 0x76003889b000a 0x1446f82430035 0xa0405980170072 0x3c45980071136) (w 0xe241b380548037 0x27341e18993151e 0x50c21d83f507f6 0x1e3c4b9805911c6)) (q (w 0x5c14080b30036 0x22cc00888e50032 0x1446f8039001e 0x21aa008c0071136) (w 0xb4c0084017803a 0x53a008c86b002e 0xa0405981310d96 0x5e57380071136))) (q (q (w 0x2e6c47189771605 0x23f4479878f105a 0x23445408395002e 0xa0443580030022) (w 0x3c45980071136 0x4600288df0486 0x134c4718b031219 0x21ac540809300d6)) (q (w 0x237c00788b30502 0x217400882b9000a 0x1c44d8015001a 0x27fc0478ba6802f) (w 0x277416b862306d6 0x3c45986cb021e 0x6e003889b10ba 0x87c36f837d0961))))) (q (q (q (q (w 0x1b1436187731086 0x120c044878311fa 0x1edc424401d8bf2 0x6400e86730db2) (w 0x234400d88e50bf2 0x440c982b9002e 0x1400788df0486 0x21ac140800d10ba)) (q (w 0x36003889b002a 0x19e43388a7504b5 0xbc4106827a8023 0x1fec45e85391a72) (w 0x1b6441e884308e6 0x9ac003889b05c2 0x50c34c86bd0ae6 0x9ec45e40158a32))) (q (q (w 0xbc417a848f011a 0x242c42185390dbe 0x1df43c188fd0f9e 0x5433986c304b6) (w 0x226c17080030022 0x1a6435e8573000e 0x8a008c5190286 0x266400581fd03fe)) (q (w 0x21ac1df83c31486 0x194047809f1d0a 0x6144a58519006e 0x39f41708b3308a2) (w 0x380c46880071136 0x220414e86bd0ae6 0xc240a18699001a 0x10200ac0f311ca)))) (q (q (q (w 0x3bc1068f39029a 0x22f434b8d39077e 0xdc00a8011085e 0xcb42b98b3311a2) (w 0x252c35e8e031152 0xc2413581431b6e 0x239417080f31cfa 0xa7434c80071136)) (q (w 0xd2008c00d1102 0x272c00580430192 0x5e0a2894a802b 0x13c5a7802702b9) (w 0x660a285c31b6e 0x6e2ba85f104bd 0x22a45a880151165 0x1c1ae81730032))) (q (q (w 0x15d41ac83fd065e 0x5c28c806511be 0xa7425f88d10d32 0x6c0d0800d1102) (w 0x17c4003889b05c2 0x234400b806511be 0x34440829d097e 0x5e0b98048802b)) (q (w 0x21740a28015011e 0x34440829d0022 0xa1c535401191ca 0xd641fe8231009e) (w 0xa6c1188016802b 0x66047800d1102 0x5e14d8183002d 0x2e4c5a089df00f5)))))) (q (q (q (q (q (w 0x5c45989e70066 0xb8408683210012 0x24ac41587cf011e 0x22a421686a7105a) (w 0xa1447283590032 0x44471800d1102 0x6e003889b0006 0x123c0e683851165)) (q (w 0x5bc01d849d03b2 0x23440968c0710d6 0x20b43c3892b0036 0x22a421686a7106e) (w 0xb84001808f0032 0x2204142835911ca 0x226c00888e3001a 0x31424e4019800e))) (q (q (w 0x11f443588b302de 0xa14170812d08d2 0x44200dc0071136 0xc84004811b0772) (w 0x6c468810d05fe 0x1e1c49586d906f6 0x93c24787cf1242 0x20dc41686730cee)) (q (w 0x1a9c36e8b891056 0xb8400188a9085a 0x2204142835911ca 0x226c00888e3001a) (w 0x54004c019000e 0x1f200cc00d1102 0x24ec45983c70846 0x21ac0b7815d018a)))) (q (q (q (w 0x13c00c88d1025a 0xc14d83590012 0x2394170800d1102 0x4447180071136) (w 0x226c1458a668013 0xa544c94019800e 0x7346af82b50d0e 0x23442dd800f1166)) (q (w 0x1446f83310032 0x44471800910ba 0x6e006888111ca 0x6140dc824117cd) (w 0x21c40638044803b 0xa2c00788b3003a 0x6446880071136 0x6c435885d0662))) (q (q (w 0x4447188e51102 0x2442e800511be 0x2340734019801a 0x178c07a815b020a) (w 0x1b640cf8dcb0062 0x19cc33c873f103a 0x28c45c482610f6a 0x220404f8dff095e)) (q (w 0x1c7441587cf1152 0x36d441b87870976 0x20a4353882d1256 0x44471828b0032) (w 0x1c44d82e10006 0x217400288df11ca 0x24200dc00d0012 0x1be46e5803102b2))))) (q (q (q (q (w 0x17e40468701117a 0x19e412786d906f6 0x16545188b890ce6 0x1d4c38e882b0f9e) (w 0x20dc3c384bb106a 0x1a9c416892b1b6a 0xb8400188e30516 0x237c47280071136)) (q (w 0x127200ec1cd000a 0x1b6c36f82f302e2 0x75c45e8321017e 0x12ec001808f0146) (w 0xf34003889b05c2 0x98200fc86b039a 0x22a42ca801f003a 0x20dc3c3882b0f9e))) (q (q (w 0x24ac6da88350ea6 0x6441486a7105a 0xc00888e30516 0x2394003889b05c2) (w 0x2442e800511be 0x6c4358531001a 0x9cc3428114803b 0x73400e89830656)) (q (w 0x21ac00c800d1102 0xc6c54d401b8036 0x6c459820f181e 0x20b4482800d0a62) (w 0x1a9c41b87870976 0xa2c00180191052 0x2442e801111c6 0x1c44d88e505c2)))) (q (q (q (w 0x21c17a817c8037 0x234415881d91532 0x24ac25d8db50036 0x1a9c41b882d0f0e) (w 0x237c00c88a91052 0x2442e80050516 0x2394170801111c6 0x26003889b0006)) (q (w 0x53a008c2450eb5 0x542008c0110c8e 0x4403083d100e2 0x684573814b030a) (w 0x6ac46880071136 0x2344003889b0342 0x1c100889a8023 0x1fc175820a8033))) (q (q (w 0xf7c0a785e3139a 0x22cc00881290816 0x644358257001e 0x1624167882d13a6) (w 0x68400288df0012 0x66003889b11a2 0x220414e8b0306e9 0x46a00dc009001a)) (q (w 0x1a7c05583290a32 0x20a445988bd0646 0x107421e84450862 0x1c143d187590032) (w 0x2400184bb0e22 0x16240d1819101e6 0x238c167882b1242 0x3400288df0036))))))))) (q (q (q (q (q (q (q (w 0x6646880071136 0x894123805b00ed 0x21ac008804d02e2 0x6400782bb1166) (w 0x2204003889b0342 0x4600688d10012 0x53c0b8805b1155 0x26b4459886b0d96)) (q (w 0x1624004800f0576 0x237c167882d13a6 0x66003889b000a 0x22cc2f1814b079d) (w 0x6454d8ddb037a 0x1624167882d13a6 0x237c003889b0012 0x95c4864019800a))) (q (q (w 0x5c440401d90d6 0x116c6474017801a 0x22cc0568423003a 0x2415c8359002e) (w 0x1c44d800d1102 0x6442e847d011e 0x238c003889b0342 0x95c24e40178036)) (q (w 0x226c04780ad10d6 0x12c454401f800e 0x20b4482801f146e 0xd640b984230d4e) (w 0xc007885d0536 0x6c47180071136 0x5c004800d1102 0x60c0bb8a2e803f)))) (q (q (q (w 0xf04006888106ba 0x10041e7832506d6 0x2436580210296 0x238c00880188047) (w 0x22ca008c8d10036 0x217400b801f0046 0x2ab2008c8d10022 0x5e34c8b03028a)) (q (w 0x52c4d980710475 0x22cc46f8c8f009e 0x26c42c485771152 0x5c47186a5198a) (w 0x34440800306b2 0x66003889b0012 0x237c167801b11c5 0x20b400c885d000a))) (q (q (w 0x1c44d801111e6 0x1c745401191a2 0xa1447140198022 0x226c0088019002e) (w 0x2c72008c009000e 0x93c1098ebf031a 0x2b446b886b04ae 0x2e4c19e815701d6)) (q (w 0x14c4001832100ae 0x15f407980090d96 0x241441589210f9e 0x226c14281c7105a) (w 0x238c21183b3000e 0xd64008829b097e 0x22a200bc00d1102 0x22040088017002a))))) (q (q (q (q (w 0xe4417c4017801a 0xc14216847109b2 0xc6475f88a90bc6 0x22cc0a581190306) (w 0x14c4001857d002e 0xa141ac80090d96 0x4414d84bf11c6 0x1c44d800d1102)) (q (w 0x232c7358bf08033 0x168c0938413002a 0xa6c34e852303c2 0x22cc17f8e5a802b) (w 0x16d405b886b091e 0x237c13c81c305b6 0x12fc47182850032 0xcbc003889b0536))) (q (q (w 0x4400486cb002a 0x34440835907fa 0x4c33b82328033 0x23c1a182611462) (w 0x6b42a783f505e2 0xc84005817503ba 0x3afc4548c35085a 0x52c08c818302ee)) (q (w 0x1f3c49087870ea6 0x20ac41b88351166 0x323c2be81c7002e 0x238c14280150032) (w 0x3cc14d8359097e 0x2204003889b0006 0x443658531001a 0x239c10940138012)))) (q (q (q (w 0x2174003889b0506 0x54100886a802b 0x2a9c41488371212 0x226c581828311c6) (w 0x237c0048011000e 0x22a4009885d000a 0x13640b2801c802b 0x52c18c8ebf060a)) (q (w 0x14c4001800f1166 0x1c44d828b0d96 0x546ec88e31052 0x2444088a90afe) (w 0x217400288df0022 0x3b3a00ac00d0026 0xcbc1a9836b0706 0xc340848129056a))) (q (q (w 0x22cc0a589f71e36 0x220400a85bb001e 0x21740088009001a 0x2a2c06140158026) (w 0x260c2d18523127e 0x217400a84c5002f 0x2400886cb0026 0xc0a004c00d1102)) (q (w 0xcac45983fd004a 0x344408983002e 0x8d41bb8df48023 0xe5c6d8833d0f02) (w 0x9e402888df0482 0x21ac49087530e6e 0x22fc41588351066 0xa145628583179a)))))) (q (q (q (q (q (w 0x1c44d80030d42 0x9419080090866 0x34440800f10ba 0x562dc80468027) (w 0x217414d801311c6 0x2204003889b001e 0x238a00bc8b3001a 0x22cc00b86990026)) (q (w 0xbc15b86ee8027 0x160c09c88371212 0x5e003889b0006 0x4e441b89090541) (w 0x1c44d80030b06 0x4f41fc40198012 0x9e426980c511be 0x5c42e801910d6))) (q (q (w 0x77c09c88350ea6 0x216445e85830642 0x1a0434c869f11c6 0x24003889b0006) (w 0x1b2c0088013065a 0x188c37340199152 0x1d9c54a890706d6 0x2c0df80c9062e)) (q (w 0x5c42e80b517aa 0x226c35081df005e 0x240068881000e 0x22a436580110026) (w 0x4e14e80148023 0x64009801111c5 0x3444080071136 0x4e01081528023)))) (q (q (q (w 0x1cdc35081df0b8a 0x10fc1428a651066 0x226c46888a90012 0xc7200ac011000e) (w 0x226c142800904f2 0xeac6e34017800e 0x941fe8a3702da 0x32c42e802d0536)) (q (w 0x2ba417b800f10d6 0x5c46f80151166 0x20d448489050ea6 0xa145328837105a) (w 0x1c44d800d1102 0x163c004843f0d42 0x5600888d11152 0x234436880010025))) (q (q (w 0x5447188a90022 0x2405c889a802f 0xa7445b806511be 0x5447180011102) (w 0x2344368800d000e 0xc2200cc8a90022 0x5e0798019002e 0x1aec00b8c2510b9)) (q (w 0x238c34c829d0002 0x22a400888d1002a 0x1b440068881000e 0x1ba419282208003) (w 0x16244d68ae70dd6 0x226c142827911be 0x77c365831d000e 0x274c41b87871212))))) (q (q (q (q (w 0xc14286a7105a 0x238c01280090852 0x344408001014a 0x882008c0071136) (w 0x21ac48682d703ea 0x234408c88b3179a 0x2940ef88e30022 0x3444080071136)) (q (w 0x4a008c0010012 0x1c44d82a903be 0x217400788b3000a 0x4e34c8f30800b) (w 0x220400788b3000a 0x4442e80010012 0x39f40a34001801a 0x226c17088fd0f1e))) (q (q (w 0x2400088e5000e 0x1f9c49488e2800b 0x226c0018641052e 0x460008009000e) (w 0x19447182850d4d 0x94213801111be 0x226c001800510ba 0x240068881000e)) (q (w 0x28b2002c8f3105a 0x36da008c003050a 0x9400888e30d32 0x110c35340158536) (w 0x217473e801311c6 0x20b400288a9002a 0x34440800311e6 0x1600480071136)))) (q (q (q (w 0x4472803d0011 0x5e003889b050a 0xac00cc35d0015 0x24ac4358c07018a) (w 0x3934468882d025a 0x240278119002a 0x226c142800111ca 0x5c42e829b000e)) (q (w 0x560068881000a 0xd5441383ed007d 0xb4c005816d00b6 0xa14603835d11ea) (w 0x44416892b0536 0x23940068881004a 0x1c44d80090002 0x1400b885d018a))) (q (q (w 0x661f280188017 0x22042da80db0275 0x31c00c401b801a 0x260c05a801b11be) (w 0xcac142800b11a2 0x2174012801507fa 0x23940068881002e 0xc74003889b0002)) (q (w 0x9400888371212 0x2204142801710ba 0x24003889b001a 0xcf405087b48017) (w 0x101c40287eb17f6 0x5ac25d806d0642 0x234420e88bd1cfa 0x250c1a5857310ba))))))) (q (q (q (w 0x22a44948dd90d76 0x4c46f87e70d72 0x238c0328699053a 0x220400180050016) (w 0x1c44d82e1001a 0x1600088e50012 0x380c0ce806911a1 0x1a6461288df0fce)) (q (w 0x2394004800700ca 0x3c42e829b0002 0x3444080051166 0x6e4123835a8017) (w 0x178c2f8886b11a2 0x20bc5e6838500fa 0x107c00588e3050a 0x127c007885d004a))) (q (w 0x239417080051166 0x3444080090002 0x3889b0006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h58 h63 h64 h91 h93 h95 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u91 Z1580 91) 93) 95)
  have u87 := (R u95 (R u93 (R u91 Z1590 91) 93) 95)
  have u79 := (R u95 (R u93 (R u91 Z1591 91) 93) 95)
  have u127 := (R u95 (R u93 (R u91 Z1592 91) 93) 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u32 := (R (R (R Z4078 u63 63) u96 96) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u72 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87) u103 103)
  have u8 := (R u72 Z334 72)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have good : Claims4 f s1798905 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1017,Z2188,Z2772⟩,⟨⟨(R u1 Z401 1),(R (R Z3998 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u32 Z1405 32),(R u101 Z2307 101),(R u121 Z2937 121)⟩,⟨Z568,(R Z1734 u33 33),Z2464,Z3317⟩,⟨(R u65 Z847 65),(R u101 Z1933 101),Z2654,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1115,Z2225,Z2795⟩,⟨⟨Z453,Z4108,Z453,Z453⟩,Z1434,Z2342,Z3052⟩,⟨Z596,Z1773,(R u57 Z2503 57),Z3352⟩,⟨Z882,Z2049,Z2676,Z3645⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3875,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u32 Z1197 32),Z2241,Z2859⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,(R u32 Z1515 32),Z2365,Z3105⟩,⟨Z679,Z1839,(R Z2567 u58 58),Z3427⟩,⟨Z907,(R u121 Z2096 121),Z2692,Z3691⟩⟩,⟨⟨⟨Z293,Z3961,Z293,Z293⟩,(R Z1314 u58 58),Z2263,Z2909⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,(R u32 Z1617 32),Z2389,Z3187⟩,⟨Z765,(R u37 Z1885 37),Z2620,Z3508⟩,⟨(R u91 Z952 91),(R Z2143 u58 58),Z2748,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,Z2194,Z2778⟩,⟨⟨(R u65 Z424 65),Z4011,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1409,(R u101 Z2320 101),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨Z572,Z1750,Z2480,Z3322⟩,⟨Z866,(R u101 Z1938 101),Z2658,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2229,Z2799⟩,⟨⟨Z457,(R (R Z4113 u63 63) u127 127),Z457,Z457⟩,(R Z1446 u96 96),Z2346,(R Z3076 u58 58)⟩,⟨Z612,Z1799,(R u121 Z2525 121),Z3380⟩,⟨Z891,Z2054,Z2680,Z3654⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3879,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1221,Z2251,Z2875⟩,⟨⟨Z481,Z4153,Z481,Z481⟩,Z1519,Z2369,(R u121 Z3137 121)⟩,⟨Z700,Z1850,Z2583,Z3437⟩,⟨Z911,(R u121 Z2109 121),Z2696,Z3712⟩⟩,⟨⟨⟨(R u72 (R u71 Z364 71) 72),Z3978,(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,(R Z1335 u89 89),Z2267,(R u57 Z2920 57)⟩,⟨(R u91 Z522 91),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R (R Z2432 u79 79) u103 103) u127 127),(R Z3206 u122 122)⟩,⟨(R u32 Z774 32),(R u101 Z1901 101),Z2642,Z3514⟩,⟨Z973,Z2150,Z2757,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1049 u5 5) u29 29),Z2217,Z2784⟩,⟨⟨Z441,Z4027,Z441,Z441⟩,(R u32 Z1413 32),Z2330,(R u57 Z3013 57)⟩,⟨Z583,Z1754,Z2485,Z3327⟩,⟨Z873,Z2011,Z2662,Z3617⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,Z1182,Z2233,Z2810⟩,⟨⟨Z462,Z4137,Z462,Z462⟩,(R u95 (R u93 Z1487 93) 95),Z2351,Z3096⟩,⟨(R u93 Z635 93),Z1818,Z2541,Z3386⟩,⟨Z897,Z2064,Z2684,Z3661⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3953,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u57 Z1245 57),Z2255,(R Z2885 u64 64)⟩,⟨⟨Z485,(R (R Z4157 u63 63) u127 127),Z485,Z485⟩,(R u93 Z1533 93),Z2373,Z3158⟩,⟨Z704,Z1860,Z2590,Z3458⟩,⟨Z917,Z2128,(R u37 Z2710 37),Z3718⟩⟩,⟨⟨⟨(R u72 (R u71 Z368 71) 72),Z3987,(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,(R (R Z1339 u89 89) u122 122),Z2271,(R u57 Z2924 57)⟩,⟨(R (R Z541 u67 67) u79 79),Z1712,Z2437,Z3301⟩,⟨(R u72 Z799 72),(R u37 Z1908 37),Z2646,Z3528⟩,⟨Z992,Z2161,Z2764,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1067 93),Z2221,Z2791⟩,⟨⟨Z447,Z4031,Z447,Z447⟩,(R u91 Z1424 91),Z2336,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z591,(R Z1760 u97 97),(R u57 Z2490 57),Z3335⟩,⟨Z878,(R (R Z2033 u8 8) u39 39),Z2666,Z3632⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3866,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,Z1189,Z2237,Z2833⟩,⟨⟨Z470,Z4143,Z470,Z470⟩,(R u32 Z1511 32),Z2358,(R Z3100 u122 122)⟩,⟨Z668,Z1830,(R Z2562 u58 58),Z3412⟩,⟨Z903,(R u57 Z2076 57),Z2688,Z3668⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3957,(R u72 Z284 72),(R u72 Z284 72)⟩,(R Z1310 u58 58),Z2259,Z2897⟩,⟨⟨Z490,(R (R Z4161 u63 63) u127 127),Z490,Z490⟩,Z1543,Z2379,(R (R Z3180 u58 58) u64 64)⟩,⟨Z758,Z1868,Z2594,Z3500⟩,⟨(R (R Z938 u3 3) u27 27),(R Z2138 u58 58),(R u101 Z2729 101),Z3724⟩⟩,⟨⟨⟨Z387,Z3994,Z387,Z387⟩,(R u91 Z1375 91),Z2276,(R u57 Z2928 57)⟩,⟨Z557,Z1727,(R Z2458 u64 64),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),Z2650,Z3546⟩,⟨Z996,(R Z2168 u122 122),Z2768,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3784,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1018,Z2189,Z2773⟩,⟨⟨Z410,Z3999,Z410,Z410⟩,(R u32 Z1406 32),(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨Z569,(R Z1735 u33 33),Z2469,Z3318⟩,⟨(R Z859 u89 89),(R u101 Z1934 101),Z2655,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1123,Z2226,Z2796⟩,⟨⟨Z454,Z4109,Z454,Z454⟩,Z1435,Z2343,(R (R Z3073 u58 58) u64 64)⟩,⟨Z597,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2516 121),Z3353⟩,⟨Z884,Z2051,Z2677,Z3651⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,(R u32 Z1200 32),Z2242,Z2862⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,(R u32 Z1516 32),Z2366,(R u57 Z3110 57)⟩,⟨Z682,Z1842,Z2570,Z3433⟩,⟨Z908,(R u121 Z2100 121),Z2693,Z3707⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),Z3962,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39)⟩,Z1325,Z2264,Z2910⟩,⟨⟨Z500,(R (R Z4166 u63 63) u127 127),Z500,Z500⟩,(R u32 Z1623 32),(R (R Z2406 u39 39) u63 63),Z3198⟩,⟨(R u32 Z768 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2630,Z3509⟩,⟨(R u91 Z958 91),Z2144,Z2753,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3801,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1022,Z2195,Z2780⟩,⟨⟨(R u65 Z428 65),Z4013,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1410,(R u101 Z2322 101),Z2999⟩,⟨Z574,Z1751,Z2482,Z3323⟩,⟨Z868,(R u101 Z1939 101),Z2659,Z3614⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,(R u7 Z1135 7),Z2230,Z2800⟩,⟨⟨Z458,Z4132,Z458,Z458⟩,(R u95 (R u93 Z1475 93) 95),Z2347,(R (R Z3078 u58 58) u64 64)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2529 121),Z3382⟩,⟨Z892,(R u72 Z2055 72),Z2681,Z3656⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3881,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u72 Z1224 72),Z2252,(R Z2880 u64 64)⟩,⟨⟨Z482,Z4154,Z482,Z482⟩,Z1520,Z2370,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z701,Z1853,Z2586,Z3439⟩,⟨Z913,(R Z2112 u97 97),Z2700,Z3713⟩⟩,⟨⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z3979 u63 63) u127 127),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,(R (R Z1336 u89 89) u122 122),Z2268,(R u57 Z2921 57)⟩,⟨Z523,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z2433 u79 79) u103 103) u127 127),(R Z3207 u122 122)⟩,⟨(R u32 Z777 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2643,Z3515⟩,⟨Z982,Z2152,Z2758,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1054 93),Z2218,Z2786⟩,⟨⟨Z443,Z4028,Z443,Z443⟩,Z1414,Z2332,(R (R Z3024 u27 27) u63 63)⟩,⟨Z584,Z1755,Z2486,Z3328⟩,⟨Z875,Z2022,Z2663,Z3618⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,(R u32 Z1184 32),Z2234,Z2813⟩,⟨⟨Z465,(R (R Z4139 u63 63) u127 127),Z465,Z465⟩,(R u95 (R u93 Z1489 93) 95),Z2353,Z3097⟩,⟨(R (R Z647 u69 69) u79 79),Z1819,Z2553,Z3388⟩,⟨Z899,(R u57 Z2067 57),Z2685,Z3663⟩⟩,⟨⟨⟨Z267,Z3954,Z267,Z267⟩,Z1288,Z2256,Z2887⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u93 Z1534 93),Z2374,Z3166⟩,⟨(R u7 Z710 7),Z1865,(R Z2591 u122 122),Z3483⟩,⟨Z918,Z2130,(R u37 Z2712 37),Z3719⟩⟩,⟨⟨⟨(R u72 (R u71 Z369 71) 72),Z3990,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,(R u95 (R u91 Z1372 91) 95),Z2273,(R u57 Z2925 57)⟩,⟨Z546,Z1723,Z2439,Z3302⟩,⟨(R u72 Z802 72),(R u37 Z1909 37),Z2647,Z3531⟩,⟨Z993,(R Z2164 u122 122),Z2765,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,Z2222,Z2792⟩,⟨⟨Z450,(R (R Z4033 u63 63) u127 127),Z450,Z450⟩,(R u91 Z1428 91),Z2339,(R u121 Z3039 121)⟩,⟨Z593,(R Z1761 u97 97),(R u57 Z2493 57),Z3337⟩,⟨Z879,(R (R Z2034 u8 8) u39 39),Z2667,Z3633⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3868,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,(R u32 Z1191 32),Z2238,(R (R (R Z2856 u87 87) u103 103) u127 127)⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,(R u32 Z1512 32),Z2359,(R Z3101 u122 122)⟩,⟨Z675,Z1831,(R Z2563 u58 58),Z3415⟩,⟨Z904,(R u57 Z2080 57),Z2689,Z3670⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3958,(R u72 Z287 72),(R u72 Z287 72)⟩,(R Z1311 u58 58),Z2260,Z2899⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,Z1544,Z2382,(R (R Z3181 u58 58) u64 64)⟩,⟨Z759,Z1869,Z2615,Z3501⟩,⟨(R (R Z943 u3 3) u27 27),(R Z2140 u58 58),(R u101 Z2738 101),Z3743⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3995,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u95 (R u91 Z1384 91) 95),(R u37 Z2278 37),(R (R u57 Z2929 57) u58 58)⟩,⟨Z559,Z1728,(R Z2459 u64 64),(R (R Z3313 u96 96) u127 127)⟩,⟨Z833,(R u37 Z1913 37),Z2651,Z3547⟩,⟨Z1001,(R Z2169 u122 122),Z2769,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,Z2191,Z2776⟩,⟨⟨(R u65 Z415 65),Z4008,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1407 32),(R u101 Z2313 101),(R u121 Z2940 121)⟩,⟨Z570,(R Z1737 u33 33),Z2471,Z3319⟩,⟨Z864,(R u101 Z1936 101),Z2656,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,Z2227,Z2797⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,Z1436,Z2344,(R (R Z3074 u58 58) u64 64)⟩,⟨Z598,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z2519 121),Z3357⟩,⟨Z887,(R u72 Z2052 72),Z2678,Z3652⟩⟩,⟨⟨⟨Z182,Z3877,Z182,Z182⟩,(R Z1205 u8 8),Z2243,Z2863⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,Z1517,Z2367,(R u57 Z3111 57)⟩,⟨Z685,Z1843,Z2579,Z3434⟩,⟨Z909,(R u121 Z2102 121),Z2694,Z3708⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),Z3972,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,Z1328,Z2265,Z2911⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z4167 u63 63) u127 127),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R u32 (R Z1627 u31 31) 32),(R (R Z2408 u39 39) u63 63),Z3200⟩,⟨(R u32 Z770 32),(R u101 Z1891 101),Z2632,Z3510⟩,⟨(R (R Z966 u67 67) u87 87),Z2145,Z2754,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z1027,Z2198,Z2781⟩,⟨⟨(R Z436 u89 89),(R (R Z4016 u63 63) u127 127),(R Z436 u89 89),(R Z436 u89 89)⟩,(R u32 Z1411 32),Z2325,(R u57 Z3001 57)⟩,⟨Z576,Z1752,Z2483,Z3324⟩,⟨Z869,(R u101 Z1940 101),Z2660,Z3615⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,(R u7 Z1139 7),Z2231,Z2806⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R u95 (R u93 Z1477 93) 95),Z2348,Z3084⟩,⟨(R u93 Z631 93),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2532 121),Z3384⟩,⟨Z894,(R u72 Z2056 72),Z2682,Z3658⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3940,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u72 Z1227 72),Z2253,(R Z2881 u64 64)⟩,⟨⟨Z483,Z4155,Z483,Z483⟩,(R u93 Z1531 93),Z2371,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z702,Z1854,(R Z2588 u122 122),Z3443⟩,⟨Z914,Z2117,(R u37 Z2703 37),Z3715⟩⟩,⟨⟨⟨(R u72 (R u71 Z366 71) 72),Z3980,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,(R (R Z1337 u89 89) u122 122),Z2269,(R u57 Z2922 57)⟩,⟨(R u91 Z529 91),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R Z2434 u79 79) u103 103) u127 127),(R Z3209 u122 122)⟩,⟨(R u72 Z795 72),(R u37 Z1906 37),Z2644,Z3517⟩,⟨Z989,Z2154,Z2760,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1056,Z2219,Z2788⟩,⟨⟨Z444,Z4029,Z444,Z444⟩,(R u91 Z1422 91),Z2333,(R u121 Z3027 121)⟩,⟨Z587,Z1756,Z2487,Z3331⟩,⟨Z876,Z2025,Z2664,Z3619⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,Z1186,Z2235,(R (R Z2830 u39 39) u63 63)⟩,⟨⟨Z467,Z4140,Z467,Z467⟩,(R u93 (R Z1498 u89 89) 93),Z2354,Z3098⟩,⟨Z652,Z1822,Z2554,Z3390⟩,⟨Z901,(R u57 Z2070 57),Z2686,Z3665⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z3955,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,Z1300,Z2257,Z2894⟩,⟨⟨Z487,Z4159,Z487,Z487⟩,(R u93 Z1535 93),Z2375,Z3178⟩,⟨(R u7 Z714 7),Z1866,(R Z2592 u122 122),Z3488⟩,⟨Z921,Z2132,(R u37 Z2716 37),Z3721⟩⟩,⟨⟨⟨(R u72 (R u71 Z370 71) 72),Z3991,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,(R u95 (R u91 Z1373 91) 95),Z2274,(R u57 Z2926 57)⟩,⟨Z547,Z1724,(R Z2456 u64 64),Z3304⟩,⟨Z811,(R u37 Z1910 37),Z2648,Z3534⟩,⟨Z994,(R Z2166 u122 122),Z2766,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1098,Z2223,Z2793⟩,⟨⟨Z451,Z4105,Z451,Z451⟩,(R u91 Z1429 91),Z2340,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z594,(R Z1763 u97 97),(R u57 Z2497 57),Z3339⟩,⟨Z880,(R (R Z2035 u8 8) u39 39),Z2674,Z3635⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3873,(R u72 Z178 72),(R u72 Z178 72)⟩,(R u32 Z1193 32),Z2239,(R (R (R Z2857 u87 87) u103 103) u127 127)⟩,⟨⟨Z473,(R (R Z4146 u63 63) u127 127),Z473,Z473⟩,(R u32 Z1513 32),Z2361,(R Z3102 u122 122)⟩,⟨Z676,Z1833,(R Z2565 u58 58),Z3424⟩,⟨Z905,(R u57 Z2083 57),Z2690,Z3689⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z3959 u63 63) u127 127),(R u72 Z288 72),(R u72 Z288 72)⟩,(R Z1312 u58 58),Z2261,Z2906⟩,⟨⟨Z493,Z4163,Z493,Z493⟩,Z1545,Z2383,(R Z3183 u58 58)⟩,⟨(R u32 Z761 32),Z1870,Z2616,Z3505⟩,⟨(R u91 Z945 91),(R Z2141 u58 58),(R u101 Z2740 101),Z3745⟩⟩,⟨⟨⟨(R u1 Z395 1),Z3996,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u91 (R Z1391 u89 89) 91),(R u37 Z2291 37),(R u121 Z2935 121)⟩,⟨Z564,Z1729,(R Z2460 u64 64),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u65 Z840 65),(R u37 Z1914 37),Z2652,Z3563⟩,⟨Z1003,Z2170,Z2770,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1020,Z2193,Z2777⟩,⟨⟨(R u65 Z418 65),Z4009,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1408,(R u101 Z2317 101),(R u121 Z2942 121)⟩,⟨Z571,Z1749,Z2477,Z3321⟩,⟨Z865,(R u101 Z1937 101),Z2657,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,Z2228,Z2798⟩,⟨⟨Z456,Z4112,Z456,Z456⟩,Z1440,Z2345,(R (R Z3075 u58 58) u64 64)⟩,⟨Z599,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z2523 121),Z3373⟩,⟨Z888,(R u72 Z2053 72),Z2679,Z3653⟩⟩,⟨⟨⟨Z183,Z3878,Z183,Z183⟩,(R u72 Z1220 72),Z2250,Z2869⟩,⟨⟨Z480,(R (R Z4152 u63 63) u127 127),Z480,Z480⟩,Z1518,Z2368,(R u121 Z3136 121)⟩,⟨Z699,Z1844,Z2580,Z3436⟩,⟨Z910,(R u121 Z2106 121),Z2695,Z3710⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),Z3974,(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,Z1331,Z2266,(R u57 Z2919 57)⟩,⟨(R (R Z519 u3 3) u27 27),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2409,(R Z3205 u122 122)⟩,⟨Z771,(R u101 Z1892 101),Z2641,Z3512⟩,⟨Z970,Z2148,Z2755,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1044 u5 5) u29 29),Z2205,Z2783⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,(R u32 Z1412 32),Z2329,(R u57 Z3002 57)⟩,⟨Z581,Z1753,Z2484,Z3325⟩,⟨Z871,Z1957,Z2661,Z3616⟩⟩,⟨⟨⟨Z155,Z3860,Z155,Z155⟩,(R u7 Z1148 7),Z2232,Z2807⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,(R u93 Z1483 93),Z2349,Z3095⟩,⟨Z632,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2537 u97 97),Z3385⟩,⟨Z895,(R Z2058 u103 103),Z2683,Z3660⟩⟩,⟨⟨⟨Z187,Z3942,Z187,Z187⟩,(R u57 Z1244 57),Z2254,(R Z2884 u64 64)⟩,⟨⟨Z484,Z4156,Z484,Z484⟩,(R u93 Z1532 93),Z2372,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z703,Z1858,(R Z2589 u122 122),Z3452⟩,⟨Z915,Z2126,(R u37 Z2706 37),Z3716⟩⟩,⟨⟨⟨(R u72 (R u71 Z367 71) 72),Z3981,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,(R (R Z1338 u89 89) u122 122),Z2270,(R u57 Z2923 57)⟩,⟨(R u91 Z535 91),(R (R u32 Z1632 32) u64 64),Z2435,(R Z3210 u122 122)⟩,⟨Z797,(R u37 Z1907 37),Z2645,Z3524⟩,⟨Z991,Z2158,Z2762,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1058 93),Z2220,Z2790⟩,⟨⟨Z446,Z4030,Z446,Z446⟩,(R u91 Z1423 91),Z2335,(R u121 Z3028 121)⟩,⟨Z588,Z1758,Z2488,Z3333⟩,⟨Z877,Z2028,Z2665,Z3620⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3864,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,(R u32 Z1187 32),Z2236,(R (R Z2832 u39 39) u63 63)⟩,⟨⟨Z469,Z4141,Z469,Z469⟩,Z1500,Z2356,(R Z3099 u122 122)⟩,⟨Z664,Z1829,Z2560,Z3408⟩,⟨Z902,(R u57 Z2074 57),Z2687,Z3666⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z3956,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,Z1305,Z2258,Z2896⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,(R u93 Z1536 93),Z2376,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z723 7),Z1867,(R Z2593 u122 122),Z3496⟩,⟨Z924,Z2135,Z2722,Z3722⟩⟩,⟨⟨⟨(R u72 Z386 72),Z3993,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u95 (R u91 Z1374 91) 95),Z2275,(R u57 Z2927 57)⟩,⟨Z551,Z1726,Z2457,Z3307⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),Z2649,Z3545⟩,⟨Z995,(R Z2167 u122 122),Z2767,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1102,Z2224,Z2794⟩,⟨⟨Z452,Z4106,Z452,Z452⟩,(R u91 Z1430 91),Z2341,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z595,Z1765,(R u57 Z2499 57),Z3351⟩,⟨Z881,Z2048,Z2675,Z3644⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3874,(R u72 Z179 72),(R u72 Z179 72)⟩,Z1195,Z2240,(R (R (R Z2858 u87 87) u103 103) u127 127)⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,(R u32 Z1514 32),Z2362,(R Z3104 u122 122)⟩,⟨Z678,Z1834,(R Z2566 u58 58),Z3425⟩,⟨Z906,(R u121 Z2093 121),Z2691,Z3690⟩⟩,⟨⟨⟨Z290,Z3960,Z290,Z290⟩,(R Z1313 u58 58),Z2262,Z2907⟩,⟨⟨Z494,(R (R Z4164 u63 63) u127 127),Z494,Z494⟩,Z1546,Z2386,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u32 Z764 32),(R u37 Z1875 37),Z2618,Z3506⟩,⟨Z947,(R Z2142 u58 58),(R u101 Z2746 101),Z3746⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3997,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1394,(R u101 Z2304 101),(R u121 Z2936 121)⟩,⟨Z567,Z1732,(R Z2461 u64 64),(R (R Z3315 u96 96) u127 127)⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),Z2653,Z3564⟩,⟨Z1006,Z2187,Z2771,Z3782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
