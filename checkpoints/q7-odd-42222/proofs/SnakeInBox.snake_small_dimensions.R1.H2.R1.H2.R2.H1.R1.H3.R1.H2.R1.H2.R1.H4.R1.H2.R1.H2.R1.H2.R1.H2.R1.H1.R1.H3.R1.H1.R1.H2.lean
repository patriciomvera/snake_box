import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2446912 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (lf 59927477723173) (lf 121510330785941) (lf 17114718439)) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (lf 94902964506261946789871642) (lf 14967070875) (lf 17114783959)) (node (node (lf 972865490711117960) (lf 14362001475) (lf 972865490711117960) (lf 972865490711117960)) (lf 1859779) (lf 106390194929471084095537184) (lf 8658083937)) (node (lf 11208532131) (lf 5436448837) (lf 9076843046387410583718) (lf 3547567))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (lf 7449485359) (lf 8191327264458147414166) (lf 15906709713)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (lf 16980091067) (lf 68725987057693) (lf 8255266875)) (node (node (lf 85837127663780156267462668) (lf 123158724870216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1026932878649893058) (lf 9445746397716005126304) (lf 3326211)) (node (lf 15369281699) (lf 15906480269) (lf 128108608659625) (lf 3178833))) (node (node (node (lf 900812294115631238) (lf 1105987) (lf 900812294115631238) (lf 900812294115631238)) (lf 1369121227842846736) (lf 6510288981) (lf 1007735)) (node (node (lf 47830433718291) (lf 138549740404776) (lf 47830433718291) (lf 47830433718291)) (lf 12819325087) (lf 139103053717709) (lf 114852675792889672658288700)) (node (node (lf 10805829787) (lf 16913129596) (lf 10805829787) (lf 10805829787)) (lf 57729796874249) (lf 59930162520133) (lf 3162391)) (node (lf 15503515811) (lf 14027432137) (lf 16846282987) (lf 3490135))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 12617810068) (lf 123709622395033) (lf 1859795)) (node (node (lf 1677910025) (lf 109963645616186) (lf 1677910025) (lf 1677910025)) (lf 17248526513) (lf 105784551419033653416149022) (lf 115457138711704186634616894)) (node (node (lf 10625473221738958618640) (lf 138553498501216) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8560262142083443753096) (lf 1062975421309026468) (lf 3522851)) (node (lf 1044928033423917192) (lf 14698586323) (lf 15906676941) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (lf 130304007577771) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 5570207763) (lf 139648178307096) (lf 5570207763) (lf 5570207763)) (lf 855787295844155546) (lf 1810525) (lf 2023639)) (node (node (lf 10404368998033204142098) (lf 15301640259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55531042054213) (lf 141302345490653) (lf 2105599)) (node (lf 15235080355) (lf 7315497029) (lf 7047274597) (lf 3227975))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 9076798001593970114710) (lf 17248886961)) (node (node (lf 46731190509573) (lf 94569274638376) (lf 46731190509573) (lf 46731190509573)) (lf 1548461) (lf 68725718491165) (lf 16980599003)) (node (node (lf 103914386137229) (lf 139651399532616) (lf 103914386137229) (lf 103914386137229)) (lf 56630687899719) (lf 6913040483) (lf 3482023)) (node (lf 1026915284316102818) (lf 778319) (lf 15638241481) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 1695751) (lf 42334217805837) (lf 42334217805837)) (lf 1450159) (lf 6510288969) (lf 1007715)) (node (node (lf 10268893331) (lf 13087637548) (lf 10268893331) (lf 10268893331)) (lf 2089151) (lf 8265136760400524181660) (lf 141304224768189)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 114912455614661) (lf 107598382910851810972958756) (lf 3473689)) (node (lf 7046766631) (lf 123709085524113) (lf 1941613) (lf 3277149))) (node (node (node (lf 1433735) (lf 17046757502) (lf 1433735) (lf 1433735)) (lf 12617810068) (lf 1008925627905540248) (lf 958549)) (node (node (lf 88520954929301) (lf 117660227125306) (lf 88520954929301) (lf 88520954929301)) (lf 140750240579744) (lf 123710025195679) (lf 140204578824415)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 12175328519692063703106) (lf 108203214782563847118798918) (lf 3506473)) (node (lf 32438747504683) (lf 14698569875) (lf 15906480301) (lf 3408231)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 97318390243469) (lf 1761367) (lf 16040960209)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 68725718605909) (lf 13872528069060857757784)) (node (node (lf 837756402579759250) (lf 16912449603) (lf 837756402579759250) (lf 837756402579759250)) (lf 55531042021381) (lf 123710025113761) (lf 17249050849)) (node (lf 55528088969251) (lf 14027432133) (lf 7047274537) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 10469212167) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 5973401685) (lf 1071986469257216176)) (node (node (lf 10537312403) (lf 109962437656616) (lf 10537312403) (lf 10537312403)) (lf 16980091037) (lf 139103053766869) (lf 17114816699)) (node (node (lf 8117414157133615939724) (lf 14362992726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7896134315035445444742) (lf 15504023779) (lf 3383707)) (node (lf 10846892702916925472774) (lf 1827023) (lf 1049465172316979368) (lf 3424597))) (node (node (node (lf 112161729937549) (lf 14228185172) (lf 112161729937549) (lf 112161729937549)) (lf 1450157) (lf 119311441764553) (lf 811059)) (node (node (lf 14429659287) (lf 116559775957036) (lf 14429659287) (lf 14429659287)) (lf 17114325167) (lf 9298167940976408625308) (lf 1153060609606779068)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 114912455614601) (lf 130307766132963) (lf 3244315)) (node (lf 97318121824421) (lf 1728595) (lf 68726792429645) (lf 3375457))) (node (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (lf 12752044182) (lf 6107586587) (lf 2023543)) (node (node (lf 119307817394327) (lf 138550948364346) (lf 119307817394327) (lf 119307817394327)) (lf 1597507) (lf 140202699612375) (lf 9445881521099734106302)) (node (lf 15100813469) (lf 1925325) (lf 131407277777063) (lf 3178801)) (node (lf 102815948431523) (lf 48933972254741) (lf 9298226494919463764140) (lf 3359083)))) (node (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 103367511432038939215052822) (lf 16040927409)) (node (node (lf 945840594210685075) (lf 13892812828) (lf 945840594210685075) (lf 945840594210685075)) (lf 68723570745373) (lf 68725987057749) (lf 8389615707)) (node (node (lf 981886983952621714) (lf 13422420040) (lf 981886983952621714) (lf 981886983952621714)) (lf 125907840344261) (lf 141302345474257) (lf 3227907)) (node (lf 55528357404677) (lf 15906480325) (lf 57731139051561) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 11543085063) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715651750) (lf 53332287348761) (lf 974965)) (node (node (lf 14295441557) (lf 117659019165736) (lf 14295441557) (lf 14295441557)) (lf 69823216705583) (lf 123709890928797) (lf 2072701)) (node (node (lf 2080595991) (lf 15302516836) (lf 2080595991) (lf 2080595991)) (lf 44535120453701) (lf 15504007331) (lf 3211535)) (node (lf 11745435815) (lf 53331750363153) (lf 15906726115) (lf 3359063))) (node (node (node (lf 647199) (lf 15033491552) (lf 647199) (lf 647199)) (lf 1450129) (lf 119311441666201) (lf 2023651)) (node (node (lf 7895918115861830975622) (lf 126455380754476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 17248542909) (lf 69825498701911) (lf 70927023726687)) (node (node (lf 18144022470681) (lf 138552827412566) (lf 18144022470681) (lf 18144022470681)) (lf 7969930299079227113608) (lf 130307497435301) (lf 3277089)) (node (lf 97318121808009) (lf 6107619411) (lf 15906726117) (lf 3514795))) (node (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 335897) (lf 16846135515) (lf 8523800679)) (node (node (lf 720660063086346376) (lf 1597519) (lf 720660063086346376) (lf 720660063086346376)) (lf 811075) (lf 9371954918371161129118) (lf 9408965512754617893054)) (node (lf 15100813457) (lf 1925315) (lf 131407143297191) (lf 3326265)) (node (lf 1053944578930204834) (lf 102762974708232082422267924) (lf 13503516619794991923246) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926403915789) (lf 121510599237781) (lf 16040911023)) (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (lf 94905178124558541550665770) (lf 14698569883) (lf 2089207)) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (lf 1613893) (lf 106390194929471083827036192) (lf 8658067553)) (node (lf 11476967587) (lf 6241787981) (lf 9076870068535266164902) (lf 3178821))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 9076798002144061571222) (lf 15906709681)) (node (node (lf 15944596496389) (lf 126454307012636) (lf 15944596496389) (lf 15944596496389)) (lf 12685107373) (lf 68725718556749) (lf 8255135803)) (node (node (lf 85837127663781805736230924) (lf 125357748158536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1026937276696404162) (lf 9445746397715736690848) (lf 3350935)) (node (lf 11611218085) (lf 1695823) (lf 15638257865) (lf 3211601))) (node (node (node (lf 900812294652502150) (lf 1597575) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879702701) (lf 53332287332377) (lf 974947)) (node (node (lf 10256524826167014998022) (lf 139649252048936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 17114325179) (lf 139103053717661) (lf 114852675792889672121417788)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 99135754527527676485877828) (lf 59930430971973) (lf 3277079)) (node (lf 15503581351) (lf 114912724066449) (lf 16040943787) (lf 3539287))) (node (node (node (lf 1433745) (lf 16912449543) (lf 1433745) (lf 1433745)) (lf 1540260) (lf 1008925627905638600) (lf 137455464104146)) (node (node (lf 2214797333) (lf 12482895930) (lf 2214797333) (lf 2214797333)) (lf 17248428193) (lf 105785658223678075989245982) (lf 115457138711704186097745982)) (node (node (lf 10625756950164884619280) (lf 139653010145376) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 647245) (lf 1062977070777794724) (lf 3162407)) (node (lf 1044931881915957384) (lf 14295916691) (lf 15906676909) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (lf 103915460059301) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (lf 1126004373065261226) (lf 53332555817045) (lf 974953)) (node (node (lf 10404369013426501148690) (lf 15302418532) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 55530236715013) (lf 123710025212065) (lf 17249067233)) (node (lf 1017906985415508131) (lf 5167947789) (lf 57731273498697) (lf 3260743))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1777753) (lf 15638077617)) (node (node (lf 86321931657363) (lf 102265856147496) (lf 86321931657363) (lf 86321931657363)) (lf 1548445) (lf 105180088500219139439820828) (lf 16980598971)) (node (node (lf 121508719730837) (lf 14227767375) (lf 121508719730837) (lf 121508719730837)) (lf 98530627489893313900199942) (lf 7181475939) (lf 3514795)) (node (lf 1368103) (lf 909391) (lf 15638241449) (lf 3277139))) (node (node (node (lf 95118293082253) (lf 1105999) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 6510288921) (lf 1007699)) (node (node (lf 118207768879251) (lf 109962706092076) (lf 118207768879251) (lf 118207768879251)) (lf 17114325167) (lf 9298167940976811344028) (lf 139105067180253)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 119310502125765) (lf 107598678058756990325784612) (lf 3490073)) (node (lf 7046766629) (lf 14027399313) (lf 68726792478821) (lf 3211615))) (node (node (node (lf 1433759) (lf 85772107743256) (lf 1433759) (lf 1433759)) (lf 12819161239) (lf 1008925627771322520) (lf 8389566565)) (node (node (lf 84122774184073) (lf 123157785346106) (lf 84122774184073) (lf 84122774184073)) (lf 1153025970829394080) (lf 140202833862871) (lf 140204578693311)) (node (node (lf 15100813471) (lf 138553901154406) (lf 15100813471) (lf 15100813471)) (lf 1695949) (lf 108203214782563847118798886) (lf 3522857)) (node (lf 32438613270563) (lf 1744981) (lf 139104127590605) (lf 3424615)))) (node (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (lf 130304812884133) (lf 103367511432038939215151174) (lf 16040960177)) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (lf 33539064438813) (lf 51133398294557) (lf 2056315)) (node (node (lf 981871590655615122) (lf 16913031292) (lf 981871590655615122) (lf 981871590655615122)) (lf 97926681079912863791333380) (lf 123709890961617) (lf 2105569)) (node (lf 55528357404707) (lf 14832771277) (lf 57731273269289) (lf 3490121))) (node (node (node (lf 79791760605864921497911300) (lf 10470088732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 48934106603545) (lf 1153052362329948336)) (node (node (lf 14295408787) (lf 11274936360) (lf 14295408787) (lf 14295408787)) (lf 16980091053) (lf 139103053766813) (lf 16846250171)) (node (node (lf 8117414157133615890572) (lf 15033172047) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8486430125394151096454) (lf 15772459235) (lf 3178761)) (node (lf 96218610196643) (lf 1958095) (lf 1925227) (lf 3473749))) (node (node (node (lf 112161730035853) (lf 14362001415) (lf 112161730035853) (lf 112161730035853)) (lf 11879653521) (lf 119311441764505) (lf 679987)) (node (node (lf 10671546515) (lf 117659287601196) (lf 10671546515) (lf 10671546515)) (lf 17114325151) (lf 1826911) (lf 1139548160517701820)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 119310502125705) (lf 130307497681061) (lf 3277083)) (node (lf 92919941079177) (lf 5839167571) (lf 68726792429613) (lf 3408225))) (node (node (node (lf 5435957257) (lf 10201096216) (lf 5435957257) (lf 5435957257)) (lf 16510337190) (lf 104576584825608357357961242) (lf 1040503)) (node (node (lf 119307280507017) (lf 139650460008506) (lf 119307280507017) (lf 119307280507017)) (lf 565315) (lf 140202699612319) (lf 9445881521099733975230)) (node (lf 10805780625) (lf 1794255) (lf 131407143526599) (lf 3178809)) (node (lf 837765199746654370) (lf 102762974726248130400632900) (lf 1957999) (lf 3441003)))) (node (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (lf 8707709974640019669132) (lf 122610110881991) (lf 17248936113)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (lf 1548475) (lf 53332555767837) (lf 8389615675)) (node (node (lf 1286173) (lf 13893173320) (lf 1286173) (lf 1286173)) (lf 125908377215173) (lf 123709622460577) (lf 3252619)) (node (lf 11342749859) (lf 13758931085) (lf 7047028777) (lf 3260747))) (node (node (node (lf 110512261243017) (lf 11543830572) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 5973401673) (lf 1007733)) (node (node (lf 14295474325) (lf 123156577386536) (lf 14295474325) (lf 14295474325)) (lf 69823216705567) (lf 139103322218701) (lf 70926889492573)) (node (node (lf 6375596059) (lf 15435874383) (lf 6375596059) (lf 6375596059)) (lf 48933166964805) (lf 15772442787) (lf 3260687)) (node (lf 127005338443943) (lf 12396576851988690042896) (lf 16846266603) (lf 3408215))) (node (node (node (lf 647215) (lf 15301640199) (lf 647215) (lf 647215)) (lf 3959840803) (lf 123709622493385) (lf 2023635)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (lf 17248542897) (lf 69825498701855) (lf 69826438225983)) (node (node (lf 53328528793629) (lf 139652339056726) (lf 53328528793629) (lf 53328528793629)) (lf 8560226109437932765320) (lf 1062977070778040516) (lf 3326241)) (node (lf 128104447385737) (lf 5839151123) (lf 16980484331) (lf 3375461))) (node (node (node (lf 11879456905) (lf 13892780056) (lf 11879456905) (lf 11879456905)) (lf 20938293272) (lf 14832853147) (lf 8523800663)) (node (node (lf 972865490711134356) (lf 1695939) (lf 972865490711134356) (lf 972865490711134356)) (lf 1614019) (lf 9371950412022486253726) (lf 2105473)) (node (lf 8264866511433774596240) (lf 1925339) (lf 9076870068535266394310) (lf 3359035)) (node (lf 1053944579064422562) (lf 102762974726246480931749908) (lf 16040943847) (lf 3359091))))) (node (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 119311307415701) (lf 17114718383)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550665754) (lf 16846119067) (lf 16577781975)) (node (node (lf 32437539397651) (lf 15033172035) (lf 32437539397651) (lf 32437539397651)) (lf 46734412161093) (lf 106390194929469984315408416) (lf 17249067261)) (node (lf 15235063971) (lf 7315529805) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 9076770979996205891734) (lf 17248919729)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (lf 16980091067) (lf 51132995575837) (lf 17114833147)) (node (node (lf 121506572230805) (lf 126457259802696) (lf 121506572230805) (lf 121506572230805)) (lf 1026937276964839618) (lf 9445746396616225063072) (lf 3416479)) (node (lf 15369314469) (lf 663631) (lf 15638257833) (lf 3260753))) (node (node (node (lf 24740957921293) (lf 13422362631) (lf 24740957921293) (lf 24740957921293)) (lf 11879702697) (lf 5973385289) (lf 974931)) (node (node (lf 10256777031044682629126) (lf 102266124582956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1564847) (lf 139103053652125) (lf 114852565098911132447113276)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 99135754527523827993837576) (lf 107598678076773038304280644) (lf 3326231)) (node (lf 8486285992611741450374) (lf 15101206733) (lf 16846250155) (lf 3359067))) (node (node (node (lf 1695889) (lf 16912539772) (lf 1695889) (lf 1695889)) (lf 1540244) (lf 1008925627905638552) (lf 1024117)) (node (node (lf 5972959257) (lf 13893058618) (lf 5972959257) (lf 5972959257)) (lf 104466222547104) (lf 123710025195735) (lf 115457138711701987074490430)) (node (node (lf 10805829789) (lf 126459138850916) (lf 10805829789) (lf 10805829789)) (lf 745551) (lf 1892455) (lf 3211559)) (node (lf 1044931881915941000) (lf 14698602707) (lf 16980484301) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (lf 130303739125925) (lf 990909030104334484) (lf 9372022478413690945710)) (node (node (lf 82814444134824463330082835) (lf 94568469331996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1126004373065261210) (lf 68725987057755) (lf 1056857)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 55531042086981) (lf 123710025179345) (lf 17249050849)) (node (lf 1351717) (lf 7315628109) (lf 57731273498665) (lf 3375433))) (node (node (node (lf 40133852209157) (lf 10200743943) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 53332287348821) (lf 1153052362330144976)) (node (node (lf 10268876947) (lf 11274838056) (lf 10268876947) (lf 10268876947)) (lf 2072765) (lf 123709890978005) (lf 17114816747)) (node (node (lf 6936696433977169445004) (lf 14228774996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 98531217785703672605851654) (lf 6778806307) (lf 3522821)) (node (lf 56627600613411) (lf 1712335) (lf 128108474212521) (lf 3375445))) (node (node (node (lf 112711552868493) (lf 1695879) (lf 112711552868493) (lf 112711552868493)) (lf 11879686313) (lf 5973286937) (lf 1007667)) (node (node (lf 10671562903) (lf 11543371820) (lf 10671562903) (lf 10671562903)) (lf 17114325151) (lf 9298167940976811278492) (lf 1153060609606910172)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 110514274869385) (lf 107598678076771388835266596) (lf 3522841)) (node (lf 7046832169) (lf 15101206673) (lf 59930565189677) (lf 3244383))) (node (node (node (lf 1695919) (lf 92369177608216) (lf 1695919) (lf 1695919)) (lf 16577454247) (lf 6376104027) (lf 8389566549)) (node (node (lf 119307280507029) (lf 125356808634426) (lf 119307280507029) (lf 119307280507029)) (lf 140750240481440) (lf 123710025162911) (lf 140203773386943)) (node (node (lf 10805813401) (lf 139653412798566) (lf 10805813401) (lf 10805813401)) (lf 1679555) (lf 108203214755541699262988326) (lf 3457325)) (node (lf 58827831877675) (lf 51132995625029) (lf 139104127590573) (lf 3457383)))) (node (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (lf 6936768500368374268044) (lf 103367511432038939215151126) (lf 17248936169)) (node (node (lf 10403111059) (lf 109961632350236) (lf 10403111059) (lf 10403111059)) (lf 68723570860077) (lf 68725718605853) (lf 8523849851)) (node (node (lf 981886983952629915) (lf 17046683715) (lf 981886983952629915) (lf 981886983952629915)) (lf 97926681115943859833552900) (lf 141302345474265) (lf 3187075)) (node (lf 55528357437477) (lf 15906513101) (lf 7047258185) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 11274616839) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 53332287348809) (lf 1153052362061512880)) (node (node (lf 10537345173) (lf 13892911144) (lf 10537345173) (lf 10537345173)) (lf 16980091037) (lf 123709890928845) (lf 16846119099)) (node (node (lf 4228128799) (lf 15034081376) (lf 4228128799) (lf 4228128799)) (lf 8486466157489704943750) (lf 15369789603) (lf 3227913)) (node (lf 11342766243) (lf 1712209) (lf 109412288176133265261609002) (lf 3490133))) (node (node (node (lf 385041) (lf 14362402902) (lf 385041) (lf 385041)) (lf 1450153) (lf 123709622509769) (lf 111830139851395718072385586)) (node (node (lf 14429642899) (lf 123156845821996) (lf 14429642899) (lf 14429642899)) (lf 12819341489) (lf 53332690034775) (lf 1153060608667254972)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128107668906181) (lf 130307766132901) (lf 3522845)) (node (lf 128104447402149) (lf 6107603027) (lf 59930162339885) (lf 3440993))) (node (node (node (lf 5436088337) (lf 13087473688) (lf 5436088337) (lf 5436088337)) (lf 16510337174) (lf 14967087323) (lf 974951)) (node (node (lf 88520954912905) (lf 13422362691) (lf 88520954912905) (lf 88520954912905)) (lf 581699) (lf 140202699579551) (lf 9445881521099197104318)) (node (lf 123705863905425) (lf 1925327) (lf 127008828350631) (lf 3277113)) (node (lf 1053937981860438178) (lf 102762089264516544363790356) (lf 69826438324327) (lf 3211631)))) (node (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (lf 8707709976289488437388) (lf 119311441649815) (lf 16040730801)) (node (node (lf 15944596496403) (lf 117658213859356) (lf 15944596496403) (lf 15944596496403)) (lf 12685107373) (lf 68725987057741) (lf 8523833435)) (node (node (lf 85835946946058649289785356) (lf 116561655005256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 125908377247941) (lf 9445746397716005191888) (lf 3285391)) (node (lf 125905424130211) (lf 15906611405) (lf 15638257893) (lf 3342667))) (node (node (node (lf 756688309946753158) (lf 12483354682) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189365801) (lf 5973401625) (lf 958563)) (node (node (lf 954848893111279762) (lf 125355600674856) (lf 954848893111279762) (lf 954848893111279762)) (lf 1564859) (lf 123709890863261) (lf 114852675792889672658419804)) (node (node (lf 4228112407) (lf 15436734566) (lf 4228112407) (lf 4228112407)) (lf 57729259987013) (lf 8634112179769926238370) (lf 3326223)) (node (lf 15503532199) (lf 12396644407632502292496) (lf 15906726059) (lf 3424599))) (node (node (node (lf 9961593105864873607174) (lf 15301927012) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 123709622493337) (lf 2056419)) (node (node (lf 1677910037) (lf 139649520484396) (lf 1677910037) (lf 1677910037)) (lf 17248542881) (lf 69825364451415) (lf 115457138711704186634747998)) (node (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 8560262138234951729288) (lf 1062977070778040484) (lf 3359011)) (node (lf 792726454291169416) (lf 102157552558725185994768402) (lf 15906726061) (lf 3391845))) (node (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 1531963) (lf 14967070931) (lf 7986798679)) (node (node (lf 972861642219094152) (lf 14227767363) (lf 972861642219094152) (lf 972861642219094152)) (lf 1630403) (lf 1843297) (lf 8658083965)) (node (lf 1335331) (lf 1053962173398220994) (lf 9076870068535266394278) (lf 3391803)) (node (lf 1417261) (lf 102762974726248130400518164) (lf 17114718443) (lf 3391859))))) (node (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 94905178124558541550600218) (lf 9224371956933029675162) (lf 2023655)) (node (node (lf 50031738724379) (lf 15033983072) (lf 50031738724379) (lf 50031738724379)) (lf 55530505183301) (lf 123710025212121) (lf 17249067261)) (node (lf 11476983971) (lf 6241755205) (lf 1908841) (lf 3211591))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 9076798002144061472918) (lf 15906513073)) (node (node (lf 46730922074117) (lf 139648446742556) (lf 46730922074117) (lf 46730922074117)) (lf 139100906021037) (lf 68725718556701) (lf 16980599019)) (node (node (lf 121506840682645) (lf 138551887888456) (lf 121506840682645) (lf 121506840682645)) (lf 1630279) (lf 1859683) (lf 3449251)) (node (lf 15369347237) (lf 647239) (lf 128108608430249) (lf 3342673))) (node (node (node (lf 24740957888517) (lf 13422878792) (lf 24740957888517) (lf 24740957888517)) (lf 11879702697) (lf 5973385241) (lf 974899)) (node (node (lf 87421443301523) (lf 11543273516) (lf 87421443301523) (lf 87421443301523)) (lf 1564831) (lf 9298167940976811344076) (lf 114852675792886373586534460)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 99135754527527676485877768) (lf 107598678076773038304280612) (lf 3408153)) (node (lf 1384489) (lf 15101206729) (lf 9224444023324234498218) (lf 3391835))) (node (node (node (lf 1302663) (lf 17046683655) (lf 1302663) (lf 1302663)) (lf 1343636) (lf 977398781112287384) (lf 958565)) (node (node (lf 84628054144109948558278664) (lf 116560715481146) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 140750240579760) (lf 140202833862875) (lf 115457101795695841518534718)) (node (node (lf 10805829785) (lf 138553766936676) (lf 10805829785) (lf 10805829785)) (lf 876623) (lf 61029808365639) (lf 3326247)) (node (lf 1400875) (lf 14430134419) (lf 16980484269) (lf 3359079)))) (node (node (node (node (lf 106663500726406) (lf 3187075) (lf 106663500726406) (lf 106663500726406)) (lf 130304812884139) (lf 990910679573102740) (lf 17248936173)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (lf 1126003273486385306) (lf 53332555816989) (lf 860249)) (node (node (lf 120409073868947) (lf 15436636262) (lf 120409073868947) (lf 120409073868947)) (lf 55530505150469) (lf 123710025179297) (lf 2105597)) (node (lf 24741763391523) (lf 100344827939109294114897932) (lf 7047274569) (lf 3408201))) (node (node (node (lf 40134926016521) (lf 10201653272) (lf 40134926016521) (lf 40134926016521)) (lf 11745452199) (lf 48934106603593) (lf 1153052362330144944)) (node (node (lf 117108257235091) (lf 13087604776) (lf 117108257235091) (lf 117108257235091)) (lf 16980091053) (lf 139103322218715) (lf 17114816731)) (node (node (lf 8117414157133615939732) (lf 14362001487) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 127008023060679) (lf 6913024035) (lf 3547567)) (node (lf 56628003282983) (lf 1695943) (lf 15638012073) (lf 3391829))) (node (node (node (lf 112160656195725) (lf 14227767303) (lf 112160656195725) (lf 112160656195725)) (lf 11879686289) (lf 123709622509781) (lf 811091)) (node (node (lf 118208171548823) (lf 13892943916) (lf 118208171548823) (lf 118208171548823)) (lf 17114325179) (lf 9298154428528259072156) (lf 1153060609606910140)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 119311039013063) (lf 107598678076773038304034852) (lf 3195163)) (node (lf 89464347790445215167578120) (lf 8265082710607389065360) (lf 68726792478765) (lf 3318163))) (node (node (node (lf 927837191354318982) (lf 94568200896536) (lf 927837191354318982) (lf 927837191354318982)) (lf 16577454231) (lf 6376087579) (lf 7852564565)) (node (node (lf 88520954929289) (lf 126456320278586) (lf 88520954929289) (lf 88520954929289)) (lf 140750106263712) (lf 140202833862815) (lf 9445881521099734106334)) (node (node (lf 10805813393) (lf 139654889193596) (lf 10805813393) (lf 10805813393)) (lf 1794253) (lf 108203214782563847118569510) (lf 3522861)) (node (lf 96218878664867) (lf 46734814781461) (lf 139104127393965) (lf 3506535)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3416479) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707709976289488486564) (lf 103367511405016791359471638) (lf 16040927441)) (node (node (lf 14161207443) (lf 10469629980) (lf 14161207443) (lf 14161207443)) (lf 68723570860061) (lf 53332555767885) (lf 8389615723)) (node (node (lf 981886983818403986) (lf 17047249022) (lf 981886983818403986) (lf 981886983818403986)) (lf 117111747322053) (lf 123709890961569) (lf 3195139)) (node (lf 55528088969221) (lf 14832738501) (lf 7047258153) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 11275395112) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 6510288983) (lf 1153051262549885104)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (lf 1564735) (lf 139103322218709) (lf 9372081034554964132026)) (node (node (lf 6375612447) (lf 15301640271) (lf 6375612447) (lf 6375612447)) (lf 1646665) (lf 15772475619) (lf 3162383)) (node (lf 127004935774371) (lf 53331750395977) (lf 16040960235) (lf 3539285))) (node (node (node (lf 647185) (lf 15033171975) (lf 647185) (lf 647185)) (lf 11879653521) (lf 123709622509721) (lf 2056439)) (node (node (lf 14429708439) (lf 125355869110316) (lf 14429708439) (lf 14429708439)) (lf 12819341473) (lf 69825498701915) (lf 2089087)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 8560262142083443769540) (lf 128108474179749) (lf 3178785)) (node (lf 97318121824393) (lf 5704933395) (lf 68726792233005) (lf 3490145))) (node (node (node (lf 11879456909) (lf 109961363914776) (lf 11879456909) (lf 11879456909)) (lf 16510140566) (lf 14832853203) (lf 974935)) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (lf 680003) (lf 8265145767599913156766) (lf 9445881518900173848766)) (node (lf 15100813465) (lf 1794243) (lf 135805726941383) (lf 3309881)) (node (lf 1053944579064430763) (lf 102762974726248130400632852) (lf 69826438291503) (lf 3285391)))) (node (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (lf 1433647) (lf 9076798002144061571270) (lf 17248919785)) (node (node (lf 46730922074131) (lf 123155772080156) (lf 46730922074131) (lf 46730922074131)) (lf 12685107357) (lf 53332555702301) (lf 8523833403)) (node (node (lf 85837127663781805736280084) (lf 117661166649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 954875284611965122) (lf 9445746397716005191840) (lf 3293443)) (node (lf 11611185315) (lf 14832738445) (lf 128108608659657) (lf 3457357))) (node (node (node (lf 900803498022609030) (lf 1597447) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941055115281) (lf 53332287332425) (lf 958547)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 12819325103) (lf 139103322218653) (lf 114852675792889672658419772)) (node (node (lf 6375596055) (lf 16912449615) (lf 6375596055) (lf 6375596055)) (lf 57729796874309) (lf 1876069) (lf 3522835)) (node (lf 11745419427) (lf 123709085556937) (lf 16040943843) (lf 3473751))) (node (node (node (lf 1187975) (lf 15435874311) (lf 1187975) (lf 1187975)) (lf 12684927125) (lf 119311307448473) (lf 2056403)) (node (node (lf 2214797335) (lf 13087752250) (lf 2214797335) (lf 2214797335)) (lf 12685025441) (lf 69825364418591) (lf 115457138711704186634747966)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 8560262142083443769480) (lf 1044961022799544484) (lf 3424547)) (node (lf 1044931881915957412) (lf 14430150867) (lf 16980484325) (lf 3424613))) (node (node (node (lf 11879587985) (lf 117657945423896) (lf 11879587985) (lf 11879587985)) (lf 34638710399027) (lf 16846151899) (lf 17114783975)) (node (node (lf 972865490711134344) (lf 14228676692) (lf 972865490711134344) (lf 972865490711134344)) (lf 1728707) (lf 106390194929471084095537232) (lf 70927023841377)) (node (lf 87650737709102135901454371) (lf 1679437) (lf 8781695141208057757862) (lf 3350935)) (node (lf 59926403964965) (lf 119311307530437) (lf 16040943791) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x251c4b8c31b080d 0x10ac21b8449123e 0x101c18d892092e7 0x25cc4a989490876) (w 0x10dc4a449738856 0x112c43f4975928e 0x10ec4904977886e 0x112448f497992a6)) (q (w 0x14024bcc979086e 0xff226ac48f09aa 0x3a1fac3f50c7e 0x3a4bdc265015a) (w 0x60c0fa837986f2 0x16940de81e292fb 0x26060cd800e92ff 0x165c49281bd1161))) (q (q (w 0x205c40149838b12 0x1afa4c3c815130b 0x1a6c35f49898522 0x26361bd84ce9317) (w 0x177c4c7c2ad0d9d 0x1c643ff87989323 0xdf24c9c00306d2 0x1eba4cac4af0976)) (q (w 0x13041be4997902e 0x1fe43f049998962 0x267638d87189337 0x204439c499f8006) (w 0x2686001805d0e2e 0x47c02381050206 0x61429e49a38246 0x269600481a8830b)))) (q (q (q (w 0x95c0f2807d0c6d 0x23c13b49a78b56 0x26ae00781c51353 0x1f6c3f3c8230fcd) (w 0xb9a4d7c56b135b 0x6944d349b1855a 0x26d640b88149367 0x87410c818303f5)) (q (w 0x1cae39587b4936f 0x26e62f181a70ab9 0x1ba4ddc30307f1 0x14024dec16b02f2) (w 0x1c8c39e49bf8942 0x12c10e472380ba 0x270605d82688e7b 0xcc39b880f0e65))) (q (q (w 0x59c176473380ba 0x1fec32a49c384aa 0x271e0ba806e938b 0x247a4e4c4a70d81) (w 0xf8c20449cb8862 0x204a4e7c0af139b 0xf7c20f49d19046 0x275621e891e93a7)) (q (w 0x209c4ebc8070f79 0x276e26986dc93b3 0x14024eec1a1001d 0x1f9c40049df89b2) (w 0x20124f1c56b13c3 0x208c41049e5900e 0x1fae40387ea9043 0x10924f3c0b304c9))))) (q (q (q (q (w 0x205c3e949e987be 0x27b628089eb902a 0x1b3a3ebc7d90fad 0xffc2af49ef8d4a) (w 0x53c06c43ff8cc2 0x13324f8c27304ee 0x20443cb49f386f6 0x27d602e83690e72)) (q (w 0x44a4fbc0b904c9 0x14ec33149f9829a 0x20843e849fb8d4e 0x1d024ffc6dd13fb) (w 0x95431a4741901e 0x16b40d281e09403 0x2e422f80fc9407 0x281e12a81e2940b))) (q (q (w 0x18ba504c1771175 0x20f40074a0b84aa 0x201c3ef48df91be 0x28361f180988fbf) (w 0x248a507c661080d 0x19bc32a4a11834a 0x23fc0074a1387a6 0x28560d188d691ff)) (q (w 0x3f250bc9971005 0x77250cc45f015e 0x99250dc24b0346 0xab41324a1d815a) (w 0x28860598a0c943f 0xff23a7c8110e9d 0x16021fec49b0882 0x2b44ee4a23865e)))) (q (q (q (w 0x18da4eec26304ca 0xfe2512c3c70e26 0x1c9c3ea4a2787a6 0xd741c883248e4f) (w 0xf842044a2986be 0x28b62f386ce9457 0x28be14c829311e1 0x25ec518c19b04c5)) (q (w 0x28ce40b87dc92f7 0x1f7251ac24500dd 0xab44bd4985930a 0x206c3fc876c92f7) (w 0x1d5639787548edb 0x28de12281b903c5 0x1ba51cc2c504e1 0x28f61158a3b828a))) (q (q (w 0x9c251fc7d91039 0x6e451c4a41836a 0x1f843fc87b29487 0x291e160806e948b) (w 0x85410b83a1009d 0xbec17e835c809f 0x1bc2525c00f1493 0x152a526c2c90d06)) (q (w 0x772527c5290b12 0x6d413b4a51836a 0x295618d855e94a7 0x295e12581a303c9) (w 0x206a52cc71105dd 0x1db435f4a5b8ff2 0x195c146476d840e 0x1a6c3604a5d84ea)))))) (q (q (q (q (q (w 0x29861f1840a94bf 0x1a54531c5d30d7d 0xcbc342842494cb 0x29a6401869094cf) (w 0x1fdc3c54a6b8e4a 0x29b630086f08f17 0x21fa537c2b304c5 0x19d433b8885065e)) (q (w 0xe641cb86cc94e3 0x1a0c169827494e7 0x29de0cf8a6e94eb 0x156a53cc19f04d1) (w 0x7c410b4a7b8a62 0x29fe0dc806e94fb 0x792540c2bd04e9 0x1ba541c1e30302))) (q (q (w 0x204a542c2cb059a 0x11842924a879042 0x1aa41be4a89878e 0x1492546c6a71517) (w 0x2c44c043bf877e 0x9d2547c26504c6 0x13643704a91859e 0x291e15f8a469527)) (q (w 0x2a3a54ac1a504cd 0x1e5c1b44a8f856a 0x2a6629a855c952f 0x27ba54dc32f0851) (w 0x1a2413a49ef8e0e 0x2a7e18d855a953b 0x1ec252cc17714b1 0x2a8640c87b1900e)))) (q (q (q (w 0x2a8e30282470c69 0x1b82552c70d1291 0xa0a323c6470c9a 0x19043714aa78d3e) (w 0x1cc1a146e38dca 0xf4c20a4073868a 0x176c2f28a8a8dcb 0x1afa545c6d50da2)) (q (w 0x14a42a34aa98d2a 0xcbc2124aab8cce 0xfb42a24aad81a2 0x1e541b44aaf8caa) (w 0x8b403747158e2a 0xf2c037422d80fe 0x964124806e8f2b 0x29b63528a6c9563))) (q (q (w 0x15f2559c65d0de1 0x156a55ac601037a 0x1dea55bc5d90a66 0x33403749d193a2) (w 0x13941f2841e9573 0x17ec29b857a9577 0x2afe2ed862c957b 0x2ac416684ef0ded)) (q (w 0x2b06300867f0c6a 0x14c418d859f0abd 0x2b1615686d09587 0x101a4f7c2ad13dd) (w 0x1fc0374ac7863a 0x1afa565c1471593 0xa6c1314acd930e 0x5cc12982ec959f))))) (q (q (q (q (w 0x24423d811295a3 0x2b5615e828c95a7 0x2a3256bc8230f71 0x2b6654586cf072e) (w 0xa2435a81490225 0x19ac53246b58516 0x151c32486be94cb 0xcbc2cf858095b7)) (q (w 0x9da56ec5310d0a 0x9e44448adf81a2 0x271e0b489c695c3 0x2b8e36286490a8d) (w 0x1e6a572c1ab0ad9 0x1f2438ec3690e3a 0x1f260da82728f37 0x26540bb8461077d))) (q (q (w 0x26562d78636877f 0x18da573c0ef03b9 0x19d44b64ae984aa 0x2bb6068827495d7) (w 0x289a577c30907e9 0x10fc5774a278612 0x152c32783f895e3 0x2bd624d8af095e7)) (q (w 0x1fea57bc0d10849 0xfe450987ad1046 0x284e29483d30cfa 0x2bca57cc5290a89) (w 0x2bee33787af0fba 0x122434886fb0da9 0x2bf61fc83f50c8a 0x3340748ab105dd)))) (q (q (q (w 0x2b4007818104ee 0x1a4413c86fb1112 0x1ca43f0854b0c86 0x1c944018afd0f66) (w 0x195c0c6825f15f6 0x179404d866f10d2 0x1a9448b8945151a 0x2bf615682628e53)) (q (w 0x1a942c388c30e52 0x2bfe2e689928e53 0x2bf44c081d51351 0x21a448b86570e52) (w 0xda2394c2650d4a 0x124c38d87998f32 0x14b400183f30e32 0x2a4050864f0a56))) (q (q (w 0x1ebc3378afb0a96 0xab439447198fba 0x11aa38dc309088a 0x256c1778425137a) (w 0x15b434883290df6 0x25b419986750a52 0x1fa40d581bd03a2 0x23c39282771486)) (q (w 0x98c0c689810e32 0x195c156897b04ca 0x245443389430cbe 0xfac4a28a8d06fe) (w 0x1114184866f066e 0x245c4348a8f114e 0x2bfc55747298d4a 0x193c32983d507ae))))))) (q (q (q (q (q (q (w 0xfd40cc81930c8a 0x29bc04d88dd07f2 0x1f7438c818d04ce 0x1cc439287fb0f5e) (w 0x229c39488011006 0x219c4a18693151e 0x2a341bf8869122a 0x19bc3528917128a)) (q (w 0x9da1bfc4450612 0xca44b6471981aa 0x19dc1e98581082e 0x9dc4ad8331017e) (w 0x1c940c087bb15c2 0x26c0568afb001e 0xab41318265031a 0xdfc46182791112))) (q (q (w 0x245c32e8657088a 0xcdc352894510d2 0xdfe2ca871b0612 0x277438dc2791111) (w 0x6944618869122e 0x197436a83970ac2 0x2a341bf89690bd6 0x1ca63528917128a)) (q (w 0x1ca23eec59d0ab9 0xe6c2b04729855a 0x219e0d282628ff7 0x69444482791185) (w 0x1ca4364826313ba 0x21a448b837f12d2 0x16a42ad437f8d4a 0x19742f586c98632)))) (q (q (q (w 0x24a448b8945151a 0xefa394c6a506fe 0xe6456c43bf8e22 0x1a4419386fb06b2) (w 0x1c943dc8803082e 0xfdc3d687af0e62 0xf0c1df89630936 0x19dc21883d300de)) (q (w 0x33407680eb058a 0x9dc139895b017e 0x229c007818115c2 0x9e444480b5015a) (w 0x2a3443486a70cae 0xdfc4948917128a 0x1ca44b485970cde 0x98c132809b0d4a))) (q (q (w 0x8cc13a43bf855a 0x2404789ab04ee 0x261455547258cae 0x1c3c31a47298d22) (w 0xb1c306806f0786 0x9d40de81d503a2 0x1a9c32b8a4304ee 0xdfc4948945151a)) (q (w 0x21a41318981011e 0xefc4618265122e 0x9ca1bfc2ad0d4a 0x32c04c43bf837a) (w 0x1cc605d82648787 0x15a23dcc2ad13ed 0xab454549158a52 0x245c1bf89511332))))) (q (q (q (q (w 0x25ee35289450d4e 0x1d3239cc73900b9 0x28fc3a5472f8e5e 0x1d3615482628e97) (w 0x14124c0ca5b0fc1 0x90c037499982ba 0xca42b6424f849e 0x26ae0da89f09353)) (q (w 0x1b144eecaa107ed 0xc2457c4a5b8cda 0x2a3632583f69517 0x2a3e336849907ed) (w 0xc241fc8a450a89 0x151a557c3d3085e 0x19443628ae19302 0x9ca57dc66b0c9a))) (q (q (w 0xaac1304aff8cae 0x2c0e2d589689603 0x1b02582c6b315a9 0x99a583ca8f1542) (w 0x1b12584c27103a6 0x1f8424487f91036 0x9d41198a3a8fc3 0xee41a34a3b84ee)) (q (w 0xf7c22884089617 0x2c3e32d8406961b 0x1b023cec79d06d1 0x2c4e34d8b118942) (w 0xfa58ac5c30c65 0x1ef207ac07901ea 0x18042bd47278e4e 0x1ffc39a47bd8cfe)))) (q (q (q (w 0x2c5e05f84168e6b 0x1e1258cc03b03c5 0x1c0c34847858ffe 0x1bfc3704b1b8cee) (w 0xe40f14b1d8d2a 0x7d2590c257163f 0x1a243314b238b86 0x14c4299860c964b)) (q (w 0x20f641e806e964f 0x132a594c5310f79 0x105a265c4d106de 0x192c1f944d187a6) (w 0x20643d78b2b8d82 0x20144018807102e 0x1ed451f86c68f5f 0x190c34585468f6b))) (q (q (w 0xecc1d686348d17 0x26361b8898c900b 0x1bd637b86570de9 0x200237bc0350109) (w 0x34407f4a3f95ae 0x2cbe13581dc965b 0x249251ac2531469 0xd5a598c8b10b22)) (q (w 0x2b02599c2fb05fa 0x164443b8885078e 0x21b4417887b0b36 0x22fa560c5870e16) (w 0x2cc6598859b0b1e 0x1ba59ac65f0ddd 0x276a59bc2c7058a 0xe4c1ab49db8be6)))))) (q (q (q (q (q (w 0x19cc5754b39872e 0x11dc23a841e95d7 0x2cf60a7806e9677 0x2cfe15b85f30dbd) (w 0x18dc1ce85b706f9 0x6e41394b418c6a 0x2d1606480f89687 0x9d413980cd14fd)) (q (w 0x2056535881494ff 0x152a535c3d307ed 0x18ca1f7c64f07de 0x133a5a3c5fd0bba) (w 0x180431a4b498236 0xb0c1754b4b8b46 0xc9617d8324969b 0x1b82599cb331681))) (q (q (w 0x11ec1464b418d2a 0x10c44a94b4f88f2 0x111c4404b518882 0x2acc3de4b538882) (w 0x1fdc39d4ab38c02 0x2d5605f80fa8e77 0x109a5abc6950d81 0x148a210c4210cb6)) (q (w 0x1bc2213c3b1075a 0x203c3ab4b598c0e 0x1740b087578e6e 0x1114220892096b7) (w 0x13fc19c841296bb 0x1d5e3ab805c8673 0xa7c558810d0519 0xfca5afc6b10586)))) (q (q (q (w 0x13744fa4b6187de 0x44c14644df89be 0xa7c5af8b4c96c7 0xe4c1ce8632969b) (w 0x2d964c386bc96bf 0x108241ec8e51079 0x27743604b6781a2 0x2dae302863296d3)) (q (w 0x8661ce839f0431 0x9d208bc091022d 0x21fa5b6c68901ae 0x20025b7c431088e) (w 0x20443fa4b719042 0xda61b485f90f2e 0x424001899d0ea1 0x1d461f480988bf3))) (q (q (w 0x1a423cbc8231389 0x35413a47f58b1e 0x271640c86c4933b 0x1dea51ec07f1479) (w 0x1364498477b9046 0x1c5e38b800296e7 0x15820f3c1e7154d 0x1ac437c4b758cb2)) (q (w 0x1c4c54446f98d06 0x1cee39d805c9513 0x1a145bbc32f0af5 0xb2438582ec96f3) (w 0x2df654686c096f7 0xbb25bfc5290ad5 0x2b4a5c0c2c90e12 0x8c07a4125824a))))) (q (q (q (q (w 0x2b4e1188b2281eb 0xcca021c0230085 0xecc306433385fa 0xcc617e83308c1b) (w 0x13da19ac2fd0669 0xec427d44f78762 0x14f6180853c89f7 0xc8a0c2c3010309)) (q (w 0xbec190432385f6 0x13e61d884f88643 0x7124bacb5112e9 0x9406c41c5804e) (w 0xf3e1d683ce81b3 0xf201fc023007d 0x8c020403d8046 0xc7e17d831e8083))) (q (q (w 0x8b2565c3b11595 0xb3c37c422d8766 0x2c8e1d98b268df3 0xef2062c01d0189) (w 0x8419543bd874a 0xcb6010832c8657 0xc52019c01b0065 0xea4270431585e6)) (q (w 0x138e1d484e289c3 0xeea189c2f30625 0xbdc1ee43bb874a 0x30e00e80c287bb) (w 0x260a0d8c01f0361 0x199c52749838b2a 0x280e01d8a02949f 0x2a22555c5891555)))) (q (q (q (w 0x16bc5904a8982ee 0xff633483fc9643 0x1a2a58dc4371635 0x18fc1f7468b8cce) (w 0x6e00d873287df 0x28a2399cb5112e5 0xbec56c49739492 0x29263378aae9453)) (q (w 0x1eba1b4c3ab06d1 0x19bc57947af8cda 0x284e3378a12955f 0x2cca392c00b0e49) (w 0x10d419c4ad9900a 0x268e14989a28673 0xa390c7210005 0x1cb400b40038e3e))) (q (q (w 0x17639b805c802f 0x5fa046c73f0119 0x1d740bf471f8ebe 0x5fe3b0817e8e5b) (w 0xf721c7c79f071d 0x1ea41ee47378f56 0x1cfe3e3847287bb 0x16d2239c7c508e5)) (q (w 0x1fcc2da475d8fe2 0x19563fe86548b6b 0x11ca396c8230e59 0x208c3ae44739046) (w 0x1d7e3fc87908ebb 0xe3a3b0c7f90fd9 0x1f643c9438f8ff2 0x1e4e3ec87c08f23)))))))) (q (q (q (q (q (q (q (w 0x1cfa3bec8170ef9 0x205c32a473f902e 0x1c7e403871e8cab 0x1daa3b7c7810edd) (w 0x1e0400b476b8f02 0x2363c0808c802f 0x1d8a0bfc78102fd 0x203c02e4763901e)) (q (w 0x1c5e408871680bb 0x1e223c0c811152d 0x1ffc1ee47898ffe 0x1e7e3fb87a487bb) (w 0x1d12001c7cf0005 0x1dfc3ad47458efe 0x1d9e3bf87668eb7 0x1c823bcc77f0ef1))) (q (q (w 0xc0400747218efe 0xbee17d800e8603 0x3a1b6c36d001d 0xbc400742ff85fe) (w 0xbf617e800e85e3 0x3a1bbc377001d 0x23e4007477f907e 0x1ea647d800e8f4b)) (q (w 0x3a3d5c8f7001d 0x22bc00747c19192 0x1f1e48b800e8f8b 0x3a3e7c90b001d) (w 0x243c00747d99126 0x1fc6481800e8fdb 0x3a3f9c875001d 0x241c00747f79226)))) (q (q (q (w 0x2e005837c801f 0xdf2006c00d06f9 0xbd4195437d9086 0xcb617a832c8657) (w 0xcb2195c3a70655 0x21343d4432d874e 0xcce1d783328f53 0xcd2198c3af0661)) (q (w 0x21041784335875e 0xbf601482fc85e3 0x1e9200cc0190efd 0x21341be477f9096) (w 0x1e9642387aa86fb 0x1f123d5c83b0f81 0x21a43e347c1906e 0x1f1e42e87ce8f8b))) (q (q (w 0x1fb23e7c8330fb1 0x21543f847d990c2 0x1fc642888fe8fdb 0x1fda3f9c82f0fe5) (w 0x216400747f790ca 0x1fe63328b1a801f 0x2d32392c0050e49 0xbec20647fd8e12)) (q (w 0x201e00587f08fff 0x160a087c10f06ed 0x102a2bfc57f0cb2 0x43414445838cbe) (w 0x1e5a144ca4700de 0x1ac4145480f8a5a 0x2bac0e087c49023 0xe6420648178ce6))))) (q (q (q (q (w 0x2bc1e14823873a 0xdc1e580848787 0x20fe29986629067 0x108421186850665) (w 0x112c22488769087 0x22042268920908f 0x113443f484d908e 0x275443b48518876)) (q (w 0x1134494485190a2 0x10dc49848759112 0x254c21e88809127 0x112c3f948af92ee) (w 0x10f43f648c9801e 0x112449a48f78fe6 0x224c49a48f99236 0x24d4225887a9127))) (q (q (w 0xa2c0f881c491f7 0x9c413a86570d0e 0x240e12582e491ff 0x90c12780cd11fd) (w 0xaf414e890305ca 0x25742cb88ba8487 0x15741cc831e9207 0x7a44d049078abe)) (q (w 0x201e00688069217 0x243e006800b0f9d 0x244e006800b11bd 0x245e006800b0fe5) (w 0x2686005800d0f55 0x98a4eac0b104c9 0xf5c1fb4a97833e 0x2c6e00587c695e7)))) (q (q (q (w 0x268646785e51341 0x8fe11f8045040d 0x14be0f5852f0e59 0x1cb626b84db13e9) (w 0x2c9e15785e70da9 0x104a549c67b1525 0x2a4a4ecc6dd13b2 0x8cc0e24b338d3e)) (q (w 0xfda5a6c27504ee 0x2d4622180a50936 0x53c5c1c08f01b1 0x151a5c2c27304ee) (w 0x1f942a54b87832a 0x2e26519878e8fcb 0x2e2e1dd87150f41 0x257c4ab83d316a1))) (q (q (w 0xba4163824e971b 0xad43684b8f85de 0x46409880bc9723 0x13602689b68263) (w 0xfda5c9c2bb0dc1 0x2ac25cac3d50916 0xabc5c74b97858e 0x3400587c0971f)) (q (w 0x136c5c94b99916a 0xea436e4b9b8d3e 0x4dc3704b9d8756 0x4fc5c94137826a) (w 0x135c239413f8d3e 0x1382239c3d50916 0x1c1c4a144e18f96 0xe941d485028f97)))))) (q (q (q (q (q (w 0x96c40783129727 0x1e7438a87210f06 0xbfc18086628627 0x1c143868962901f) (w 0x2e7e1dd85048e1b 0x1fca245c48b0a01 0x5842824ba18162 0x1a9c35489169747)) (q (w 0x6442a3491790f6 0x2e9e13c8870974b 0x1b925d4c3c70a41 0x3458d4bab8cee) (w 0x148258dc9390bca 0x177c58d4bad878a 0x1b362ef86cc9637 0x4c25d7c3030ac1))) (q (q (w 0x245c2f581a90012 0x1b4413180770d52 0x2e3c13282c7166e 0x20bc36a82ef05d2) (w 0x1c3c13c82ad10f6 0x4c6496880680ef 0x21f2403c4d30dc1 0x2c3fb4bb184f2)) (q (w 0x9d25d9c941001a 0x2ede3418bb58592 0x1a0c5dcc2c904e5 0x2ef62d4831e9777) (w 0x2ac25dfc5350ac1 0x2e5c1744bc196da 0x1cf459b4b9785de 0x2f0e13c88868e7b)))) (q (q (q (w 0x1a1454d407780ee 0x2f1638788c09537 0x17942ed86a91731 0x2f1e1568ac50daa) (w 0x198a5e2c8c1178a 0x1a1c13a4bc987ca 0x2f1e3878bc69797 0x27d203bc0771789)) (q (w 0x2f1649b890910b6 0x2e924ddc09b1375 0xbcc1f94ba58a5a 0xea427f4bcd85ee) (w 0x2c44464bcf874a 0x98c0d381a10f56 0x8441724bd184ca 0x2c400742119602))) (q (q (w 0xaa44464bd3913e 0x1e6c2554bd58556 0x1e6e226891c8957 0x8460258b370421) (w 0x4ca5ebc3d507e5 0x1c4c44042118422 0x199435e8bd98932 0x2f6e40189b50d36)) (q (w 0x1724128873d05c9 0x8445d0819f17b6 0xa5414b886f10d6 0x84643d882f0522) (w 0x26d41088bd90d81 0x84634d86651006 0x2d4c44486730d21 0x1d3239ec7130e12))))) (q (q (q (q (w 0x84439e4ba1834e 0x1dc13c887d0cca 0x14e40e0857c8423 0x2f662d1873d8d0e) (w 0x27d2108c211174d 0x267a5edc8311122 0x1bba5eec7990a5a 0x15b25efc5fd0d5a)) (q (w 0x14ac2a24be18c9e 0x1a6c14b89c897c7 0x9741eb86549393 0xb245e08b808cab) (w 0x19cc33b888910fe 0x2f0643d882f0d22 0x272443582ab172d 0x19945e08803136a))) (q (q (w 0x2f0643d887d105e 0x2cdc139822905d9 0x13b41e4806f0d12 0x2dbc292851f10ee) (w 0x2f04215844516a6 0x9e4417887d10f6 0x2e1a108c0770422 0x8445d34bc18a56)) (q (w 0x2f9629889b88423 0x2f9e45180b10fb1 0x9925f4c5f30db9 0x18b25f5ca8f0136) (w 0x183c5bb4bed8692 0xc0c1e9855b10fe 0x99404d83f507ee 0x1b0440c87b10d0e)))) (q (q (q (w 0x1c4c5a988810932 0xa545cb85310cca 0x221429889b910de 0x20bc43d888310ee) (w 0x166c2cb858704f2 0x1dc34d82110b22 0x1ec41fa460f9762 0xc64005482f9032)) (q (w 0x2aec1ab85fb05f6 0x2b7419781c10af6 0x256c29883c708aa 0x2bac43489451252) (w 0x2aee33886730cee 0xf4c20b80bf1769 0xc9c538832f10fe 0x29c6220867f0f7a))) (q (q (w 0x27d2239c10708e5 0x8fc0f481ed0092 0x1db634d82050eda 0x2844cf81eb0e3d) (w 0xfcc05486530c9e 0x156c3cc830307fa 0x1db42e485d70b9e 0x7240e581cd08e6)) (q (w 0x29c444486731736 0x20b4439869b0882 0x21bc2cd887710f2 0x164444285311372) (w 0x129c2cb88830b0e 0x1dbc409882115ae 0x272440c87b1103e 0x2fc5e541c98cca))))))) (q (q (q (q (q (q (w 0x21fc15b83d3082a 0x134c21584551682 0x2ea455d88890a4a 0x22045608713078e) (w 0x204c56b88210392 0x2214155886b1392 0x199413c888310ee 0x166c2cb858700ee)) (q (w 0x183c14882110b22 0x26d436040779762 0x1de03b8ba68393 0x5660818159023d) (w 0x299a0e5c43314d5 0x1eaa0e6c0d507ce 0x2f42108c88d13aa 0x27fc27f43fd97aa))) (q (q (w 0x151432783f28c1f 0x1db615582648e3f 0xbba4dcc5d3170d 0x27224ffc2510552) (w 0x19b405284a7105e 0x19ec26c86dc905f 0x266c40d86be94d7 0x1bc240dc9b90ba6)) (q (w 0xaac44746098c12 0x2aee330840a94e3 0x27a2560c4eb13a5 0x2f025bbc68901a2) (w 0x70c55c4ba78b9a 0x2ae659b827304ea 0x1e2619587890f31 0x2ea60d182a304c5)))) (q (q (q (w 0x2ed6117818703e9 0x16645788a450a9d 0xcaa5e0c66f0612 0xf5c2b687170f0e) (w 0x157a195c64507a6 0x27744e44787834a 0x277633680a5094e 0x9825e5c45f0815)) (q (w 0x14c42c04bd1834a 0x2fc63c987ee97df 0x1b3c514865d0ab5 0xf7c3314a298bbe) (w 0x2fd6156886697e7 0xfca5fbc0b311bd 0x265c3dd4a45948a 0xf4c1fb841317f3))) (q (q (w 0x2ff635386ce97f7 0x2ffe0b7825305dd 0x209c209864b14d5 0x15a43f787eb0f26) (w 0x300e26c84fe9803 0x301635484b10da1 0x15a2603c3290ad1 0x30263ed85290fce)) (q (w 0x198a2a6c64f0a99 0x193c2b44c0b8a6e 0x303e1ef8406981b 0x15a4608c7e70f19) (w 0xf4c2094c138686 0x107620e8580982b 0x99a60bc1a314dd 0x196457b4c198172))))) (q (q (q (q (w 0x2d943484c1b8cc2 0x3076321864916cb 0x26fa393c7270825 0x27b43604c1f82ba) (w 0x2c1a610c69513db 0x1032583c3d30932 0x192435e4c238606 0x309e0a18274984b)) (q (w 0x30a637a815114e9 0x30ae1648ab10c32 0x13fa616c7610f65 0x55c17247278e4e) (w 0x1a643604c2f856e 0x196c2054c31891a 0x5b405b80fa9867 0x15145c48342986b))) (q (q (w 0x27c05387169713 0x172c0c88992986f 0x1b844fe85008323 0x110c24c850093fb) (w 0x308e2448c229873 0xfa3a4c99b0e91 0x174c4764c3b80c6 0x173c35f4c3d918a)) (q (w 0x27842b74c3f8d2e 0x29d60668a749883 0x18d2621c5fd1499 0x2f842094c45876a) (w 0x31260668274988f 0x19fc37781530de1 0xcbc5bb4c4b8c02 0x2ca62ce8b2896ef)))) (q (q (q (w 0x8b2008c0110629 0x1a0c17482e7184e 0x312c3ca4c4d8592 0xa4443347959696) (w 0x1c4c1e38634989f 0x314e0b2806e98a3 0x15f2063c0c701f1 0x77a62ac5fb0a6e)) (q (w 0x14dc5bc4c5784aa 0x5bc6294c598bf6 0x8542ee81fa98a7 0x16745f24215843a) (w 0x316e2ce8a7a97cb 0x3f262ec681083d 0x3fa62fc1010286 0xb2c3ca4c61819a))) (q (q (w 0x312c33f8a6d1562 0x1a1c55c4a6d8d4a 0x2b865708a649573 0x344344845313d1) (w 0x2f762958bdc98c7 0x319624784d70a01 0x319e1fc864f0a89 0x31a638482c905cd)) (q (w 0x121a635ca8d0d79 0xa12636c3e90122 0x6841314c6f8526 0x1fee1d087fa98e3) (w 0xecc3408b350851 0x2f2259ac3af0762 0x229a5e4c6af0d02 0x2b22639c8f3052e)))))) (q (q (q (q (q (w 0x1a1c0e24ac98282 0x31de3878a0098eb 0x3004324864f13b1 0xca433d843509b2) (w 0x226644c890e9803 0x574487c4d9137d 0xd4e1a98330937f 0x14c40ce82fd0b01)) (q (w 0x2c4634a8b1098f3 0x78263dc4a113d9 0x72a63ec1df00f6 0x2a1c5a04c7f894e) (w 0x320e02080fe9903 0x1612642c1c104ed 0x103a643c5370bf6 0x362644c0b708be))) (q (q (w 0xe40f24c8b8292 0x323e01d81e4991b 0xd5a648c0d304e9 0xdac1d683af064a) (w 0x32562db860c9927 0x1bca3a5c74b01cd 0x1bc54282ed028e 0xecc1d886ee992f)) (q (w 0x2cdc648806e9933 0x272633689c89923 0x1bc2583c66d160d 0x314a64dc2cb0c0a) (w 0xb2413982ed0372 0x327e15e82e6993b 0x3286011802703c5 0x102420380b305f5)))) (q (q (q (w 0x2fe65fc86e49947 0x329614f8c5305c9 0x72a653c3990649 0x2b5c4cb86e501ba) (w 0x37628087d10fa6 0x3725b4c66d16d1 0x37621c866d0932 0x38c06f8bf9151d)) (q (w 0xa3206ec3d301ba 0x2282547c6ab054a 0x2da25fcc7c70162 0x32ae0528ca9894e) (w 0x29425387b507ed 0xdec26447b58cda 0x37626c80dc995b 0x372657c19b0f89))) (q (q (w 0x276c20f40dd8cf6 0x7d24edc32f16f2 0x1bc1448149160a 0x6d4652824b04a6) (w 0xa7c13a82730372 0xe459b4149857a 0x2c16650827303c6 0x9da04ac0951915)) (q (w 0x1bfc06e4c8b837a 0x18ec36140dd8872 0x2f8420b46c38d8e 0xf8c047840c8d8f) (w 0x32862df866297c3 0x15b4652cbf1082d 0x32c633e86490c96 0x9ca659c18d04cd))))) (q (q (q (q (w 0x1b0a65ac1b905a2 0x574250850513d6 0x94013827693d7 0x10241cb8320996f) (w 0x26043614cb98816 0xc0c24485451977 0x2caa65ec40b0812 0xbfa595c997136a)) (q (w 0xf8c1338cbf8336 0x330e3378a8a9983 0x20643d887df0e3d 0x38420c4cc58d8a) (w 0x32b61b88cac81c3 0xf4c25380a514b5 0x16d60f685b4998f 0x332631b8c950c69))) (q (q (w 0x1b72665c5b70c6d 0x9ca666c6950dfe 0x264a667c277029e 0x26a2668c3070616) (w 0x140a4d4c58b0a52 0x35421443b98772 0x7b43ae4cd387ce 0x15fc30d81de8ebb)) (q (w 0x244d54cd5837a 0x335e14889ec9357 0x336629c81b70af9 0x314a66dc0a515e9) (w 0x337617382e9048a 0x337e15884c50da9 0x78663e803f03c1 0x338659b8b6d00dd)))) (q (q (q (w 0x338e031803f146d 0x27c2198c0290661 0x16845f749f1996e 0x33745ff8b3697df) (w 0x6f42d38b0497ff 0x135c3c44b058cb2 0x2c14511478989b2 0x3382511c1bd0b4e)) (q (w 0x1a1c5118253048a 0x25634480949447 0xfe2582c2bd04e5 0x94c6464cdd8612) (w 0x6f43438bee99cb 0x339e32c855c97df 0x2b5c3f38c0d082d 0xa3c0c181f4981b))) (q (q (w 0x162c2a342bf857e 0x2c3e24ce98a52 0x32675c945001a 0x1b12676c4ad096a) (w 0xc6c2054cef9302 0x33ce03e803c99e3 0x241a67ac0790081 0x26c07e4cf78cb2)) (q (w 0xd141fc80bf0056 0x2b5c3c8872b082e 0xc242a587db0fc6 0xf4c33785290b16) (w 0xfe21a2c42f0652 0x10bc184856d185a 0x14a433783d30652 0x12245228a8a985b))))))))) (q (q (q (q (q (q (q (q (w 0x195c36786d10b92 0x11d427d4a8b8612 0x33ee1568a2899f3 0xcca67ec1870389) (w 0xa419a43338052 0xa60148352866b 0x2c9a1a9c8e51225 0x177c62d49138e1e)) (q (w 0x31662d18c5898b7 0x1c62669c68919a5 0x179c4d047198d12 0xf0e1f383c29343) (w 0x1b225d5c4311755 0x14c43ee46c98bc2 0x2bde3448af68fbb 0x326a65ac6831969))) (q (q (w 0x162c6614c9b8e12 0x14be12d852e9987 0x26e2239c6a308e5 0x19fc55946a38cd6) (w 0x2ace1698c269373 0x26aa589c2971625 0x168463c49ab800e 0x2ab622c8aac984f)) (q (w 0xa2251dccb71475 0x225c5ed4289853e 0x29b63828a6c97b7 0x2c1a60ec63d1839) (w 0x146484b07885a 0x2cae3368b2a98f3 0x30323c4c3a90f11 0xea43964c0d8cfa)))) (q (q (q (w 0x276633d89d88e5b 0x137a40dc66b1035 0x19b463544df8752 0x319e3378c6698d7) (w 0xd12648c2f319a1 0x18a461543458cfa 0x33163368cc49857 0xcaa64bcc99192d)) (q (w 0x1a0c64e432b8c9e 0x276e34289da993b 0xc4a65ec66b1979 0x1e841dd431385e6) (w 0x13fc03a838100ba 0x4f41d5801d0a02 0xce454982270dca 0x1ec41f9881d0fae))) (q (q (w 0xf4c33d84d91032 0x2084535842d15ae 0x1bfc34a86c11026 0x15fa09ec4990cda) (w 0x2aca19cc3af0766 0x1a245564ab38d06 0x1e2617a8788955b 0x99217bc2f70655)) (q (w 0xd407c432b816a 0xc6c22f8aba99a3 0x5340964a9f953e 0x17a42ee8bb2829b) (w 0x2aee3c883428bd3 0x33fe2f085d91765 0x19fc2bd865d1499 0xde41bb86b69a03))))) (q (q (q (q (w 0x10bc5b44d03901e 0x312682c4a707a6 0x2cf2062c73b0e86 0xbbc174822b00f6) (w 0x176c367422b8046 0x2cf62ec855c8e87 0x15842ae83971779 0x174c1848cc4977b)) (q (w 0x342632e86f29a0f 0xbbc17482591509 0x1b8411386dc9a17 0x34362ed86d4844f) (w 0x319a687c49907e9 0x2d92688c309088a 0xa1a689c4990882 0x261c5324d1583d2))) (q (q (w 0x18d41ca862e9a2f 0x346e3588c9a9a33 0x2b12408c2c31021 0x27c5794d1d92f6) (w 0x27ce1b889f2813f 0x1b42579c02f1615 0x2a4a585c6cf073a 0x8840e74d1f8d2a)) (q (w 0x165c4a54221844a 0x1cac3b44d21916e 0x348e10782628ed3 0xdd40fd81f70306) (w 0x128444c41fb80da 0xdac0bb816d126a 0x246a692c37306ea 0x24b421584451926)))) (q (q (q (w 0x16745da83389927 0x348a693c3750bc6 0x24f469385f1041a 0x327a691c37506d6) (w 0x349e30f820f0412 0x9a4694c0b30f51 0x349e69381fa84d3 0x162468982691259)) (q (w 0x251449a86950cf2 0x201437d87090e26 0x83c49c866b1a4e 0x7c410682090bc6) (w 0x348c0fd89410b92 0x22644e0892c8413 0x1af414882990932 0xdcc1ba836b1552))) (q (q (w 0x23e43fa420d8d2a 0x164445a420f9236 0x201449682551a26 0x279410785a914aa) (w 0x1a5449a820d1032 0x954402420d8cf2 0x60c56742698b56 0x7ec10481f50feb)) (q (w 0x98a0fdc06d06ea 0x169419c4209854a 0x7d40c182088673 0xdd40fd85e703ee) (w 0x1134577406d80da 0x279c395887b125a 0x151c3d487e3143a 0x98c132818d0136)))))) (q (q (q (q (q (w 0x1b4424486671462 0x1ea20fdc91b0a52 0x28c41328277011e 0x16bc15681fb0cae) (w 0xecc3878c770b0e 0xce449e85c9075a 0x20163418c9883f7 0xdcc1ba81fb1635)) (q (w 0x16ac0d28c5683f7 0xdac0fd85f11383 0x75457e41fb86ea 0x95413486350be2) (w 0xdd41d6836b0766 0x6f449e426983f6 0x334c5b98c1e95df 0x6d415587a91132))) (q (q (w 0xec43d88fb04c6 0xdcc1ba83b106d6 0x2dce0d28935075e 0x2dcc1078cd51279) (w 0x206440e89e50fae 0x6940f28c4f1552 0x17c44a286650ce6 0x1c3c38487131282)) (q (w 0x17241d7837506d6 0x189630f86250df6 0x19943338b1b1281 0x24f25b9c37306ea) (w 0x19cc33a89451652 0x18941344c4f875e 0x24b20fdc8b503f6 0x98449a80bb0932)))) (q (q (q (w 0xa4414b88990e26 0x239434d86bd0d7e 0xdd41b581a31752 0x24e433585c906e6) (w 0x9a64da86fb0bc6 0x99a312c67515dd 0x16243488c931a52 0x24e40de81b5127a)) (q (w 0x9a440181a30c4a 0x17a433586fb0c3e 0x178c49c83730bce 0x31a2134c8b503f6) (w 0x2bbe37e89450552 0x24b464cc68913a5 0x10ac21d84451262 0xebc1d88aef0d22))) (q (q (w 0x16bc48d85870c4a 0x9341d983ad0c6a 0x2bbc4c482628c4b 0x2ea4472869b1313) (w 0x19ac3128803136a 0xecc1d6863503aa 0xb2437a4625849a 0xecc37e894511cb)) (q (w 0x20144a24aef8762 0x18925d4c6930d2a 0x17a445a85c904d2 0x178c49c83730bce) (w 0x2d4027426983f6 0x68c13081dd007e 0x1082027c0650522 0x109c498887b01de))))) (q (q (q (q (w 0x10ac21d844d03ba 0x2aac348820f031a 0x1afc40c87df13ca 0x2ea42d7891b009e) (w 0xec41d9863515de 0x19ac12683af075a 0xce449e85890cea 0xd4c37c8944809f)) (q (w 0xdac1d9869b0d2a 0x1961b983750762 0x187c12681a303bd 0x178c49c85c9009e) (w 0x17a445a806d04d2 0x13e0fd83730bce 0x226463889d50f51 0xdd41b582910532))) (q (q (w 0x5dc213406d86e6 0x9a65b3889283f7 0x21ec348842b03f6 0x2aa440c827913ca) (w 0xebc1d8859100da 0x7ec43d406d8dfa 0x14c4343857a8673 0xecc036893d084f)) (q (w 0x109a2f4cc4f075e 0x2262213c3af0766 0x1afc14882990e62 0x233c1b9837506d6) (w 0x1be663188fa8c4b 0x27943fc86911262 0x344c49686251032 0x24d4213893d0b22)))) (q (q (q (w 0x313c1d785e90e26 0x109e37e8695119e 0x25142f4c70911c9 0x25041d883b3084e) (w 0x13c2e485e30bbe 0x12dc28e442796e6 0xeb41d8842b1926 0x149c04d8a488c4b)) (q (w 0x24b448d893104ca 0x118422b82ad0af6 0x21ec34381fb08ba 0x2514380893504f2) (w 0x165c1d783b31a02 0x24c2398c6fb1272 0x118422b891b1492 0x1c0468e48fb83f6))) (q (q (w 0x24b447d89350992 0x99404d80b9016a 0xdac13c887b055a 0x23ee37d859706e6) (w 0x17c4398893d0a52 0xecc37d863504a2 0x17241ba83ad06d6 0x318c44947319272)) (q (w 0x200c43d86911926 0x19d45558a3304f2 0x292649c8597075e 0x1cf415681a904c5) (w 0x29a25d4c1c70766 0x2aac5248a330c4a 0x6545d4893d0cea 0x18d412888cf0be2))))))) (q (q (q (q (q (q (w 0xdd41d6836b0766 0x1cc449c85970b92 0x2ea60c6874c8c4b 0x274c4494c4f9492) (w 0x28cc40186910856 0x1a1c2bd85270a8e 0x24b4627893d1752 0x17c434a86731a26)) (q (w 0x1c3c4a289351282 0x1cc431287090e26 0xecc21389390b2e 0xebc1ba83b106d6) (w 0x109e5b9804f0b92 0x123464880870f51 0x151c2a786bd0a56 0x2ea451989b5174a))) (q (q (w 0x24d447c86911006 0xe8e48d88490746 0x1484692827910f5 0x200c4da86bd0912) (w 0x2bbc03283ad0762 0x9e421583388c4b 0x189631283398d22 0xe8e57780650746)) (q (w 0x1cc61d883b311c9 0x251433981c10745 0x2bbc31243a38e62 0x189639889450ce6) (w 0x1afc0c6829104c5 0x200c51989b50a8e 0x149c31288f90d22 0x168c34383a30b0a)))) (q (q (q (w 0x1942c383af0766 0x1cc44a2867315de 0x2aac0c689888747 0x21260328a33136a) (w 0x200c34886f91125 0x24d4689892d1092 0x200a37cc065075e 0x24f437c83391092)) (q (w 0x1cc44a286730746 0x25042f8858715de 0x13c2e4837506d6 0x109c30f862316e6) (w 0x3a421043a39272 0x994449842b05de 0x21ec19c8691055a 0x28cc401827911f6))) (q (q (w 0xebc1d885291556 0x1cc44a28673032a 0x24b424d8bc08df3 0x2d405c89351132) (w 0xab41328a590136 0xdd41b5827910f6 0x24f42d1891b06e6 0xe8c4d081950df2)) (q (w 0x13c2e4837306ea 0x187c311858716e6 0x16121d1c939084e 0x201459a865d04d6) (w 0x251449e89310dea 0x19c433986750cee 0x1be61d783b10766 0x1cc4312820d1289))))) (q (q (q (q (w 0x233c4a0893d15de 0x177c2ce85550aa2 0x161c30f83a30bc6 0x17240278b73084e) (w 0x1674036893c809f 0xaf4174406d8df2 0x22641a9816d041b 0xdac1488299052a)) (q (w 0x23e21a9c37306ea 0x1a442d1842b03f6 0x206429489e5127a 0x24e41a98a651036) (w 0x9444a288cf00da 0x18cc37c873115de 0x161c02783ad0766 0x1b6032827910f6))) (q (q (w 0x9943fc82911599 0x24b463180b91262 0x251449a86731a26 0x1b437d87090e26) (w 0x21ec2c383af00ca 0x3b40fd406d84f2 0x2e40c084c904ee 0x99432b87a9016a)) (q (w 0x1b3c36a8263143a 0xdcc1b5870f055a 0x12240e440ed809e 0x5dc19c85211006) (w 0x72637c83ad0762 0x22640fdc0b50ed9 0x26d45ab83398942 0x72449a820f1006)))) (q (q (q (w 0x24e42d4859d127a 0x251446783530ba6 0x1be43988aef04a2 0xeb41b583b30c66) (w 0x161c027837306ea 0x3b44a0806d00ca 0xce2036c27910f6 0x7261b9837506d6)) (q (w 0xebc1d8842b04d1 0x2a4c617850084d3 0xf445f5433989b2 0x318c068892d0852) (w 0xa4419c89310d12 0x265c4da87d716ae 0x2004401880b1042 0x19cc0e482690d22))) (q (q (w 0x1c243898945126a 0x19403686fb0c52 0x9e443d80ed1282 0x1962c383af0762) (w 0x1b615680bd04c9 0x1db2076c19f0f51 0x68c13041c98176 0x279c51887a884d3)) (q (w 0xaa453288ce86a7 0xd4e1a9836b8522 0xdce04d818d04c1 0x12641848af1149e) (w 0x26d41b58353125a 0x250440189971466 0x1c3c4a28935041e 0x19d437d87090e26)))))) (q (q (q (q (q (w 0x24e449e891b0c66 0x16ac2d285af04aa 0xeb41d98065116a 0xd541904065809e) (w 0x83e20684090aae 0x2bb21a9c2a504c9 0x1c3c31643558d12 0xecc1d6804f00ca)) (q (w 0x24e42e98a4886d7 0x66c638893d116a 0x3b43d488cf0e7a 0x99413180ad031a) (w 0x3b64a086fb0766 0x3b21bac0c904ed 0x194316863105c2 0xdac1d983ad009e))) (q (q (w 0x13c032862d0e26 0x22d2076c3b3075a 0x3b443d827904aa 0xeb41d980650c62) (w 0x31c43d4404f809e 0x19a449682ad13ce 0x199c49c86651282 0x20845a0404f809e)) (q (w 0x3b605f841880cb 0x2d4580436b95ae 0xeb61f182fe8747 0x2e420543af8342) (w 0x5b417243b187be 0x9cc04a82708767 0xafe15f828c812b 0x2da2213c3290825)))) (q (q (q (w 0xad4195461f87a6 0x14041c185028657 0x107620e82768707 0x9d2281c45112e1) (w 0x20c0f1462585ba 0x309c0f0462980fa 0xc0c20746f98b42 0x4cc23d81188e63)) (q (w 0x13c037412d825a 0x1ea60278a4680df 0x271a402c04f1379 0x13c5584849809e) (w 0x224e0278a3a90f7 0x29fa127c04f049d 0x13c3fe48b5809e 0x233e0278a848ffb))) (q (q (w 0x2cda472c04f1479 0x13c12148f9809e 0x36027800c8487 0x2a144c04f0511) (w 0x13c5c7400b809e 0x246e0278b9691f7 0x2ae2496c04f1469 0x13c5144931809e)) (q (w 0x24e60278a6c926b 0x30aa49ec04f18a5 0x13c3ca4941809e 0x25160278c9c8f2b) (w 0x33824c4c04f17fd 0x13c63c49a1809e 0x5260278148937b 0x33b24e3c04f1591))))) (q (q (q (q (w 0x13c6854a29809e 0x28ee0278cfa946b 0x8aa511c04f1445 0xf7c281404f809e) (w 0x140e2e2818a8457 0x228a51ec6af1731 0x15f2523c89d0cfa 0xadc1384a498c02)) (q (w 0x29b605f8a598356 0x29fe4ae8cc312bd 0x2a16012802704e1 0x107a558cc4d1499) (w 0x343d24ab98666 0x2b3635886629593 0x18b2576c5a30f79 0x27c2577c6010b46))) (q (q (w 0x168c68049f18382 0x2cd6384832f0c02 0x1f6259bc5350cc5 0x29325b9c00b001a) (w 0xbea5c7c7090c02 0x2e5e1be800b001a 0xeec27f4ba9863a 0x166c2cb89229783)) (q (w 0x2c006800e97d7 0x2c00687ec97ff 0x30ae1f38662984f 0x157a617c4b30da1) (w 0x313e3578c4d9752 0x2ffa629c1b900dd 0x1c143684c798982 0x324e356883e8e0b)))) (q (q (q (w 0x327633a867712ad 0x5260a480271609 0x2ac266ac2b11311 0x15fa670c7070d4a) (w 0x1e6a676c5a50c02 0x6f45dc479b888e 0x342e01b806e99f7 0x22d268ec83f1751)) (q (w 0x2db245accb7119e 0x1602691c06f119e 0x20c3174d258382 0x25fa694c62d1a4f) (w 0xa9c3674d2b925a 0x2c00687c6854f 0x34be00587f29a5b 0x34c635784f10ddd))) (q (q (w 0x1ba699c0d11501 0x18da69ac17302ce 0x13d40374d3784b2 0x2d663568b589a73) (w 0x1bd24e2c4a71389 0x13d6176887b09ea 0x28e269dc3cb1695 0xbfa51ccd350386)) (q (w 0x73456e80270382 0x1abc00641cd955a 0x346974d3d8d5a 0x73269fc4c11a5f) (w 0xbf463141cd88b2 0x34e669c86f29a83 0x27c26a1c0b3101d 0x14e469249f18012)))))))) (q (q (q (q (q (q (q (w 0x351605587ec9a4b 0x1b72055c0ab0fed 0x22da6a3c22706d2 0x1fc26a4c8b9027a) (w 0x67c6a5c265015a 0x1aac3674a6f94de 0x51402080f89a9b 0xc7c62d4d4f80c2)) (q (w 0x265c5b08af09aa3 0x32126a9c3091466 0xe5c6a84c858d0e 0x57e0af83b89aa3) (w 0x99c4b381a10fed 0x2eaa1dcc6650cce 0x165c3484d5589b2 0x8c6854d578cce))) (q (q (w 0x228c19488949a17 0x356e2628cea9ab3 0x33f26aecd5511a5 0x1aac1534cfd845e) (w 0x357e0c08262854f 0x2794209863f0d21 0x358641588270f26 0x14a41848a450a95)) (q (w 0x358e0d0800e948b 0xf4432588070851 0x2a1462982709acb 0x1ffe17f87fe98a7) (w 0x35862c783291ac1 0x193c3708a590ad9 0x2b5c3f384130c96 0x163c2c48a108c97)))) (q (q (q (w 0x199433389669423 0x24942ca896494b3 0x134c6104a119422 0x359e3eb880a9843) (w 0x1fc26b4c19b0fd9 0x162440a4d6b8336 0x192e410864a9adb 0x1c5e38b87650361)) (q (w 0x1b026b7c19b001d 0x135c2454d71902a 0x35ce1da85048917 0x105254fc5a9153d) (w 0x1e4449441589b2 0x1a2406880fd01f6 0xc6c2d483569aeb 0x14a42c686a29aef))) (q (q (w 0xe0c26a89f49af3 0x13561e5835e8707 0x3b656b80ed0c95 0x1b82325c0ad001d) (w 0x20026bdc4d3056e 0x15b2076c69101da 0x27843484d7d93c2 0x13562d784d493c3)) (q (w 0x35fe20c83291239 0x3b26c0cd670d21 0xbf2076c58f0652 0x1b946bf4a199432) (w 0x2b406480fc8dcb 0x289e3378a269aff 0x66c65f82fb0815 0x2e407e8267004a))))) (q (q (q (q (w 0x19a4333894a9b07 0x1d7e3af88089b0b 0x66c0d283ad1971 0xec01180b904ce) (w 0xeb46bf8d82875b 0x361e58988f29aff 0x1f026c4c309149d 0xc244654d8b8342)) (q (w 0xc442a54d8d91ae 0x31e62588c789b1f 0x363a6c8c1a10fb1 0x67c53e4d8f832e) (w 0x364e2ed813094fb 0x1f626cac14b0225 0x12c45d44a7794ee 0xa2c6ca828e9b2f))) (q (q (w 0x152431e854e9b2b 0x164c1948c468a93 0xea43714435886a 0x28c46a5454f8756) (w 0x19a42ca8d528dc7 0x162448a4c478882 0x352e04d8260922b 0x1f7c3d8854d07e5)) (q (w 0x366629a8a548a9b 0x32e26cdc321181d 0x360a6cec267034a 0x287400743ad875a) (w 0x367e05682669b07 0x1f126d0c791068d 0xebc2054da3815a 0x1f121d7c31b1586)))) (q (q (q (w 0x2d4c43e4da5943a 0x135c3704da78896 0x176c6974da98d3a 0x13142598d2e9b57) (w 0x476022811c9b5b 0x35463668d5118b5 0x1c8c39687a71781 0x2f060cd87f28f4f)) (q (w 0x18326d7c5e50da9 0x18ec5464db18462 0x2d7c11889b6951b 0x1af2118c219073e) (w 0x3542114db3950e 0x740624db587ce 0xa446a583f4803b 0x2a660d08a98818b))) (q (q (w 0x1f026a5c4df12a5 0x1eaa6dbc8a9033e 0x36de6db81a30336 0x42e23883d70215) (w 0xfda1dfc687077d 0x2e1a238c3d30862 0x362a2c6c5290b1a 0x26045554d8b834a)) (q (w 0x2d8a6dcca650ba6 0x2ed45b1c37b0d66 0x1b6c62086909b77 0x3106076858f0652) (w 0x109a616c58b1859 0x1a426dec3d3085e 0x66c3fb4dbf888a 0x370e2e48aaa9b83)))))) (q (q (q (q (q (w 0x371632e8539101d 0x3ec08080cd1a15 0x402424c4611092 0x6d40ef4dc7806a) (w 0x24b4646806e9b93 0x6e40ef4c8d8b5e 0x372e2d7892d191a 0x66401680170fc9)) (q (w 0x176c3064017808e 0xc92016c6350c6e 0x74401647e594e6 0x2c43fb402d8372) (w 0xea44ec4dcd914a 0x24bc1e983a70756 0x1a9c35488989b9f 0x2b260058ac89ba3))) (q (q (w 0x18b2513c42f144d 0x16e429e4dd38b92 0xa9e2f382a68a7b 0x1af256fc68915bd) (w 0x375633684a30ba2 0x25f26ebc0bf09a1 0x44c03580cd11fe 0x2a14104818306ee)) (q (w 0xa94547828b143a 0xfea47fc32b0d56 0xd40ee43fb8c9e 0x33fe2ef8cfe9bb3) (w 0x28c2134c2a904d1 0x1a1c6924ddb855a 0x2d6633f8b589a4b 0x34c2548c6831521)))) (q (q (q (w 0x12dc63c4d318d02 0x37760e38b3098f3 0x36d26d3c4fd1b4d 0x5cc6684db58d12) (w 0x347e37f8d1e99a3 0x1c12566c6831599 0x11445bb47058d4a 0x29f61518a7c96ef)) (q (w 0x13524d4c67d1351 0x19f46de44d58072 0x11c633484709b7b 0x30b251ac7091469) (w 0x1a0c67d4c2d8cfa 0x28465088b3099f7 0x363a588c6ff1621 0x19a46df4d8f8cde))) (q (q (w 0x1de0e380769b7f 0x2f720a7c14f1a9d 0x19f46b04bdd85f2 0x1b9633e86e49a9f) (w 0x2b6a2a6c66f0a99 0x1c0c6894adb8cd6 0x1076344841c9a27 0x291227ac70909e9)) (q (w 0x19bc6a94a458cde 0x35863228d649aa7 0x371221ac67d0869 0xc2c00b4d658cb2) (w 0xb60de802c802f 0xe0a545c66f1515 0x2f3c3d343839726 0xe4c1ca86d48f4f))))) (q (q (q (q (w 0xe563448d328727 0x27c251dc70f1475 0x1a0c45a49f18d0e 0x322e3438c8a916b) (w 0x344a699c43b1a9d 0x162c5224d138cda 0x10fe21f8d52948b 0xb200bc0a3002d)) (q (w 0x162c545402d83aa 0x2a2e05687a48147 0x9c26a7c00d101d 0xde25dacc17176a) (w 0x9945188a850122 0xa941458a8f176a 0x22c00e4bb58d56 0x344443401d8272))) (q (q (w 0x17442a2408b92b2 0x8400f856c8273 0x163c2c489228043 0x371605987f29aa7) (w 0x245a6efc03b1971 0x20841134de18bca 0x379608280c29bc7 0x2b82299c5331679)) (q (w 0x1fda570c66b0ba6 0xf8c65c4b3d93ce 0x37a6059800e9bcf 0x2da26f5c5e10ab5) (w 0x1e726f6c49107aa 0x12aa2e7c5d70b9e 0x2aa45ab8c3f071a 0x12ae24685ce871b)))) (q (q (q (w 0xa3a6f7c5e10ac5 0x191c637428f8b7a 0x191e34f810309b6 0x37c633085391945) (w 0xc6c1ae8cf306ad 0x2e5e18b8b969be7 0xa943694df5880e 0x10e44ef4df78d56)) (q (w 0x1e042708d4693bf 0xec52b44e1973a 0x2ed406681129bf3 0x23fc50e8a31021e) (w 0x2a1419582a5151e 0x44e00287f2821f 0x1b52195c5af0c69 0x12445eb48ff9bc2))) (q (q (w 0x2ed63538d2c951f 0x199c2ca843b0d21 0x37862d78df897af 0x293a18cc3191bdd) (w 0x6442a24def831a 0x6465478bdd0a96 0x212147c6b3051d 0x177c3674a8f8072)) (q (w 0x96c0f58aa69bf3 0x37f65ee854a9bf7 0x37fe5ce8695127d 0x27d23a9c79f0ea5) (w 0x27e23cfc90110a6 0x35454e48538902 0x27e64968a8e9203 0x2a3e1d38c15125d))))))) (q (q (q (q (q (q (w 0x1e7a700c06b01b1 0xea4547479f925e 0x63c0d6852e9c07 0xdf40058d4e831f) (w 0x29cc2f58a7a835b 0x12f625e8bac8a5f 0x98a2f5c535175d 0x36dc1314a738346)) (q (w 0x17842d4862c975b 0x76e0ed8084975f 0x1bca6a7c2cf04e5 0xe41ad44f389e6) (w 0x381e2ed8b1a9c0b 0xdf2704c5db17fd 0xf2c4ca4e0b895e 0x2943368c7e932b))) (q (q (w 0x2ae62358ab898ff 0x2b02706c0b10f89 0x29540f04ac1889e 0x384660687da9c1f) (w 0x77a627c65d189d 0x356420c4e13833a 0x33b60de8cec9ab3 0x22726f5cba91bd5)) (q (w 0x279c6db4d599ab2 0x29458088a49c2b 0x163c2b64e178136 0x9ca70cc6770652) (w 0x32d44024e1b8302 0x79270ec2551702 0x46270fc1a50b56 0x152208cc3e307c2)))) (q (q (q (w 0x1ab460549819302 0x388634d881a9817 0xbf2711c14301b1 0x3ea712cac30342) (w 0x1a6c61e4e278192 0x1ef261ec6c10d86 0x6b4006865d05fa 0x38a62c38c0b0016)) (q (w 0x1f64715c5890f8d 0x1a444c38c3c9c5b 0x38c60d082fe9c5f 0x1ef256dc5d315b5) (w 0x385413147bd8b4a 0x1a0c65b8e1c9c2b 0x1a0c2d28ab49c67 0x12843818d70956b))) (q (q (w 0x16662cc86a29c6b 0x17c271bc4b7080d 0x81271cc36f06f6 0x8fc4d181e9047a) (w 0x1b1440f87550ede 0xa4c33585d30d36 0x1b4211ec15d0942 0x19fc5244e3b8d56)) (q (w 0xa0c11186de9493 0x26142a442238572 0x34fe2588d3e930b 0x1b826a6c2a11a99) (w 0x4ee15d82850276 0x23da6a7c6831a9d 0x10ac20483df07c6 0x38fe3428bf29c7b))))) (q (q (q (q (w 0x18d2359c6b30cc5 0x26d45be4e418796 0x1af25bec66d132e 0x32f234bc6970b96) (w 0x2441464e4387be 0x391e3ea89de9c8b 0x1ec03183cb1991 0x1ee03d835a9c93)) (q (w 0x366249ac5a91269 0x106c1984d998b52 0x29439583f48837 0x392e25386bd103a) (w 0x2c5e1e88b1704ed 0x2c17d82ff080d 0x62a726c37d001a 0x1822727c53b0b7a))) (q (q (w 0x328437846098d5a 0x2cc6ce4ca18d5a 0x394e0d08bbc9ca3 0x26a64d489ad19d1) (w 0x242a677c5d319dd 0xa145538103020a 0x5cc3d4490b8d3e 0x35e272ac2ef05ce)) (q (w 0x9d2677c66b19de 0x37e272bc2c90192 0xb241aa4e598e12 0xf9c06584249cb7) (w 0x397e1cd83249cbb 0x3446318a531431 0x151a50cc03b0d12 0x35d2730c665183a)))) (q (q (q (w 0x19fc6054e6388a6 0x39960c081a89817 0x1b0a733c29104c9 0x26d45714e69930e) (w 0x65456d4ae39466 0x1afa56dc9b51466 0x204a255c6c10956 0x378e34a8b571bc6)) (q (w 0x39ae35786ad16e5 0x274614289d10d7d 0x1f62736c19f0fb1 0xaec3234e6f8336) (w 0x240648b4c8c8f 0x161c52a8b309ce3 0x2d160568b449ce7 0xab44b586fd1951))) (q (q (w 0x11141e882630522 0xccc492818115ee 0x2b401b87d91146 0x35d407f809b016a) (w 0x5cc34480d104ee 0x1a7c430835511f2 0x396c4b6839511de 0xfdc04d8cd09953)) (q (w 0x20843d88b311ac2 0xa5c40988191c6a 0xccc334869f1626 0x399273ac4990e02) (w 0x98c53b8e6f1b22 0x39d44b582ad143a 0x34413b81fb1146 0xd5447c82b70d12)))))) (q (q (q (q (q (w 0x25b41ca88ef10c2 0x11642158e5b15d6 0x29de654845712be 0x114c654c0b91ae9) (w 0x21253bca77129a 0xb5c1998349069a 0x9d44f488f905aa 0x9e445f4e658d12)) (q (w 0xbec73bc19b1ceb 0xe5c0298e6501aa 0x99c20584090552 0x29dc442886104ca) (w 0x79a732c3df0392 0x149c328818b056e 0x22fc2a281b50f92 0x206413c877b0fbe))) (q (q (w 0x19942e98a651026 0x6d428141e78dfa 0x9e423f88bf0d6e 0xc6c331833313a6) (w 0x1b5c1ef86890a6a 0x165c6e588be9cf3 0x39e44b2832103ce 0x29dc442868910c2)) (q (w 0xa4406b80b30fb2 0xa6c4778e6504be 0xaa446c82ad12d6 0x6243314e798606) (w 0x25b41648e6b04e6 0x1f641ef86891cf2 0x31ea73cce650166 0x2b044af815d0e06)))) (q (q (q (w 0x165426981e712da 0x24944b289d3089a 0x39e418b831d0666 0x29dc44286890606) (w 0x2cc3ec81c91146 0x2364732825f0522 0xa6c477869b0552 0x79e156896b0cca)) (q (w 0x259411ec1950479 0xe7425a856112be 0x62445f86631cd6 0x217c16482730f92) (w 0x2214344893b121a 0x72445183df14ee 0x2cc3ec817d0136 0x6d449681de9583))) (q (q (w 0x8f471a88bf0b0e 0x2434430885f0896 0x199434d817d1276 0x62c0da8e74847b) (w 0x28a429d86630b8a 0x2dca11ec23d12be 0x198c1ce84790b76 0x8f44b28535177e)) (q (w 0x79c6078ac115d6 0x97c477896b11b2 0xa4414d82ad0552 0xf7c53b88850d12) (w 0x1f6404d81c91146 0x79e06b8e650166 0x221411eca311ce9 0x399405987d914ee))))) (q (q (q (q (w 0x79c5298e748b8b 0x399405987d90b8a 0x79e53b88850d12 0x2594073809b1529) (w 0x24942ca8b310682 0x22fc3e487d88683 0x35c457582790592 0x10a428280bf0682)) (q (w 0x134c39787d719a6 0x2c4c4f6881f103a 0xf7c344869b052e 0x57422883330856) (w 0x1c0c3328a77110a 0x257c0e488a30942 0x1f620f3c1e7089e 0x2b3c1a0c99d1c36))) (q (q (w 0x17163448429857a 0xab44f3823d0fb1 0x171447781e712d6 0x8f20f3ca77110a) (w 0x79c00480bd0556 0x257a11eca77110a 0x1bec38082ef02f2 0x18940408cc88b8b)) (q (w 0xdc430686308c4b 0xd3c04280530742 0x134c55c8db519a6 0x13f424d815d13fa) (w 0x22144a684470d12 0x2bac4b683e70236 0xe84389895e8743 0x29cc2e2862505de)))) (q (q (q (w 0x1a7c49681d503a6 0x23e4162896d038a 0x1c6415b82c70592 0x97c3ec899d01aa) (w 0x29dc0f3868910c2 0x1f621d0c23d17ce 0x3394269833319a6 0x218415b88f91682)) (q (w 0x1a244ce87d88b8b 0xb242e2896c8c4b 0x20946b885870c4a 0x19a44ee8b7d0c8a) (w 0x129c53b8885088e 0x171634d81e7129a 0x1c0c4b68e1d12bd 0x39d443085c50dfa))) (q (q (w 0x98c14882ad12d6 0x221411e8be70742 0x23ba11ec09b14ee 0x8f6344823d0852) (w 0x8f413386890681 0x2594188890a8683 0x194c3bd81a51bf6 0x27744178813117e)) (q (w 0x1c437e8b5704f2 0xadc16488f912da 0x25ac46c84a70682 0xab415488a311de) (w 0x99c3b682910536 0x218442f823d04ca 0x111c334893b121a 0x29dc44281e7129a)))))))))) (q (q (q (q (q (w 0x228c5f38b0083cf 0xba41248804847b 0x257c164834185ce 0x1bec37e870312da) (w 0x23c13343a190c2 0x3640bb8b7a8853 0x2f22e2c06b0452 0x99c29185210806)) (q (w 0x13bc06686f50c3a 0x171440282ed10f6 0xb2413982750852 0x25b44af82ab0d06) (w 0x1bec37e87030742 0x99a1d0c1e710c2 0x2724214c94d0166 0x18961d0823d0fb2))) (q (q (w 0x17244b285ab1531 0xa4446c86bf0ba6 0xe843328a310e9a 0x217e15582628e5f) (w 0x243645f82791109 0x2534133872f0172 0x189442f88a31392 0xa5453146258d36)) (q (w 0x228a397c8d912ca 0x39b242fc29703f6 0x273a49dc2a9143a 0x2c4c4a6895f08ba) (w 0x36440fd88a31392 0x24ec46c85d312ca 0x217c36086bf0912 0x1a6c3328279110a)))) (q (q (q (w 0x694397485f8c4a 0x189442f88bf0346 0x3e2312c69b0cca 0x2b401d8a431a6a) (w 0x208c735472f8192 0xb2438486f30c6e 0x25344b683e30d06 0x31fc26984d9076a)) (q (w 0x257c4518c1f13d6 0x255c4308805127a 0x208c2f8485f83ce 0x28944a685ff1453) (w 0x228c0bd8c7f18a2 0x1ac52180970eda 0x79c4ab885f00c6 0x23644b285d30d72))) (q (q (w 0x2184397888504aa 0x228c4df895e812f 0xb9417682ab0e26 0x2e044b681e712ae) (w 0x257c2f98c508bff 0x17fc15b8d1f0dbe 0x32744ab8b8112da 0x31fc4a645ff83ce)) (q (w 0x17fc04b80b317ce 0x284412a872f110a 0x21840cd81a50fb2 0x25e2c381e712ae) (w 0x55c0bb890f12bd 0x253409e895e8bff 0x17fc07d845f08c2 0x2b4451868312da))))) (q (q (q (q (w 0x36440fd8e710192 0x9e46ab888512ca 0xa5404b88bf1662 0x208434d895711b2) (w 0x20743eb87b11026 0x189440c89e50d22 0x25e0f38c9d0cca 0x68c4b28597117d)) (q (w 0x279434880971742 0x327433286251032 0x129c238409783ce 0x26c05c894d0bff) (w 0x22141d182671146 0x1db60f3895704f2 0x1f6429a81b51c1d 0x17fc4a680b30172))) (q (q (w 0x2a54155809b1146 0x79c4ab896510ce 0x221463f842890bf 0x6d401d823d0fb2) (w 0x249412a8c5703ca 0x1db445f885f17ae 0x27943488587012e 0x255c31288190f62)) (q (w 0x25e33281e7193a 0x9e42e28e711109 0x9cc70d88bf038a 0x1a0c1648e3304ea) (w 0x1c0c1d0896d12be 0x25e0f380970dfa 0xc0c37e898114c9 0x196c341840b12da)))) (q (q (q (w 0x259470d85970ba6 0x32446c8d910fb2 0x22fc14b818d1276 0x228c13380fb058a) (w 0x2e40bb88491afe 0x253444289250392 0x10c421e843b12be 0x218404b842b086e)) (q (w 0x221204bc1e712ae 0x10c421e894d0f72 0x8f64b581e712ae 0x126c4928a8912bd) (w 0x265c2388a270912 0x259445f8d571006 0x228c4a68d911cde 0x255c0fd80b9143a))) (q (q (w 0x99404d81e7193a 0x8f44b582ad04c6 0xe86486823d812e 0x126c214c7b11c8d) (w 0x20144af8b8d0b8b 0x18964ab886102ae 0x257c5c6815d0b89 0xb1c49645c592ae)) (q (w 0x1c443b6c2ef05d2 0x23c52186250b8a 0xe846ed8be70fb2 0x25b40f3894d0cd2) (w 0xab4132886119c2 0x8f4442809712d6 0x3cf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853459),(6,128657491853475),(7,123156175143008),(8,11953940565911115702281),(11,2353017036080757964170407656497157),(12,10872832007),(13,193140408490553001469529890820),(14,3173191286739557343248),(16,13208400238713586335751),(20,119311374540937),(22,77380624540850777910206629),(25,9740205152083120300036),(30,92369178460297),(31,109961364504713),(32,109962438246537),(33,109962438312073),(38,4787228084364564846807963481251985),(39,1153024869438513289),(46,14351918195407746891782),(50,124826313813719212006031422),(54,1139527264427507858),(55,95668115996806),(57,99135754527523827993837585),(59,66498742336049359281455145),(61,70125372288515545213837457),(69,1134990127547465752),(70,130869245464505973024653331),(74,104464745980056),(75,126452226637883),(79,102762974726248130400165907),(81,42540427926346234526523019085673545801),(85,9297888682611179692156),(97,1252017190694215698),(98,102764745613679206517473341),(99,5903674260050381267080),(108,963857191877664914),(110,4686035998007800537113),(112,846786653651262990049712742409),(118,2596462901704984088034178383929417),(122,109961968525449),(133,10404346509174138716187),(135,139100973129881),(137,89070643503128),(139,981886983818403989),(140,959382731590189211),(142,703168077861741313346922250257),(146,121506639339669),(150,465521675725584822268471689356),(152,1053962173800874068),(155,115457138711704186634117151),(156,881451091183166767883663024196),(157,63477005792296317509037033146231963679),(158,4686035998007800537148),(159,115457138711701983651422231),(164,135252480958621),(166,67404551139950653372268684),(167,7379557909382296707220),(172,703177749821822150881258446868),(175,871548476862227118710610698257),(191,130869835760325128897200163),(194,1053968771944571045),(199,15237474508084322050083),(200,17879270029863546260076370463505778473528311694397320049246212),(214,1126035162478100684),(216,1324083581899038754),(226,1035923583082487970),(228,1745053),(229,102762974726247580644352020),(230,1040457422434017433),(237,576942928943622281823312289932),(240,8560190063046580011160),(243,1035944471118528571),(253,1286297),(260,16980074660),(262,140750106353824),(263,70428046519326764671738004),(264,846771298817638428),(266,465521676315952699018382164108),(268,8154384221869138354346),(272,89464606297067124970258440),(273,63477005792296317509037033146231963695),(275,115457138711704186634616879),(277,1031445275377049801),(278,1076457628526428294),(280,5192881236963685159697925245632685),(286,1035912035525509179),(287,742796666782169733297973993489),(289,842268248812757126),(295,97318390186118),(308,11611218068),(324,6899866003371560403078),(327,1067482316921069722),(339,140754468429997),(351,75566497648920365316219034),(376,10872832067),(379,59485062437015105915108400262820184068),(381,108312768168070),(382,13355991186),(383,116009349562502),(384,124805442584710),(393,2531773935528590794359474814497304204036807765383853424644),(394,11953940565911115702276),(396,1044961021390299300),(399,116561924391109),(400,125358017413317),(401,125358554284229),(402,125358554316997),(405,9445804936813304217769),(406,179227241021511),(408,14362935495),(409,15436677319),(410,15436792007),(412,520009946500537307541098911380584740356183),(416,1153045212417196166),(418,534836342184368728903346888740),(425,16980074644),(426,14429962393),(436,33551602663466231138893870),(437,124827162323397161555517510),(438,112710814679174),(441,12616769557),(442,135251071541395),(443,120407396073606),(444,129203489095814),(446,128657491853447),(447,139105066270805),(449,263409364281494835454388893334736641538110714181451782),(454,34712091307185864203486677527956501613880174551068),(455,128452353245149422426816524),(457,1153060606855192764),(458,14429937817),(465,11007139993),(470,972894628843036818),(471,69823915664425224804401286),(472,972895731307806873),(473,855787295105851545),(476,138548398407797),(477,1513254010118275088),(478,1513262256791060496),(479,15503704233),(481,968391028209033363),(487,1008921229187940496),(494,14647120165776485146642),(503,107598235323379625314517013),(506,12544200349672429617172),(509,102762974757775526815367188),(510,15368290332),(511,8560320693827207323812),(522,846789374619841371450957774870),(525,122610110759111),(526,8560329705974532858022),(528,999917878962077846),(531,846786653983331405525146026057),(532,844313797104766910084247978009),(538,7261949420227588158694346490978342),(543,1032473428561996332260836057124),(568,1531274456680013844),(569,124826276785104381853261853),(581,871548477969045275582340440096),(597,555403963741229307029943029261321665740845),(606,9445746397714998100125),(613,1135030266232471708),(616,103367511405016791560798230),(618,972888033719558289),(623,2576128491667288936085706539925510),(624,34894779011851728648353300423902981272930318041118),(625,12913288357382577635358),(633,77380661420849020523757727),(634,9408911452513437483142),(635,1008928926708973726),(636,1144037465621479582),(637,1144036915530088606),(641,9261323995170582331555),(663,77380587633865029909782733),(665,129208187396260),(670,1067479570826682530),(676,13134568226422339960868),(678,1042378157802076468892043608100),(679,1720445434923180094),(703,1071984270166769830),(705,1130522268021588116),(710,107598678076772488548032553),(716,107599010086637867270250537),(730,1039906509295987820911399493677),(743,123315045777652445849600045),(756,17114710238),(757,1062975417148006469),(764,1825580282690812405835944039596036),(767,12544348967910376710164),(772,9445881518899972260015),(774,1144045712696983726),(775,21270224100671354684636769964616515664),(783,2596457951152867254854327000858644),(788,1044950023857815697),(803,7748657933629921458304944926089245),(805,1008895387241717856),(810,1032478869355459468289701797907),(837,1603346895534333988),(843,114852675792886373519499356),(849,107599010100150317097525289),(857,1108014716117729467),(858,57430913249733199866814610),(865,14020102025498287898684),(867,59489889687644719326815724927050891286),(868,125909249663177),(870,1153060609606852828),(881,954866486438207572),(882,846815067318801235305653002262),(890,1153061708313116862),(891,62870636635070971071570060),(892,609136323243999438689531003026),(898,140204712886460),(902,141304223744096),(906,14352044320389790793794),(907,163421989308510949497330778116),(908,14429765779),(909,139648178307113),(910,14794766178158820032578),(911,59157542118928731860879056489618776132),(912,15089733908562725355524),(913,15089787958356128956422),(914,1130529961582698643),(915,21270041497080665636292930020198449222),(916,2596440618179518897985284561633316),(917,3514709),(918,2576128492272046993798200480104454),(919,905316444102877318),(920,990910679572709445),(921,8449617713036147703897),(922,3252489),(923,14757800630218742456338),(924,14462598659850004201478),(925,14794640053176776130566),(926,130857454854307),(927,126035018123768025208995866),(928,3186967),(929,1153060609606901948),(930,3350807),(932,2924825),(933,115153431089379335219609608),(934,1417380),(935,3219739),(936,986372990857019539),(937,2760987),(938,3547421),(939,10662569380665836568582),(941,3350817),(942,1022575348745992497062811754541),(943,3088713),(944,3481959),(945,3186983),(947,3350823),(948,2793769),(949,3547433),(950,1153024870042566790),(951,3547437),(956,3350841),(957,3383611),(958,3416379),(959,10872832079),(960,14499618272979467206722),(962,3252549),(963,1044961022799544489),(964,38387305919409498479984711),(965,3285319),(968,3514697),(969,3514711),(970,633902378359527612239668691078),(971,124826092412252981700476978),(972,14610298737421724516418),(973,116561655046169),(974,15053020595190753755202),(975,529870376669163829950157144080),(978,109962035609672),(979,263409364515664910702711220642207776411029629382557702),(980,105015910989958),(981,94568872820780),(983,933445479859504793384852684860),(984,3449173),(986,2596457946921479298736985873817625),(988,16980287641),(990,1148544913740710057),(992,92369849565224),(994,139648849559678),(995,125355198398564),(996,135252682285219),(997,141304223744079),(999,89070912028700),(1003,3514721),(1004,126454710026342),(1006,129757876101284),(1007,3449189),(1008,107904783424503264880459836),(1010,9445872513899271192773),(1011,3383655),(1013,3449191),(1014,117658617004118),(1016,116559105376340),(1017,89070643593240),(1018,12550758563),(1019,138549337931900),(1020,1693422186348159063),(1021,1031448573240443021),(1022,1148520720055378054),(1023,8117526748223207784582),(1026,123706736386182),(1027,115460643597584540124495934),(1031,1126035157645672582),(1032,140200350539946),(1034,14056995509797953273944),(1035,139649185103991),(1037,2596457951153310035264936822022185),(1040,3383679),(1041,1067470223769706644),(1047,316950432235930107864447950873),(1049,7416383839136856023180),(1054,837765198806908986),(1055,1126035162545299666),(1057,67103352950441143751065734),(1059,109961364119641),(1062,123158725328985),(1064,117661167190105),(1065,122606016749714),(1075,15369470121),(1082,1144024266716463193),(1085,11879563398),(1097,135250735972496),(1100,1053962173263609884),(1111,123159664853081),(1114,140199075192976),(1124,1008895387174584409),(1127,140200551514246),(1135,102265454215226),(1138,105015240040582),(1147,963859390900879449),(1148,12818972806),(1149,1153060604438904966),(1151,77380587638362029581074456),(1152,14429962387),(1153,1026943871617933408),(1155,8560320698774942449828),(1157,234974296769479821985978733210093401540263387787739140),(1161,16980345005),(1162,13208400242012121243718),(1163,1139548708125474840),(1165,140750106132614),(1174,97318121750662),(1176,127003861844102),(1178,1153060608197337276),(1180,1148557008704184454),(1182,95668317429894),(1184,140203370356870),(1186,9445881480412635832454),(1208,8449599696438547857609),(1209,70126110225840184923570312),(1210,123159665344601),(1211,117657945514073),(1212,123159665246297),(1213,140754468954238),(1214,6420241650806150021254),(1215,127005405552776),(1217,109962370818149),(1218,13909331477518141128740),(1219,3121529),(1220,1153024870042542214),(1221,114852675792886373586272315),(1222,1135036313546424476),(1223,140754468946156),(1224,140754468946149),(1225,2150158270771006118228631549427716),(1226,9445795925764081000593),(1227,3416405),(1228,871548476862218111511825719321),(1229,3481957),(1230,135254360178835),(1231,14647012050793696116740),(1232,118209178108038),(1233,25942680003081725013854013281011702741382419578886),(1234,1026915284316102803),(1235,9445795941156773986449),(1236,287234733911822009344501006372),(1237,1108003167420047512),(1238,2941285),(1239,107900983327660189825122342),(1240,140754468454576),(1241,1153051262348238993),(1242,3416445),(1243,584378427639960483573290868876),(1244,9445881511203122495678),(1245,102765963355508643472253010),(1246,135251608363152),(1248,15369314470),(1249,1153025969554186393),(1250,1039907416433110418998212132893),(1251,797232802361991302),(1252,14020102025496744124445),(1253,963880277393449032),(1254,990910679572709523),(1255,990910679572750483),(1256,21270183535851542844441493779817840666),(1257,9076798002144061595846),(1258,12617752723),(1259,3449175),(1260,2596462902913688506184227795648582),(1261,4259758153341894388642371791951144607871352950),(1262,316950432235930115561029345305),(1263,871548477969045276132028710937),(1264,13245338770554733002840),(1265,113945612425733335698653222),(1266,3449209),(1267,14295728275),(1268,9076770979996407218326),(1269,2596457946921811353640012016230425),(1270,21270183535851542438757256940415844384),(1271,17114833132),(1272,127007955640472),(1273,1135036313747824796),(1274,2150158270771006118235229424582662),(1275,14295728281),(1276,515043811100873989199422914694),(1277,1139545961427255459),(1278,21270224100671354205007912149505785888),(1279,17181286560),(1280,1153052362061512873),(1281,1031434826929193113),(1282,959377231817392264),(1283,127554691580040),(1284,756693258352721960),(1285,1153052362330144937),(1286,959351393092796563),(1287,1022438076189417668),(1289,2474709017822220544144454808125460),(1290,1026913634846801964),(1291,3088725),(1292,968391031363281049),(1293,95119098560648),(1294,12617719955),(1295,2072724),(1296,117108324352147),(1297,1040449724912836742),(1299,12544240881519320178708),(1300,623993417288746989650953207956),(1301,990912329042010260),(1302,1153060609606516909),(1303,1135009364772757533),(1304,12617851043),(1305,3416421),(1306,140200350318726),(1307,127555094257800),(1308,1040420034877505670),(1309,16980443365),(1310,9408970009754893353000),(1311,3088727),(1312,104464947372182),(1313,11745435798),(1314,255046176864330879080394727460),(1315,1035945572509343772),(1316,1148545463832297638),(1317,70125667436400930001584262),(1318,140754603163886),(1319,1603338098971279396),(1320,792726454156943496),(1322,8560320698775009566884),(1323,127554960040072),(1324,16913301621),(1325,2535603290470436162648534027829268),(1326,855787295844024470),(1327,114852675792886372512530491),(1328,972894630654935187),(1330,114852675801898520173576237),(1331,8523368657784919367830),(1332,15348267594957621887064),(1333,115457138711704186097770583),(1334,4228177943),(1335,9335007367783739760724),(1336,103916331548700),(1337,12617883817),(1338,17114063001),(1340,103365704179860),(1341,1062977070912282820),(1342,1062952328209211555),(1343,881482829618542760213879627849),(1344,16510312598),(1345,1044931881915932808),(1346,1556615),(1347,3137917),(1349,900808996184825928),(1350,12544339963460102823956),(1351,103371053314990781107970127),(1352,17114292374),(1353,115457138711704185225273406),(1354,15369314452),(1355,12617883811),(1356,129757943210147),(1357,8523395679382683590806),(1358,14429962390),(1359,8707894644217054699668),(1360,3121493),(1361,9445881511201578803369),(1362,1157564206682996820),(1363,94905362591999278646181930),(1364,114852675801898521180602428),(1365,1603340847884836900),(1366,1040449725517078681),(1367,7221379649562506678158901750562836),(1368,1153061709118144646),(1369,17114079391),(1370,140203236540585),(1371,129208187396292),(1373,129661131472797063147208772),(1374,1108014716520554694),(1375,9445872507302671352016),(1377,1040457422299799716),(1378,140754468946140),(1379,8449599696438547857613),(1380,1053962173263970376),(1381,1004400035360940166),(1382,140202900865211),(1383,1532068),(1384,1153025969554137233),(1385,131403183644834),(1386,137451571470490),(1387,3383639),(1388,633895425966095133300089233584),(1389,1032480683002389265717458739241),(1390,1040457422434017446),(1391,14429765785),(1392,2596462903820161541497008299548708),(1393,8458074324795401645828788655194148),(1394,108205022599511867673821254),(1395,53198971810228306418278551),(1396,1153051262549885097),(1397,17047535735),(1398,1148544913740734662),(1399,9445881513402145833161),(1400,102762421346446116274118676),(1401,812120101421584147896101838865),(1402,102762421346442267177754644),(1403,972895731106496665),(1404,107598678076773038438522948),(1405,309517654655852345188011106340),(1406,2072740),(1407,16845881510),(1408,11007139988),(1409,1144042409799172196),(1410,16510312614),(1411,316950433490362758519331454996),(1412,855776848000483465),(1413,1153060609606656188),(1414,990910129817329812),(1415,1112510068736827588),(1416,114852638899398225428971549),(1417,114852675792886372848066589),(1418,9445795944457926213803),(1419,846825343594380069245912014918),(1420,8560194570494699421849),(1421,1139541013557887076),(1422,115457101809206639528230974),(1423,8560194570494699421841),(1424,110512261349521),(1425,1144045712361414830),(1426,137454121836754),(1427,140754468700333),(1428,140203236565190),(1429,1032480683002335215376782622780),(1430,972895727750684808),(1431,7047448962611205562504),(1432,126457260343401),(1433,115457138711690440658632763),(1434,140203236450505),(1435,1126035162142490787),(1436,8560284664479895593158),(1437,9076793500193768792262),(1438,1135024216703516796),(1439,115461234177122225445879926),(1440,115457138711705835902058558),(1441,135252682334377),(1442,87971199082632),(1443,9445881512850846253229),(1444,9298154428528259072029),(1445,9445881510651823202480),(1446,1108011963445952662),(1447,995415926924345531),(1448,102762974748764479068282905),(1449,123155503587413),(1450,972865490711117847),(1451,114852675801898521180471356),(1452,1153061708111863998),(1453,193132549993065123368197554182),(1454,123158724812885),(1455,1153052361323290800),(1456,484618585038254266976980523600410250084373),(1457,71031402511887018530930834),(1458,2596457951153826611658495611338840),(1459,999917878962077849),(1460,2596457951152867254853227287904276),(1461,9445881513400602067119),(1462,14429962399),(1463,117657945448533),(1464,3137913),(1466,1112518865702125732),(1467,1040449725718405273),(1468,8781695141208057897161),(1470,1032480683002335215376782557204),(1471,108203214782563847118823462),(1472,17114202272),(1473,963857191877664917),(1474,1108003167218630805),(1475,881448370804924729788666847273),(1476,19275996696640531701773554442528407620),(1477,262470492148165809933201719312),(1479,17114808551),(1480,1153060609606779037),(1481,12987084341976047935520),(1482,102762974748767778006278164),(1483,1053962173867958469),(1484,1053962173263708200),(1485,115457138711701986201788447),(1486,14093889002893577470031),(1487,58492847021105095271810230176469745680),(1488,1876141),(1489,479165427428918230971432000754586971471888),(1490,107598678076773038303813667),(1491,107598678072269438676475945),(1492,1053968221517553861),(1493,1540282755446382614),(1494,103363891265576),(1495,9445804948358646309065),(1496,116558433779753),(1497,1135035763589218428),(1498,9335183030162460082276),(1499,2089110),(1500,17114775718),(1501,2089126),(1502,8707894651365222940836),(1503,1062975419295498403),(1504,761199056936648728),(1505,138548666662953),(1506,564532698138107373520033136656),(1507,139102986240040),(1508,140202900938967),(1509,7859258841836089974932),(1510,12544308438262711230531),(1511,12987084341976316444751),(1512,125906699231380),(1513,1008895386972848156),(1514,12683935772),(1515,13872528069059850985545),(1516,130857387499683),(1517,386269332112014665571836854288),(1518,250093812170447533423001124868),(1519,1153061708850094302),(1520,990909029164441747),(1521,107598678076774687773073476),(1522,15504023725),(1524,115461233893394898830147678),(1525,125357748199465),(1526,77380034168492421826535621),(1527,127008962560169),(1528,2941271),(1529,1126035161941205205),(1530,16980418729),(1531,959368986084155450),(1532,1026909785482362908),(1533,2393611563733162676467502080901140),(1534,1153060608667377852),(1535,1053965472738410592),(1536,316951037510582242059179712585),(1537,871548477969045276132096270416),(1538,1153060607526346940),(1539,886400735498763035597200875593),(1540,107900983327660189825146950),(1541,140203505017042),(1542,1022571721747150195846537592854),(1543,990910679707459780),(1544,2941257),(1545,19608344260406572436250161416688418884),(1546,103367511432038939215175750),(1547,16979959977),(1548,14295531673),(1549,1022435877098930329),(1550,38690238400132501983690840),(1551,871548477895258300936769216537),(1552,37054826845408350561438958887478198304),(1553,959382179283705925),(1554,114852675792886373586591836),(1555,1053962173935091798),(1556,1153061708312854687),(1557,1126035161941205139),(1558,31133566489239492302782484),(1559,9445872513898667016349),(1560,114852675792886372848328764),(1561,1112507869512106132),(1562,972894628037730454),(1563,118780098020886115820675078),(1564,871548477895258300936567914521),(1565,109962908074121),(1566,7707880206266945763076401764466748),(1567,114852675792886373519163437),(1568,21270224090767229649148967172690141222),(1569,140754603163883),(1570,1153052362061250641),(1571,126034243374027727887212580),(1572,135252682203289),(1573,1153061709118496927),(1574,70730720768154582065520804),(1575,77078282319927483605622948),(1577,855776848537370768),(1578,1108014716520554662),(1579,127554691580068),(1580,129208120172745),(1581,139103724937412),(1582,9408839395470833500358),(1583,972864940955304072),(1584,972865491113812104),(1585,118211795796121),(1586,871548477969045275582340005917),(1587,7221379650771543236786418746949652),(1588,17114300592),(1589,7708157487304587219812791068827668),(1590,9224371956933029175443),(1591,777463219196379063835288641562),(1592,15369470115),(1593,9371783744745506840637),(1594,1112484776747786402),(1595,1139541563179401385),(1596,1139539363417989216),(1597,21270183535851542438757254739513311261),(1598,1044928033423917201),(1599,12544348967910376710169),(1600,115154907256802178608382014),(1601,65289373713512167852130448),(1602,15503483030),(1603,1108014716453175462),(1604,8117526769666905841817),(1605,15503532182),(1606,7416374836886141911174),(1607,8560194570494699405465),(1608,2150185509078721673959301611405318),(1609,1148553160682152146),(1610,1144045712898310318),(1611,633902378359595152490049437830),(1612,999917878962200774),(1613,140204511772847),(1614,15436791927),(1615,140750106353840),(1616,9445881518899972423870),(1617,8117540287063797284998),(1618,108505446138378965351972886),(1619,130307430449349),(1620,118761685950617),(1621,2596457951152719667388187985289241),(1622,1058469072567173276),(1623,1144007225158811774),(1624,304564685535939171768556896278),(1625,1212453),(1626,17114194089),(1627,2015367),(1628,8412688192243150422164),(1629,13171551798107648524348),(1630,294039359974751091526189386406822727663676),(1631,950352441181880454),(1632,959382730449256582),(1633,13134568225872584286281),(1634,20771662155537440301522509057554415676),(1635,2535603290470288584192343247396889),(1637,9445809455258419200176),(1638,115457101809206640400670814),(1639,16510140575),(1640,761192459732680849),(1641,122060220711059),(1642,1153060604170444934),(1643,31405607858369791250091547909589499936),(1644,9076870068535265927331),(1645,102762421346442267177754649),(1646,841834289289466077568756686868),(1647,1153060608667132061),(1648,140204712624262),(1649,1044945076458168472),(1650,1044945625811288209),(1651,1112518865903722660),(1652,107598678076772488548261924),(1653,1144042962843959422),(1654,140203236311209),(1655,309521885859327508242703425577),(1656,8449581680390569533588),(1657,114910240637065),(1658,109962438385801),(1659,9113736533434378551460),(1660,1144036915731415198),(1661,17114652841),(1662,126455314186407),(1663,130307497607292),(1664,9445881514501724758214),(1665,76776087812529875995213958),(1666,2596457951152682773895092763861012),(1667,20771662145633012960815346511126167597),(1668,9445881518899435651262),(1669,905319193217540233),(1670,1153060608600146108),(1671,102763306790159455309299732),(1672,881516070650823149021578207252),(1673,37783433399995283477897301),(1674,777463219196383572382852685850),(1675,113945981437187548292546605),(1676,1153052362061488304),(1677,140204242854063),(1678,75566940555442764249710789),(1680,1026937274548166740),(1681,1148536114157584518),(1682,127558852591779),(1683,9445804952208547651729),(1684,1153052362330144913),(1685,1040424433259446406),(1686,1053967671761666148),(1687,1053962173263577112),(1688,1153061708313092311),(1689,14130782477844977737801),(1690,95668317397126),(1691,1153051262549885073),(1692,5192928283521803664847668568522886),(1693,9445881510651353235601),(1694,140204578537635),(1695,9335106465120168116248),(1696,968391028745904274),(1697,9224480039471970164870),(1698,7895936133009253769302),(1699,519972726879294643526573485491114769743938),(1700,529902416081260367648156778536),(1701,304928560186176601732599363992270003109894),(1702,140754468831419),(1703,17114292390),(1704,77380587633864480019611848),(1705,125357748199527),(1706,12618144956902162472982),(1707,13872528069059850993705),(1708,56829162303912782311874376246703128598),(1709,76776124651994073097543806),(1710,846815670748801462532628119574),(1711,12617834659),(1712,7748489600081334899592928856531006),(1713,1031447471044313184),(1714,127008827916422),(1715,3088737),(1716,963863240063991894),(1717,954856040809250900),(1718,115154907216264833153146968),(1719,1008899236337696864),(1720,2596457951153826611656295782744124),(1721,106393183441624262758826016),(1722,118761685459092),(1723,8449581680390435315910),(1724,13134644787066249257001),(1725,115460643881311866740228214),(1726,113945612398711187842842662),(1727,118761551372441),(1728,13023977841670218383448),(1729,1008909681496891488),(1730,15302557813),(1731,7707944579147365280365010823684125),(1732,13134545706773861965860),(1733,125905155538984),(1734,8412616112100734443564),(1735,107598235323386772274356229),(1737,9335119974269716103252),(1738,75565907353110006476275858),(1739,9335106469518751998149),(1740,1031441426146427043),(1741,68916889258322026468835528),(1742,7969952822025300287636),(1743,11007107219),(1744,129661131472797063147208712),(1745,1144003376062832766),(1746,1144017670318006398),(1747,116558433886297),(1748,115457138711701986202050622),(1749,9335119974269178806296),(1750,9335106465116410019864),(1751,1153060607593390268),(1752,1144045712696983723),(1753,115759370157600644539449436),(1754,122060287959187),(1755,90719507546152),(1756,316951038063980059568843890724),(1757,3854123346672217200685965924073618),(1758,12618036868861838139465),(1759,13872528069060052295753),(1760,1135000025904070780),(1761,1603411766384828452),(1762,959355791273533464),(1763,7969754636150751002769),(1764,1044931881915941027),(1765,905316444841164934),(1766,1134996176539451420),(1767,64682254287889759283617871),(1768,1139548708125507612),(1769,1153052362061512813),(1770,114852675792889671651598413),(1771,103368729025234195102474310),(1772,6494015113553259995281),(1773,16979927203),(1774,126457259827241),(1775,564565947767651419570452988041),(1776,110512529809561),(1777,2596462903820678117882869701902383),(1778,84022521314141358921023511),(1779,8412688192242478907539),(1780,1008923425392205920),(1781,70730720768154582065520845),(1782,316950433490335737471323045908),(1783,1603372183966228548),(1784,8523418200130002264198),(1785,574473397201542202150809305240),(1786,70730277996751719241498825),(1787,139104060407995),(1788,1153060609606852796),(1789,94905362591999278646140963),(1790,3969690553638714926067063953873865666218475524),(1791,14094447449797462769743),(1792,963866537726501010),(1793,12618536781614682906703),(1794,70125372288515545213771921),(1795,139104127500388),(1796,9335119977568653639776),(1797,9335106467319728668807),(1798,1144003376331268222),(1800,883922437347187605057835679766),(1801,8560320671284265795747),(1802,117110605185064),(1803,9297897671663928156181),(1804,13208332681419566948390),(1805,135252682252451),(1807,125905893925000),(1808,2596457945713033153002973608386601),(1809,963858841145106578),(1810,8523427203479959560338),(1811,972865490711117971),(1812,77078097838968249771458665),(1813,1026909785281077351),(1814,1035953269493612649),(1815,310368426671689280234072842794520241963068),(1816,1031440324218732678),(1818,2535603293493636227464836533420061),(1819,9335065929974743187652),(1820,1135037413527871660),(1821,1153060607593251003),(1822,8117526748223476236377),(1823,1126026915603996885),(1824,9445804950007443751057),(1825,294039692342597266566112623630429551607868),(1826,9224227824150619791507),(1828,77380624446287282510635145),(1829,21270183535851542844558601114628628505),(1830,8634067138275356352716),(1831,1067482315444486307),(1832,7969952822025300287635),(1833,8707894651365222940835),(1834,9445579745285385691270),(1835,140204242575507),(1836,1148557009979482300),(1837,17114521753),(1838,9076770979995400216723),(1839,125358554259597),(1840,7220854769332968556382571364810788),(1841,118211795427476),(1843,1212477),(1844,13909421561056030588988),(1847,1035920834101919846),(1848,1108011963445878931),(1849,69521684254557561569968233),(1851,1035918634944086041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446912,get4 s2446912 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446912 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c4f38e770fb1 0xab4131823d110a 0x20120f3c09712d6 0x257c1a0891b058a) (w 0x25b40f386fb0e02 0x25c4b582ad19c2 0x60c3ec409790c2 0x9c45678265011e)) (q (w 0xaf414d828b19fa 0x98a0c1c09711de 0x9c404a80c91cde 0x23bc14d8ad5057a) (w 0x25f20f3c183012e 0x2b3c1328a730122 0x79c0dc823d8536 0x218456a828b0306))) (q (q (w 0x25c477829b057a 0x386c04787d88307 0x195c567826504ea 0x23bc15e829b0306) (w 0x126c4cc4097812e 0x56e0ad85008307 0xbba0f3c24905cd 0xafa1a0c1710e26)) (q (w 0x8241608125051e 0x1964684412586a6 0x55c6b98aa28413 0x270c56882ed00de) (w 0xa3e12a82c90e12 0x38d215fc475099d 0x1ac0bd42c18892 0x32c502435380c6)))) (q (q (q (w 0x17165be88028743 0x18961ef84530811 0x3ea3ecc1b51c25 0xa8464f4805815e) (w 0x1c2456888b49093 0x18d464a899490bf 0x21861e580630b5e 0x221634088cf1a71)) (q (w 0xba417782590f51 0x24f43d481e69147 0x79e14f88a302de 0x37b214fc7071499) (w 0x116459646998d32 0x56e24d815a9147 0x3c669a80f11485 0xa2a45fc49914bd))) (q (q (w 0x10dc20a48d9857a 0xb2438386f2882b 0x34d2477c6830d4a 0xec06888a31486) (w 0x243e11b860c921b 0x214e00488530519 0x1bcc4298ad30515 0x2a12145c6b10de2)) (q (w 0x17c034883d057a 0x134c58e406980ce 0x3fc0bb8858907b 0x8c012842b086e) (w 0x1644503883690a7 0x25c01380230b0e 0x2b82492ccb70d0e 0x654432893b8dfa))))) (q (q (q (q (w 0x1d34131883b055a 0x14a42c8868310d2 0x253665b8687012e 0x214c3f884a71ae1) (w 0x19c400380050172 0x21a434f868910aa 0x255e0348cb70d06 0x255c089c2790225)) (q (w 0x1a1c04b859112af 0x25340d482a904ca 0x1f3c65b81c710ba 0x28b24afc005000e) (w 0x257a4b2c6570e1e 0xaa44b288650dfa 0x21a442e894d0352 0x71c0038cb70d06))) (q (q (w 0x16440038956929b 0x21a437e8687012e 0x44a4abccb70d06 0x255c13282d701f2) (w 0x9c1388023000e 0x1c3c4c84113804a 0x2534089895790ca 0x1c3e78cb70cae)) (q (w 0x255c42e4113800a 0x195c08986670cca 0x370c3674113996e 0x200c3878a33129b) (w 0x25c33886570d22 0x255e65b86670d0e 0x1c002885311ed 0x214e65b868910aa)))) (q (q (q (w 0x2c2c42c85db1c15 0x1bec3808ac50d9e 0x2174716818d12ae 0x141568bf504c6) (w 0x21a43438657000e 0x23de4298cb70d06 0x27043488d1710b9 0x219433286fd124a)) (q (w 0x20dc50d883b11ee 0x21a433880230226 0x214c0138cb70d06 0x1eac4b288648047) (w 0x8c1488293052e 0x1a400380050f9e 0x176c1be4023996e 0x1b3c3688b0b0966))) (q (q (w 0xac43878cb70cae 0x249434841138046 0x219437e86650ce2 0x32dc34188690226) (w 0x2d0415b8a8486fb 0x13641be88011042 0x1c002800f086e 0x1bf434488550ce2)) (q (w 0x1a0c434811310ca 0x1da003c713196e 0x2d5c1f58489016a 0x20ec0968295071a) (w 0x9541288051106e 0x210442580050682 0x46c13e806700be 0x12f426e8803136a)))))) (q (q (q (q (q (w 0x2154549885902e2 0x20845a084d30d12 0x19c437e837d1002 0x9c415b8023000e) (w 0x1a7c4298025004e 0x1994034868310d2 0xaac65b811310ca 0x1c2437940058046)) (q (w 0x8e58987ce800f 0x9612a85ab0c6d 0x25a013c5d90c59 0x25fc04b405f8b3a) (w 0x1a62b2833280cf 0xcd2089c5650c19 0x14c404b412d8aca 0xcd629b80968667))) (q (q (w 0x25a0c2c5650309 0x15dc04b43418aea 0xe36300809686fb 0x25a25ec57b012d) (w 0x15f404b44dd8b02 0x14de2bf80968a63 0x7122bac585012d 0x168c04b41c58aca)) (q (w 0x15ee2cf80968aef 0x16c22bec687012d 0x169c04b457f8aca 0x16162d080968b03) (w 0x25a2cec5a5012d 0x19fc04b459f8d0a 0x6f60de80968b43 0x25a29cc539012d)))) (q (q (q (w 0x17ec04b45738ae6 0x169630380968b47 0x25a2d3c60b012d 0x180c04b45718ae2) (w 0xcbe19780968b63 0x25a0e0c1c1012d 0x15e404b41b7836e 0x6ee0dd80968af3)) (q (w 0x25a0e1c1c3012d 0x2b7404b45fb94ce 0x180e56180968c03 0x25a303c5650e49) (w 0x1594598460b9696 0x19fe39e80968c1b 0x25a342cbd9012d 0x2ca404b46879262))) (q (q (w 0x1cf649c80968e4b 0x25a41bcc4b012d 0x1f7404b483b98b6 0x210662a80968fbb) (w 0x25a425cc59012d 0x2de404b48539372 0x1e563ca809690ab 0x25a42ccbe5012d)) (q (w 0x2ab404b485d990e 0x21a64ed809690cb 0x25a47bca9b012d 0x288c04b49259a02) (w 0x1be637c80969263 0x25a20ec41d012d 0x349404b49399916 0x257e5c7809692af))))) (q (q (q (q (w 0x25a4b5cb35012d 0x2bbc04b496d95da 0x25fe53d809692fb 0x25a4c0ccfb012d) (w 0x28e404b499196b2 0x26fe2b28aea9373 0x25a4e1c565148d 0x34ec04b49db9a56)) (q (w 0x281e2b28a7e940b 0x25a508c5651939 0x27c404b41cd839a 0x286e642809693e3) (w 0x2d32511cb77012d 0x15946ee4a258aca 0x28e66a88096945b 0x25a1d7c3af012d))) (q (q (w 0xefc04b4a4797de 0x294e6b28096877f 0x25a29ec5650a79 0x2af404b4a6399b2) (w 0x29de6f8809694cf 0x25a53dc5651ab1 0x33b404b452f8a5e 0x2926524809694ff)) (q (w 0x25a542cab5012d 0x302c04b4a899c4a 0x2ab671f80969537 0x25a55ace29012d) (w 0x159472440978f7a 0x2ae62b28e708f7b 0x36c255ec5651ce5 0x15944304ac18aca)))) (q (q (q (w 0x15962b2890e90c3 0x296a487c5d90225 0x1b12561c64d0ca6 0xb2c37a4a8d951a) (w 0x38dc3f84ad38c0a 0xbfc21584471192 0x232600287f305f6 0x137256ec2ad05dd)) (q (w 0x2bae2ce857d037a 0x2bb62d783cb1c09 0x203a577c2a51c75 0x107a407c0050d06) (w 0x4dc2804b2988a2 0xa4c4854b2d89b6 0x1be002806e9217 0x2b2a3d4c0050f51))) (q (q (w 0x1443d4acb800a 0x8b6002822c90f7 0x1ff2127c005049d 0x1446747fd800a) (w 0x239600288e4919f 0x90a47cc00511f1 0x144214243800a 0xa2600282889087)) (q (w 0xbfa1b6c00506d9 0x141bc42ff800a 0x292e0028a4a86f3 0xc021bbc00506ed) (w 0x1417d4301800a 0x23ee00288fa85f7 0x24b248dc0051235 0x14343492d800a))))))) (q (q (q (q (q (q (w 0x1cf6002873c8d0f 0x250249ec0051279 0x143ca4941800a 0x251600289448f2b) (w 0x325a4c4c0051311 0x144d04b31800a 0x2cd60028ca29343 0x271a5a5c005197d)) (q (w 0x1451a49c7800a 0x2d360028d02946b 0x350a498c0051261 0x145584b59800a) (w 0x13d600284f49563 0x276a4dcc0051371 0x1469a49db800a 0x2dde0028d2296e7))) (q (q (w 0x1ffa5bcc00519c1 0x1466047ff800a 0xebe00283ae96f7 0x372a529c00514a5) (w 0x146464b8d800a 0x29de0028a76971f 0x39524fcc00513f1 0x147184bd9800a)) (q (w 0x1cbe002872e97cb 0xa3a11ec0050479 0x14442428f800a 0x79e00281e6910b) (w 0x2432078c00501e1 0x1466a490d800a 0x16002876c97cf 0x1bda3b6c3d10819)))) (q (q (q (w 0x1fc0374bef84a6 0x1fe17482290286 0x1b1e56b87e70d8d 0x9ca312c0b90c49) (w 0x2cfe0e0867f167e 0x24b2605c0cd00dd 0x436172828d021a 0x24b4146c0cd04e1)) (q (w 0xb2442f42db85b6 0x25d44868b5c9897 0x2d7647c82ec921b 0x31461df803511f1) (w 0x246c17382c516e5 0x1bc469488ce98ab 0x318a62cc38d0b3a 0x198a50cca1900d2))) (q (q (w 0xb1c5204c5b8afa 0x321e5b980fe990b 0x242a645c03501fd 0x31e46fa4c8d9bf6) (w 0xba412289c698f3 0xa8442482bd15aa 0x13cc03748498d56 0x279c00744f3919e)) (q (w 0x325650f8960938f 0x2f4c08d89c700d9 0xab46ed8c951b06 0xf4c0514c9792c2) (w 0x248438c827712a6 0x2de44ed8861005a 0x257464b808f04c6 0x1bc03c80811c3e))))) (q (q (q (q (w 0x2b741738353028a 0x360c5a9870f04aa 0x252464a8bd30236 0x25841568ddb138e) (w 0x28e22885fa805b 0x1f721a9c38d0ddd 0x1a0c55c49c78bbe 0x32561978e5c96a7)) (q (w 0x22ec05c82791101 0x25841568265005a 0x32763878dae992f 0x1b4436a86a91c11) (w 0x258438782ad193a 0x328e02f8a3a993b 0x2d7c4db8ac10b61 0x1aa4264839f0432))) (q (q (w 0x9444f786cf1a9a 0x86665682ad0bce 0x6a403680e91435 0x98c1328ca3134a) (w 0x59c43d49b7855a 0x37e262acc551583 0x315403689a50c0e 0x994131891b136e)) (q (w 0x325c156802d0432 0xb664e89610e1e 0x12cc5ff8e0917f9 0x1c3c64e802d098a) (w 0xeba016c961055a 0x99a10cca890166 0x2f941ff4405880a 0x129c68343ff87c6)))) (q (q (q (w 0x2ff617d840a92c3 0x1bc264bc0cd1905 0x292264ec5a1071a 0xc02656c05f0666) (w 0x2f245d44cb78a6a 0x32fe37e8b569793 0x6f459088f9077d 0x1ff649e87fc9983)) (q (w 0x332637e8d1717ad 0x3ea30fc4a70c3d 0x19cc6ab842b0c96 0xb2456d89631006) (w 0x24e413a88bb1206 0xb42be89b91436 0x22ea325c95d11aa 0x27946bc8691121a))) (q (q (w 0x129c36188190fbe 0x2d405c889f1292 0xb446a85d30cca 0x3e2361c5890cea) (w 0x33445b988f91612 0x2a44475490d9486 0x206c570869b12c6 0x1b0c48688bb032a)) (q (w 0xb432585890a52 0x18c2325c95d11aa 0x83c2e4845f079e 0x26d44a48aa9139e) (w 0x1a446b88803094e 0x4541b7847b0e66 0x1ac11482350132 0x16440e2800f00c6)))))) (q (q (q (q (q (w 0x99445d81810536 0x1a54332890d04ce 0x192c0fd889f0ce6 0xb45db89630dfa) (w 0x15f432d827106aa 0x25d430f422984ea 0x8a404d80b91292 0x227c34a835512a6)) (q (w 0x2edc4b186fd03f6 0x1d5c0b14229805a 0x1b7c2fb89a3026e 0x204c40f88210eaa) (w 0x5f450d84a71392 0x2b405c800f1292 0x24cc48288570136 0x19cc34a80db11aa))) (q (q (w 0x352a09bc02d0dfa 0x2d0461f84530442 0x1dac4da89490dbe 0x200c25384a91042) (w 0x1a446b88801101a 0xac01b89210b36 0x3e445d818d0856 0x4dc486826701f6)) (q (w 0x23e44758b7300e2 0x8a415b82bd058a 0x241442b81fb113e 0x19cc34a866511aa) (w 0xb45db89630dfa 0xa640fd889e826f 0x4de46a802d026e 0x8a66ab8adb1005)))) (q (q (q (w 0x258c30fc87b1701 0x129c1e98b690dfa 0x3a405c894912ea 0x3444a980cd0136) (w 0x7ec44f8299026e 0x3a074c8d5005a 0x1bf44b182c91c36 0x342c080464b805a)) (q (w 0x355c031842b12f2 0x2b6c29488030d0e 0x5cc34346c39036 0x206c36185290e67) (w 0x192c34189628d87 0x257448186c30dfa 0x99c6b788bb1ac6 0x19dc06680c901d2))) (q (q (w 0xa6409b80d112a6 0x235401681fb113e 0x353c6dd88d881d3 0x23ac4b182bd0536) (w 0x3a4349869b0d2a 0x4dc06480cd03f6 0xa6c13240e9805a 0x199435f869b11d6)) (q (w 0x21ec3ca4137805a 0x23aa325cc9b106e 0x1994362869b0536 0xa6c5ec46c3805a) (w 0xb9c0b988ce8eaf 0x5cc6e34795946a 0x24166f482669207 0x2e5c17d84751b69))))) (q (q (q (q (w 0x38f41ef89f30816 0x1ae421588af109a 0x37a4016811b01d2 0x25d666089209267) (w 0x2aac2a489798b2a 0x12244bc8e609347 0x2aac4d18303081a 0x1f7c6598b7b005a)) (q (w 0x9e445d81371032 0xb414c80e91102 0x2a5445d413791aa 0x25e6074888104f2) (w 0x37a4499813712ba 0x24ce0d28904826f 0x24124bccde912f1 0x28a431b49a38352))) (q (q (w 0x2e044de8ca10102 0x32d45bd8d6f03aa 0x241413989a304aa 0xb435c86830592) (w 0x1bf44b186fb1bd2 0x4de09b8979005a 0x2ee2482c19b04cd 0x22ea4bcc5a10382)) (q (w 0x3a444089a384f2 0x16bc07a8b8093e7 0x6d412a81dd18ae 0x4dc4f9819b120a) (w 0x2e3406b8c849453 0x22ec0c688af109a 0x16246bc8aab0d22 0x1f7c33980e911aa)))) (q (q (q (w 0x1bf4554881913ca 0x315a426c02d0cca 0x22be0cd81b70b3a 0x28a44b1884d1346) (w 0xa64074888112ba 0x28a609b88d5005a 0x1f62548c5a914a9 0x27cc584c2550b56)) (q (w 0x24ca09bc1371452 0x25742e485ab1532 0x24ce01688d50ba6 0x268a514c1c504e5) (w 0x3a444081371266 0x4dc0e4889e826f 0x2c044ea8d6e826f 0xc244ba49338556))) (q (q (w 0x20643ef854d1556 0x6944ae85d30d86 0x3a44408447031a 0x252425388d50532) (w 0x994133802d026e 0xa2a2a6c933113e 0xa2e3848d1b0ffa 0x3a4440854d1345)) (q (w 0x227c25386c28a9b 0x1b0e01682910556 0x265c14c84a71519 0x181459847fd936a) (w 0x1bf431789a712c6 0x1974181882f0df6 0x16ac2ae8ce70ac6 0xb42e485d312ba)))))))) (q (q (q (q (q (q (q (w 0x4dc4a4844711aa 0x97c12a80e91102 0x227c14d88eb0a9a 0xadc54e49338556) (w 0x13c44b186fd0dc2 0x2ffc0478c6d09a6 0x158c32e85e1017a 0x19d42d5855f0a66)) (q (w 0x209435c84cb04be 0x254c46a86650ffa 0xa6c475869b198e 0x1ec41fa83030522) (w 0x27cc49986c31032 0x2204223854d0136 0xaac44f84a701d2 0x13c601681371292))) (q (q (w 0xbdc2d781ab18ad 0x151c18889210326 0x13c44ae8a070b12 0x193c3d887df07ea) (w 0x1ff452d88190fd2 0x1a6c25389330d86 0xa6c15588eb113e 0x235442b829104be)) (q (w 0x2524223802d0cca 0x26c0748881026e 0x5fa278c9f30a9a 0x207c17b81eb0326) (w 0x1b1456187e90622 0x1ff46628d0714b6 0x174c14a869b094e 0x24f451a417f8a52)))) (q (q (q (w 0x2f4c42681b312c6 0x215c0d5817f113e 0x4dc4a484470cca 0x153404d80e91102) (w 0x174c14a84f113e6 0x5fe2c4802d11aa 0xbbc51986fb14d1 0x16bc49080f5140e)) (q (w 0x111c33281dd18ae 0x3a444081371292 0x27cc12a86750a9a 0xb446a85d309e2) (w 0x27120f5c95d0b12 0x66c5558bd30fbe 0x174c0bf81eb031a 0x4dc4a4866512ba))) (q (q (w 0xa5434d89f30a9a 0x27ca0bfc8d5005a 0x327a0f5c4f110ce 0xb433286910df6) (w 0x220409b8949088e 0x27cc12a867501d2 0x23ac4ae858909e2 0xa2217bc1eb02fe)) (q (w 0x339462b81870366 0x2f4c490818d0b5e 0x1ff46888547113e 0xbdc40189971466) (w 0x174c2c4852911d6 0x27cc0f5895d02fe 0x111c016866511aa 0x3a444081371292))))) (q (q (q (q (w 0x6f4016c54d0136 0x5fe0478938826f 0x167409b8c571ade 0x2c12016c02d0a9a) (w 0xb44d141378afa 0x198a016c0e91102 0x16bc64740e98d5e 0x50c0a08a5c830f)) (q (w 0x7f41548e148283 0x7ae35784f28367 0x92e12582a905cd 0xa264ca8dc31409) (w 0xb417bc1a30e99 0x13ce628806689e3 0x2dcc0dc8ae71485 0x1b0e15482648a9b))) (q (q (w 0x2a5c007484d805a 0xb4154884d015a 0x13c445d82791102 0xb63848794801f) (w 0xd261a783490815 0x12761db849d0a09 0x13c61d383ab0ad1 0x2c62213c43b084d)) (q (w 0x1bf46ff479584aa 0x28fc209484d927e 0xea41d384370ff2 0x13c45f8841290af) (w 0x104c32784f09103 0x1e3444fcad70fce 0xe940188593068e 0x13c245dc3a9074e)))) (q (q (q (w 0x304a46ac5290b16 0xe94294858b0612 0x2f3a2c5c3ab074e 0xd0a475c4990e06) (w 0x2fea490c6910ebe 0xcbc26e49338136 0x1aa463c49498b3e 0x250a4a9c65f0d4e)) (q (w 0x258e380895d8e7a 0x25d6006800b0efd 0x1a4c35286dd1285 0x2afa4d1c3a90756) (w 0x116c00749a78b46 0x1c46388800e88b7 0x3a0b8c171001d 0x12dc007470b8e16))) (q (q (w 0x117622e800e896f 0x3a28ac515001d 0x141c00747138e26 0x12fe25f800e8a0f) (w 0x3a25cc4b9001d 0x12d400744bb8976 0xf161e2800e896b 0x3a284c509001d)) (q (w 0x139c00744eb89d6 0x13a6274800e89cf 0x3a277c4ef001d 0x142c00744ed89da) (w 0xf1e1e3800e8a17 0x3a1e4c3c9001d 0xf3400745118a22 0x146e28d800e879b)))))) (q (q (q (q (q (w 0x3a289c513001d 0x1464007450d8a1a 0x1186230800e8a33 0x3a22ac455001d) (w 0x113c007445788ae 0x143e287800e889f 0x3a0bbc177001d 0x12b400745178a2e)) (q (w 0x12be257800e895b 0x3a272c4e5001d 0x5a4007416b82d6 0x5e60bc800e82d3) (w 0x3a0bac175001d 0x147400745258a4a 0x147e28f800e8a3b 0x3a290c521001d))) (q (q (w 0x13f4265400f8a46 0x13de27e84f68997 0xf3a27cc4fd09f1 0x13f423443cf89fa) (w 0x131e27e84c688d3 0x1332264c4fd0991 0x13f40bd44cd89fa 0x119627e846482f7)) (q (w 0x118a235c4fd08d5 0x18c5b9446389fa 0x148e3848ad289fb 0x2eba4a9c45b12a5) (w 0x19ac34b49c58782 0x27ce0b98bee8d2f 0x502502c4591929 0x16bc3ca4141828a)))) (q (q (q (w 0x27e603089f88f2b 0x37aa145c2c30515 0x19ac5714a0786de 0x1c5e00f8716947f) (w 0x4ea4e1c9c314f5 0x4d45ad413b8d3e 0x88e34f8222826b 0x3b24e8c69b13a1)) (q (w 0x19e462040ed8cf2 0x29761498c8c94b7 0x14920c8c66b0321 0x18d2534c46102ee) (w 0x29ee037887b0b62 0x1474292814702f2 0x21e43dc892a951b 0x1b4254ec44b0882))) (q (q (w 0x25d24a9c953096e 0x147c23f86a70726 0xe4e1568ac50a4a 0x25d255fc4eb0ddd) (w 0xe4c25d84af1096 0x10c443c879f02ee 0x2a744a9892b088e 0x16c02c80570856)) (q (w 0xab41b3836506c6 0x1a9c3a143938e1e 0x1c3c569c2ad0e87 0x2c2c257897495c7) (w 0x12ec6d74ae78da2 0x2b9e57386a912ea 0x2cc638782ad15c6 0x19cc30784891b5d))))) (q (q (q (q (w 0x1a9c354897b12ea 0xea41d583a50d26 0xb9c15b854e975f 0x22cc39e82551286) (w 0x13fc3e888210b2e 0x1c3c5d786d10912 0x2cc41d28393055a 0x19cc4ae473d8752)) (q (w 0x13fc3ea89e50d22 0x19a41d483a50912 0x2b8c4ba84b11256 0x2cc45d786d11616) (w 0xe4e156870f0726 0x1cf44aecca31789 0x16c02c80570726 0xe4e1b3836506c6))) (q (q (w 0x15dc1e389a715cd 0xab41c986fb12c6 0xd9402c895c8727 0xd9c02b805b06c6) (w 0xf7c25b8b348e7b 0x24ac21584490f3e 0x15c6df869117ae 0xd941b1805b00b2)) (q (w 0x25762ca866706ce 0x20842a782b7077d 0x19cc0cd895d1002 0x153e1c989190e7a) (w 0x12243888449179d 0x17241528df70d9e 0x192434f854711c6 0x28cc3eb89a3173a)))) (q (q (q (w 0x2004401880b1042 0xa962ca86670ce6 0x6044b1cadf10f1 0x2f5c4ae844d0f3e) (w 0x153c45982a51aae 0xd8c02d805900ae 0x19cc0c6836706ca 0xa961c989190e7a)) (q (w 0x21ec1c9c8f905cd 0x153e48d816b02f2 0x1bec380873d855a 0xa961568263054a) (w 0x257625885db12e9 0xc241a1875f1b7d 0x11141d383a50b2a 0x1f2e3e58ab08ebf))) (q (q (w 0xab415289430d4a 0x269e275879e854b 0x227a573c3c70c6d 0x227e33e83a9074e) (w 0x220631e863f1101 0x2f1239ec7110e79 0x15c2c385891476 0xd941b1805b00b2)) (q (w 0x2f125cec2a506ce 0x14a44a1897b1cb2 0x2e7434884f10e02 0x16402b82ad0e1e) (w 0xd9c1b2836300b6 0x20043df87610cd2 0x1cf421b8c1515ae 0xea4152892f0cfa))))))) (q (q (q (q (q (q (w 0x2c2c4ae4baf874e 0x250c4bd89ef0e0a 0x1c1615686fb0e02 0x22044aecb9d0d21) (w 0x1c145ce889f1002 0xa9433e83a9074e 0x24ac497873d086e 0x1b5c3e54705975e)) (q (w 0x1c044a147cb855a 0x200454e895d0f96 0x18ec15284f10fce 0x220632486930c82) (w 0x25725cec5910549 0x1d844f284f10c7a 0xa9433a8829104e 0x2f3c6b38d56975f))) (q (q (w 0x2b1472c8489126e 0x2ebc36e89a31286 0x2e7444083a90756 0x2a7415686751166) (w 0x31a2440c70f054a 0x1a0464d888504b2 0x2204380894312f6 0x1c1638282ad0e1e)) (q (w 0x376c1568a1d0efd 0x359c4ae48818e0a 0x24ac5ed86690306 0x2a743bf89e713aa) (w 0x16402b83a50cea 0xd9c1b2836300b6 0xa943828ddb055a 0x1f2a152c88110f2)))) (q (q (q (w 0x1bec380894312f6 0x12ec36a42a5854a 0xa961528b308e0b 0x1f2e34084eb17bd) (w 0x220628f80810a39 0x22ca442c32f1651 0x2a6c4ba495d9302 0x260620384b5095a)) (q (w 0xd5c0d280b919e5 0xc6c30183af06ba 0x2d524d1c45b0432 0x268a54ec1770172) (w 0xc0c4c049a38af6 0x166c57588b29303 0x37fc41389e50d22 0xccc39289430dfa))) (q (q (w 0x19dc152893f0cca 0xac12a81e49663 0x22cc1a385ab034a 0x163c44f88bb0f1a) (w 0x19dc1d383a51662 0xd1c3c980e09177 0x227c46a878d0fde 0x19dc1d483a7074a)) (q (w 0x25744a140e18b2a 0x24fc5eb86fd04f2 0x22ca44fc677054a 0xd1c4a1803114fe) (w 0x202c4108791109a 0x1654070889f1002 0xcc433b88bb126e 0x116c49788791232))))) (q (q (q (q (w 0xe94215844f08ba 0x250a018c2a5074e 0x21341a183d11302 0x2b5c41087910826) (w 0xe9c1d288011016 0x235621d82a50752 0x3c37a83cd119d 0x21e44a18177071a)) (q (w 0x23545eb889f0dfa 0xc42ca82a5127e 0xf1425a851c913f 0x2d5c148854e92bb) (w 0x1bf46ff8825136a 0x12b44ba8bdf1286 0x2574152893f0912 0x1e7c2cf8d9b0062))) (q (q (w 0x16c02c8057113e 0x25741b3836506c6 0xc4152893f0cd6 0x25d244fc919126e) (w 0x2f7c4c0c38d1a62 0x19cc33b89430f3e 0x16402b889f0ce2 0xd9c1b2836300b6)) (q (w 0x37fa44fc03112ba 0x250c37e86951b66 0x18b437a86770b92 0x212c2d188e5125e) (w 0x1224256897515b2 0x15dc1e3851d001e 0x19ac018895d113e 0x227e152893f126e)))) (q (q (q (w 0x23342d78d791165 0x1bd44728b470c6a 0x3c25689750bfa 0x257449f83c70a3a) (w 0x250c3f48a330062 0x13c43f58827109a 0x19d449b85890a52 0x3fa598c2a5113e)) (q (w 0x2fc015887902ee 0x10ec20c834701c2 0x1e441d483a7074a 0x19d427887ef0f26) (w 0x31725a3c5890a52 0x2d1c034879f07be 0x21344a18b311232 0x162427887eb104e))) (q (q (w 0x16c02c80570cea 0xa941b3836506c6 0x24dc44f85290062 0x166c4d18918913f) (w 0x12b44ba4b318b22 0xc6c2d4851d156e 0x227c018895d078e 0x2e763418bde96ab)) (q (w 0x32c5d7c1a10efd 0x21e41ef88431832 0x15c21d844d0f3e 0xd941b1805b00b2) (w 0x22ca5e9c91906ce 0x161c5988533034a 0x213441389e50d22 0x2e744a186fd0ce6)))))) (q (q (q (q (q (w 0x2f4c152893f0cca 0x2cc6018889f16aa 0x16ac70f86271531 0x3d443c82791166) (w 0x147459a84090172 0x25d41f084ad0a3e 0x257444f8b551662 0x30441a140318062)) (q (w 0x19d42c7856f0606 0x6240db844d0abe 0x78443c877f0356 0xe9413380b90166) (w 0x69419b83ab074e 0x24bc45d887883c3 0x10ac227845d0836 0x16ac0f0489f866e))) (q (q (w 0x19dc4d3894283c3 0x16c02c80570ce6 0x22ee1b3836506c6 0x6840bb8e270efd) (w 0x9e443c80b904ce 0xc444f81e11166 0x11d423e840683c3 0x12d450786c8913f)) (q (w 0x16a455b889f12ea 0x24624d3c45b0636 0x78601889a703c2 0x544256887b15b1) (w 0x2e40bb80fb0a4a 0x2edc4a149a7878e 0x208420c884d017e 0xa941d483a715ae)))) (q (q (q (w 0x33044594a0f887a 0x15dc4d3887904f2 0x2fc5db49a78062 0xe9c21e84191663) (w 0xdc4674b558752 0x5dc0808b9d85da 0x21ec5aa88790172 0x209c426894309de)) (q (w 0x15a43f787eb0f26 0xeac1d389a70a52 0x22ec15281e1126e 0x14a427849a78062) (w 0x2d560bb80fa89e3 0x283c20c8a9d10f1 0x2a761d483a715ae 0x21e45e9c2791165))) (q (q (w 0x103c53b80b9012e 0xd0c36283030912 0x1a6c54e878d1026 0xa6c46688e30ba6) (w 0x250c2a782910552 0x2d1c46a8bd70dfa 0x269c48c83310876 0x24dc33583a7074a)) (q (w 0x22ec152893f03c2 0x250a46ac92f0062 0x2f5c37e89a794fe 0x22cc07082a5127e) (w 0x21344d34a7f84f2 0x22cc53f88011042 0x21e448c80e104f2 0x10ac22e845b0836))))) (q (q (q (q (w 0x24dc152892f11aa 0x38601888bb03c2 0xa441548a651199 0x213441289b50a9e) (w 0x38427589430dfa 0x78449b82a5127e 0xd5a070c0311176 0x1394197884b172e)) (q (w 0x14da20dc3c708b6 0x25d246ac63503ae 0x16c42d1806f09d2 0xd5c1af831711aa) (w 0xf1c22d803109aa 0x25d425a852489ab 0xd34037889f028e 0xd3622d80310072))) (q (q (w 0x11fe23f847d0cc5 0x15cc1a68361172e 0x116c018837d0b62 0xd8244fc4d5078e) (w 0x91c274834d172e 0xc444f8635125a 0xc626a83c708b6 0xf1c01885a31401)) (q (w 0x16542c488b31232 0x24dc07085870b2e 0xccc5e4403183c2 0xc2070c3df1536) (w 0x2a5445940318e26 0x225c1a180bb0b36 0x183c41584a10f22 0xe9c1d28695199a)))) (q (q (q (w 0x24fc38183a90756 0x24642248303054a 0x1c920f0c0310636 0x24642c780e10662) (w 0x7844a189210636 0xc0c18d89190892 0x1c0c33283a7074a 0x386152893f0062)) (q (w 0xf441ef8413125d 0x128444b80bb081a 0x2b5c3eb84ff0912 0xe9434888011016) (w 0x1c0c33283a9074e 0x786152893f0062 0x112c3cf83b110f1 0x16402b842b086e))) (q (q (w 0xd9c1b2836300b6 0x1e1c45942478062 0x161c2c7859b0666 0x198c3578974869b) (w 0x2cc1f188231536 0x25fc30181a10efe 0x99a1d8c5a10666 0x196429a84d596b2)) (q (w 0x2adc0d28a91189e 0x161c1d885911166 0x27621d8c34d1232 0x225c49780bb0eda) (w 0x183c24484a10456 0xeac1d383a50d2a 0xc4152893f0752 0x183c1d889428c1f))))))))) (q (q (q (q (q (q (q (q (w 0x91c0f0834d1232 0x24fc018870301c2 0x322444b40e1854a 0xa9449f84890942) (w 0x33c685434d8062 0xcbc2fd823506ba 0xec62bb894910aa 0xec2278c58909e1)) (q (w 0x2f3c21b879f07be 0x16402b845f069a 0xd9c1b2836300b6 0xa9449f80310e06) (w 0x17ee0e488968763 0xec443c844b183e 0x20a43eb876109e2 0xea41d58ccd1056))) (q (q (w 0xa9449f80310e06 0x2e4a1d8c0e1126e 0x24fc381844b01be 0x22ca06fc031054a) (w 0x24fc3818d57150a 0x1062307c44b054a 0x202c56b87d701be 0x2154497860f1002)) (q (w 0xea41d38577071a 0xec44a180e1126e 0x78206fc0310896 0xc422580df0b12) (w 0xd2206fc0e1126e 0xec1b080b916f6 0x355c2bb896d1166 0x1f543f389e509e2)))) (q (q (q (w 0xc43818bcf0fa2 0x38449b82a5127e 0xd3422f83b11286 0x37e12380df10f2) (w 0x2464224859503c1 0x38449b803101be 0x10241e8885681bf 0x21541a580bb125e)) (q (w 0xe342bb896d112e 0x250c48c84890942 0x13c4666834309fe 0x1f9c41087910fae) (w 0xe9434888011016 0x19941d483ab074e 0xa9449f80310e06 0x37c18180e1126e))) (q (q (w 0x2e5c2d18a628693 0x196c1f183e105fe 0x24fc25085fa8697 0x2ad21a6c031054a) (w 0x33344a185a101d2 0xd345e787d11042 0x22cc48c83170696 0x161c2cb85950b12)) (q (w 0x1c0c1d483ab0692 0x24dc152893f0062 0x2e5a074c0df01c2 0x167c197884b1676) (w 0x28cc659854a8693 0x14a41a5c4f10fd2 0x165c05c84090692 0x24dc152893f0cca))))) (q (q (q (q (w 0x21e4215830301c2 0x37c22489190896 0x3a421b879f07be 0x1641b183650062) (w 0x37e1b3805700b6 0xe8601d83a10759 0x1e7c43c80df1166 0x112421b844b1232)) (q (w 0x16402b80e90856 0xd9c1b2836300b6 0xd2c1a440df8062 0xe8420488b30b2e) (w 0xa9449f86650172 0x198429380e1126e 0x3a6181845101be 0xd26228834914ed))) (q (q (w 0xd242c489e109e1 0x199407488790896 0xa9449f80310e06 0x3a606f80e1126e) (w 0x7845ac85890a71 0x1144074840b048e 0x197432c80e1126e 0x21e2074c0df0cc2)) (q (w 0x1f4422f8247941e 0xd345ac8bcf0816 0x1c0c0f085890a72 0x38449b82a5127e) (w 0x37c330865d0cb2 0xc4074892f086e 0x28341b587d08693 0x273c244847b179e)))) (q (q (q (w 0xea41d3845f015e 0xd3427f434b8062 0x1c0c1d483a50fa2 0x24bc21b82a5127e) (w 0x91a1a6c03101d2 0xcd43bf8b970696 0xd343f384f10a72 0x3a449784370692)) (q (w 0xa9449f80310e06 0x37e06f80e1126e 0x78440583031575 0x246422485950d22) (w 0xe94070893701be 0xc43818665074e 0x2f4a018c2a5127e 0x396c1648879077e))) (q (q (w 0x19d433b89430f3e 0x16402b80310ce6 0xd9c1b2836300b6 0x37e38489428063) (w 0x213406f40e18ce6 0x24fc47587d11042 0xa9407080311256 0x110438940df8e26)) (q (w 0x37e018892b01be 0x704070ce570efd 0x21344a18cad0b42 0x10c460a89d7104e) (w 0xe9c1d480311256 0xa940e6892f0cee 0x3c277887a81d3 0x3a413c8878839b)))))) (q (q (q (q (q (w 0x6f416a81de81d3 0x7860d28867077e 0x3a62bd80e91166 0x35c20f0c58503c1) (w 0x19b437e86950ce6 0xa9449f80311256 0x250c4bc80e0848f 0x2f6c2538299048e)) (q (w 0x166c13c887903f6 0x2e8446681e11166 0xd8c02d805900ae 0xa9449f836706ca) (w 0x15f4018892b088a 0x1d7a070c0e91232 0xfbc32183f30d76 0x28cc55785490a96))) (q (q (w 0xc241a1878f132e 0xe9c1d284450b2a 0x24fc018892b0cda 0xf1c1ab40e9854a) (w 0xd5a123c32f08aa 0x1bd21a4c32f08aa 0x21ec166834b89de 0x21344a1838d0c16)) (q (w 0xd2454789d7104e 0xa94018892b0752 0x23aa166c57701be 0x24ac33687031b02) (w 0xd36152893f0062 0xb361a683c70599 0x10c422082470f3d 0xd8c02d805900ae)))) (q (q (q (w 0xc4495836706ca 0x1ec68c42478aee 0x214c4ba88cf0782 0xe34197884b1a62) (w 0x19cc33b89430f3e 0xd8c02d805900ae 0x15dc06f836706ca 0x165c49888b280f7)) (q (w 0x2464123807b059a 0x38449b818d01d2 0x292432e883686d7 0x250c30581d1125a) (w 0x2a3c4eb8827109a 0x24ac15283a906d6 0x22cc2bb80df0062 0x91c03d82cd0b2e))) (q (q (w 0x24dc0c680e91232 0x197462c436b81c2 0x212c4a180970be2 0x21340d1859f065e) (w 0x1f4456b88211c06 0xdac1e083c711d6 0x1ec16685971166 0x24ac152893f048e)) (q (w 0x3a448c80df0062 0x25e0708937031a 0xdae2928acb0a39 0xc4495842b0882) (w 0x7644b943a181be 0x355c19784551166 0x27941d08dcf11d6 0x1b7441588270fae))))) (q (q (q (q (w 0x16c437e86950ce6 0x25f431686371286 0xc9465383970722 0x3a448c80970aee) (w 0x24fc1d483ab031a 0x37c018892b054a 0xdaa04bc0e1126e 0x373c3af891908aa)) (q (w 0x250c37e86950ce6 0x18b431b838d0b62 0xa9449f83970732 0x24dc06f80311256) (w 0x384018832501c2 0x265c0628b2a81d3 0x126438188eb0fa6 0xa9449f80311256))) (q (q (w 0x3a42bb8322818b 0x3840188303018a 0x396c4a140e9812e 0x9e4701884d10f2) (w 0xc8e15280311256 0x148431988e50de9 0x250c2e48489071a 0x19cc45d8b8907e6)) (q (w 0x265c19186430c8a 0x1e343c78ad71042 0x22cc1848343018a 0x161c2bb859d1232) (w 0x24ac33683a7074a 0x37c152893f0062 0xdae04b80e1126e 0x16541848dd31711)))) (q (q (q (w 0x1ec4a18919071a 0xe9c1d286430ce6 0x24fc018892b0cda 0x38449b80df054a) (w 0x22ca1d0c36b01d2 0x250c191838d1402 0x1e3437e8ad71042 0x165418483430ebe)) (q (w 0xa9449f83a7074a 0x24dc06f80311256 0xc8e1d0836b01c2 0xeb606f82550c15) (w 0x20ac1a487d711d5 0x1bf434a884d1b9e 0x165c45983ad1286 0xe841918919059a))) (q (q (w 0xa9449f80e906d6 0x38449b80311256 0x212c4c0894281d3 0x208403d8e03199a) (w 0x3143e8830315ae 0xeac1e083c711d6 0x24ac152893f0752 0x3a404b80df0062)) (q (w 0x34c45ef897480f7 0x2a3a166c0df09d6 0x24ac1d4892f0cee 0xe3416643238062) (w 0x3a404b80c5078a 0x1e3456b83230b3e 0x24ac18483a70686 0x1ec48c85950062))))))) (q (q (q (q (q (q (w 0x25e1d280e1126e 0x25c4a186731099 0xc241a1878d1042 0xe9403d89190b2a) (w 0xc449582a5074e 0x8b203dc0e1126e 0x1494316863709da 0xc941cb83990a3a)) (q (w 0x24642bb83c7048e 0x10c422084450f3e 0x16402b807b0856 0xd9c1b2836300b6) (w 0x38406f80311256 0x23340cf877e80f7 0x13c43f48a331af2 0xa9449f8baf126e))) (q (q (w 0x233204bc07b0cea 0x1fa45198d790e9a 0x19d4152893f09e2 0x8242ae40e180f6) (w 0x250c2e482c90b52 0x37c3368cbf0d8a 0xaac5ed84a70522 0x16c02c836306ca)) (q (w 0x238c34d836700ae 0xc449582630536 0x250a074c2a5127e 0x15bc42681ab1772) (w 0x3a440987e71042 0x19d415283ab074e 0x25c0708bc500f6 0x16c02c80570b22)))) (q (q (q (w 0x1ec1b3836506c6 0x25e22a8db50d12 0x23e4496803903b9 0x66c0da87c9199e) (w 0xf240bc800e81c3 0x268447c8b4281d3 0x25c45980e9045b 0x25e22a80df0d12)) (q (w 0x15bc0158da10fdd 0x270412a81ab1c3e 0x163c1d583a7074a 0x19d4222858b178a) (w 0x164018892b00f6 0x15c02d836306ca 0x115c5b3424786ce 0x91c459827910f2))) (q (q (w 0x1ec04b891900d2 0x9e40d58962812f 0xeac1d385910ade 0x225a166c07b0cea) (w 0x238c4e488670556 0xb3445981a5159e 0xc449582a5127e 0x16433a84f1178a)) (q (w 0x15c02d836306ca 0x26d43b0807b06ce 0x1bf442688251052 0x24fc04b84eb1286) (w 0x25e03d8675054a 0x1ba166c2ab0a9d 0xbb4551832382d6 0x33944678255078e))))) (q (q (q (q (w 0x69412389190b5a 0x209c426894301be 0x13c45e282a513ae 0x10c460a87bf0ec2) (w 0xc44958097125e 0x16433a83a70752 0x15c02d836306ca 0x2eea06fc07b06ce)) (q (w 0x22cc2c8856f0356 0x209c426894301be 0x30543df89d70ec2 0xe9c04b892f0862) (w 0x24ac15283a90756 0x25e03d86750062 0x1724133809b18d5 0x69406283030ac6))) (q (q (w 0x2f144598997136a 0x161c2c485910fa6 0x1104381834d09fe 0x1ec33a80970932) (w 0xa9449f80311256 0x16c1b1836506ce 0xe941d4805700b2 0x1e470f87c68063)) (q (w 0x2ddc48082531702 0x1a0c13981b5196a 0x2e045598b8e80af 0x247c4aa81a504aa) (w 0x32d42c7858900ae 0x129c3818e2e80af 0x1104334889d12b2 0x1c0c24c8e2e80b3)))) (q (q (q (w 0x362202dc4410cd2 0x266c0918cc30406 0x336c3db87b30eaa 0x385c5c7849b124e) (w 0x37044b388db114a 0x164480805b0116 0x2acc03780791c3e 0xa44156829b02ae)) (q (w 0x31a45c0824b128a 0x2edc33a870904aa 0x140202bc057196a 0x171434840599ace) (w 0x110433487030932 0x25e12a82e680f7 0x2852062c2ad0e0e 0x1c2404b40df834a))) (q (q (w 0x2d441478882812f 0x16243d887d71142 0x16c40c881d0b0e 0x1c0c3328675187a) (w 0x388a02dc4990882 0x2edc65a885f137a 0xbb470f80790d06 0x1044384825500b6)) (q (w 0xaa4148805707a6 0xb2404b829b0556 0xfd42e485ea80af 0x16e25389970ffa) (w 0x25e24184850cc5 0xba417782c7049d 0x92e1e48358848f 0x362a147cc551235)))))) (q (q (q (q (q (w 0x1b2152c2650c0e 0x156a1a6c2650c0e 0x2ea432e85ab0bbe 0x245a1acc6a70d52) (w 0xd645cc87b904f2 0xdb21acc6a70d52 0xd960d083638166 0x197c1ac84c1081a)) (q (w 0xd6635386a91752 0x2ea41ac8b1b0ac1 0x1aa4353865d0a7e 0xa3c6d6834c86b3) (w 0xd3638782ad0d4e 0xd64387805f0daa 0xab457e81a50bbe 0xd9e0bc88f886b3))) (q (q (w 0xd6613c83591475 0x17a1b5c27910dd 0x2bf40d282ad054a 0xe863888704854b) (w 0xa9651d83590549 0x291c0de87190661 0xe961e2852486b3 0xb141d3c1810389)) (q (w 0x6a1d4c27704ea 0xc43cc401b8062 0x176018805c8757 0x1cea1d6c0310e71) (w 0xc439143b18062 0x13c6018879c8907 0x1c722a7c0310f01 0xc438a458b8062)))) (q (q (q (w 0xc4e01883128b8b 0x32422f5c03113e9 0xc45ad45fb8062 0x190e0188bdc8c1f) (w 0x37f200ec0310039 0xc44c946bb8062 0x173e01885ce8e0b 0x2e2a0c8c0310321)) (q (w 0xc448547078062 0x4d601881348e2b 0x2972255c0310955 0x29dc55640318062) (w 0x1c8e3c283aa8e3b 0x221239cc2ad04c1 0x134c39dc59f07be 0xd4e2d083528ebf))) (q (q (w 0xbae0bc825905d5 0xdda013c5a3004d 0x11ec2af81a10132 0xaac4ea476d88ee) (w 0x2ca42bb841a8eff 0x106e1ef859f065e 0x1e061f084ad12e1 0x29ea3c2c5331899)) (q (w 0x1e1e389817902d6 0x149423a86c919d5 0x1e3e38983c7001e 0xd242928b390649) (w 0x15dc22a832f0f0e 0x2b440b4325878e 0x13e23cccadf1aea 0x1dfc08a479d8902))))) (q (q (q (q (w 0x1e746698341012e 0x205c1f380ad0132 0xb1c1ca8adf0ce2 0x256c068867506aa) (w 0xd0613c88890cee 0x5cc3cec0531065 0x7ec364825910b2 0x166c19989290d0e)) (q (w 0x355c34889690b22 0x2544654895a8f3f 0x1e7c2158441086e 0x222433287030682) (w 0x9c3c7434184f2 0x1e3e1e385770666 0x33ba3cfc0b91971 0x3ea3fec2910d36))) (q (q (w 0x2bc3e248178172 0x1a40bb8a1b01f6 0x256c4a880d118c6 0x2224494843b088a) (w 0x20a6215834104f2 0x2e408080370d0d 0xd0413c888902ee 0x23ca41bc8290856)) (q (w 0xa6c14888dd1c42 0x165c34689f70552 0x222441b852912d2 0xd5241bc96904f2) (w 0x3fc425c03711f2 0x256c426c0d102ee 0x20a441b89510862 0xd0413c88890856)))) (q (q (q (w 0x256c22b8798906f 0x258449447998cee 0x214e22e846112a2 0x13ec020807d001d) (w 0x3ec08083e1019a 0x254405c879f1aea 0x214c0bb892912c2 0x184343485792d2)) (q (w 0x122423a84fb19de 0x21341e38525001e 0x229c34d885310ae 0xa6c15588dd11e6) (w 0x1bec14782910552 0x20dc0bb87991aae 0x22240e389690b2e 0xafa41bc34104f2))) (q (q (w 0x14940078d771672 0x16a442683c7025a 0x5dc35c84610f1e 0x214e0308c96857f) (w 0x1f141ce85351ca5 0x35d405c80ad099e 0x1494007847509f6 0x21ec17688f9079a)) (q (w 0xa3c155817710a6 0xca449980f890af 0x18406686870082 0x3e242cc4d309f6) (w 0x21ec0668155022e 0x45e47c804105da 0x2d7c31b811300bd 0x14844c684cf073a)))))))) (q (q (q (q (q (q (w 0x45c03183cd04b2 0x1f1208bc17710b2 0x216613380990342 0x3cc07b847708f6) (w 0xf3412c80850a42 0x18845ba485f82ee 0x19641d38521120e 0x55413a827108f6)) (q (w 0xbb443d8249019a 0x5dc42f868711f2 0xdbc029845d063e 0x217e14782a90556) (w 0x21407980f710b1 0x13a443d82ed11f2 0x217c286847d0902 0x129c08b836f00a6))) (q (q (w 0x117422b895112b6 0x229c15f892910ae 0xa3c154829b0556 0x5dc3cc86910df6) (w 0x222433286b9038e 0x45e41b834104f2 0x9e44448713057d 0x45c41488370682)) (q (w 0xc6c25c8c88857f 0xafc4ad843112a2 0x45c2158829109a 0x9e44448341106e) (w 0x5dc389878e822f 0x16442cd892908c2 0x22241a08837022e 0x12bc098411784f2)))) (q (q (q (w 0xd0621e8946857f 0x14362ec85e10261 0x1e3e34084eb0de5 0x2d723ccc5af15cd) (w 0x1fc2414c3cd0a36 0xa6c41bca1d18e2 0xab41528df890af 0x217e1e6800e90b3)) (q (w 0x241a43cc6a70261 0xccc0d285851406 0x253c15686e28b0b 0x22162be83748dc7) (w 0x1b4458585db057d 0x364a15fcaa50d9e 0xa9436648978bca 0x227e5b886dc8d9b))) (q (q (w 0x22ce0b5817900dd 0xa3a45dc0f505dd 0x233613c887d0552 0x233646682f7116d) (w 0xace4a782b314dd 0x151c555852718b5 0x369c71a48d58cce 0xb1402688f891c7)) (q (w 0x107a026c37105ce 0x1bf436f48e589d6 0x133e1cb84ce91d7 0x1322485cbb1116d) (w 0xd544a3491986f6 0x1b449689a49243 0xb9c174817102d6 0x5ac496492b84c6))))) (q (q (q (q (w 0x1c12497c2e705d2 0x35aa499c105020e 0x1249bc26313aa 0x248249fc8f902f2) (w 0x5da490cda7086e 0x33244a749438992 0x21f41478291055a 0x258e4a588cd11a2)) (q (w 0x10ec38084d901d9 0x246c1b3892a92db 0xd9e466894f055a 0x226c1b382991991) (w 0x2334468896d059a 0x258c06d894b0cce 0x16d42fd49638cea 0x239c4d485450326))) (q (q (w 0x253c35885f30ba6 0xf6c47780070dea 0x1b9420b84d307b2 0x1fbc3f58a330f26) (w 0x6ac70c8cb10fd2 0x2edc16480bf04e6 0xca44b189510d06 0x2334468884f0876)) (q (w 0x162429486750cce 0x26821ecc3371296 0x38d427581790a46 0x239c4a7889b0d36) (w 0xa4414d82ad0556 0x21ec2268c691702 0x2edc72d80d710fa 0xa644c4889a8b6b)))) (q (q (q (w 0x35e435f88b70522 0x17ee2e98a33136a 0x21f41aa8d7b16cd 0x2094348842b089a) (w 0x1bf434a85fb1006 0x19d433388cd11a2 0xcdc034894b0b12 0x10922fdc3d9128e)) (q (w 0x22dc6b5808f0126 0x21f41b3846b04f2 0xab457e8265051e 0x16d44a885fb129e) (w 0x252c2c486750cce 0x251c344833700d2 0xa544c543d987b2 0x225c1d081308b6b))) (q (q (w 0x17ee15f86a70d52 0x1b962d7825515b1 0x1d5c17787fd11cd 0x24ea3f4c8cd11a2) (w 0x13bc17489510522 0x14a43f4887b02a6 0x22dc0ca84890b12 0x149400784750dca)) (q (w 0x247423083c702ee 0x2334468894b07b2 0x12ec43c82be8fd3 0x11d43f4894f055a) (w 0x11840bb8525001e 0xafe1ec891d078e 0xb23f4c5af1545 0x1fae4a7887b055a)))))) (q (q (q (q (w 0x200c34882cb1241 0x199c6bc87031466 0xafc3f585890cea 0xb2e46688d11296) (w 0xb2c03781730c3d 0x6344d782888597 0x79403785f30356 0x24b43f4863503c6)) (q (w 0xb2c45b85af0076 0x252c2c485290cea 0xa2653a83d9123a 0xa441568ae1129d) (w 0x23440ca828f0c3f 0x252c2c48529119a 0x35aa3f5c2bf0e02 0x16bc12a8c8f0e5e))) (q (q (w 0xa244a887eb116e 0x2b82144c3d9123a 0x1d5c0c688e7052a 0x1c0412a86e3191e) (w 0x162429488cd11a2 0x24742d782bf1296 0x29d416542bf87b2 0x2542165c7eb12a2)) (q (w 0xb2c45b82bf116a 0xf6448e82890796 0xab4532894e8513 0x95447c82e70522) (w 0x26d44a588cd11a2 0x369c38086911006 0x252c2c486750cce 0x2e3215fc9510512)))) (q (q (q (w 0x1bf430f816b031a 0x23e41b3892f05da 0x233446882bf04aa 0x24744a585890a52) (w 0xafe4a8828907b2 0x5ea165c25710c1 0x2b7449b82e7028a 0xafa1b3c94f055a)) (q (w 0x22dc1ec891d0596 0xf6612a88b6857f 0x239c0bc869b11c5 0xa4414d806f129e) (w 0x32d455980c51136 0x2e04164894518d2 0x199c45b82bf07b2 0xa244a585890cea))) (q (q (w 0x148c191800e818b 0xafe1e384eb01d2 0xc8e0b584ed001d 0xa2443e82790189) (w 0x18403c89da818b 0x253c12a836715ba 0xab41474289818a 0x22da1ecc94f06cf)) (q (w 0x21f4144861f84f2 0x253c15685fb07b2 0x19cc66489468513 0x239c4a880d5052a) (w 0x315c58282c91ad6 0x6f41df859d123a 0xf66660857d1272 0x2fdc279116e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,140750106206368),(3,1148555360443547838),(5,128657491853459),(6,128657491853475),(7,9445732883617782431840),(8,11953940565911115702281),(11,2353017036080757964170407656497157),(12,10872832007),(13,21762362033678585266511876),(14,387334858533429264),(16,13208400238713586335751),(17,7707716789113857215078563373129787),(18,1153051262348558505),(19,9445791439210440949862),(20,119311374540937),(22,140200350449817),(24,427415755685924351888863206407067406483460),(25,9740205152083120300036),(30,92369178460297),(31,109961364504713),(32,109962438246537),(33,109962438312073),(38,77379960241880348277211309),(39,1153024869438513289),(43,9408600654655286681685),(44,113945981302062516437450784),(45,567629040502223481508663604116018025439252),(46,1751925545827958790),(47,15638241382),(50,124826313813719212006031422),(51,96768365756518),(52,13423403111),(54,1139527264427507858),(55,11678236816),(57,99135754527523827993837585),(59,66498742336049359281455145),(61,37783285762986250428973076),(63,9445588753034463469719),(69,1134990127547465752),(70,130869245464505973024653331),(74,104464745980056),(75,135255098613915),(79,102762974726248130400165907),(81,7933059333877948137574),(85,9297888682611179692156),(97,1252017190694215698),(98,1153046863160336468),(99,5903674260050381267080),(108,963857191877664914),(110,4686035998007800537113),(111,92919806328876),(112,135253420482723),(116,9445732883617312546912),(118,316951037731938662395660656713),(120,119308354330777),(122,109961968525449),(133,10404346509174138716187),(134,75564874335441878674309277),(135,139100973129881),(137,1144045712696524903),(139,1693493106324774953),(140,959382731590189211),(142,703168077861741313346922250257),(146,626473226486880424894330790060),(150,14362927207),(152,1053962173800874068),(154,19042278908019373257129990),(155,12550717542),(156,881451091183166767883663024196),(157,7748657933629921552881087796363295),(158,4686035998007800537148),(159,115457138711701983651422231),(160,103366643687583),(164,135252480958621),(166,67404551139950653372268684),(167,7379557909382296707220),(172,703177749821822150881258446868),(173,871548476862227118711416021021),(175,871548476862227118710610698257),(180,88521357598816),(181,10805829728),(184,10805813344),(186,88520954880096),(187,10805780576),(188,10805715040),(189,5940563246247708852321),(191,92918732972134),(193,871548476862200095464048795673),(194,1053967672365326439),(195,905320293467455641),(199,15237474508084322050083),(200,266421884743309767549925436180803735999758357164507140),(214,1126035162478100684),(216,1324083581899038754),(217,14295605288),(219,92919941062758),(221,96218610196582),(222,11342766182),(224,11208515686),(225,11745419366),(226,783718705347706983),(228,1745053),(229,102762974726247580644352020),(230,77380661267705739653415008),(237,576942928943622281823312289932),(240,15369314406),(243,17181401245),(245,9445881518898898387088),(253,1286297),(260,1153061707574919358),(262,140750106353824),(263,70428046519326764671738004),(264,846771298817638428),(266,465521676315952699018382164108),(268,8449581680389965537382),(272,89464606297067124970258440),(273,7748657933629921552881087796363311),(275,115457138711704186634616879),(276,2596457949944384215644810089177129),(277,1031445275377049801),(278,135254360006800),(280,5192881236963685159697925245632685),(286,842268799306899611),(287,742796666782169733297973993489),(289,102815948341401),(291,140750106239136),(293,65289410742128094764662880),(295,11879686302),(308,11611218068),(324,1153046863160508500),(325,1148553157527691436),(326,104464746012825),(327,17181409433),(335,140204713132270),(338,16980599013),(339,140754468429997),(345,954858239027019860),(351,9445881502405955756128),(352,2535603293493636227464835526787101),(357,9445876990556903710823),(358,17181155424),(365,1157522422356033689),(373,1153025970829140064),(376,10872832067),(379,1417385),(381,13221773458),(382,13355991186),(383,14161297554),(384,15235039378),(393,309054435489329930952084327940960844097060681967255556),(394,11953940565911115702276),(396,1044961021390299300),(399,116561924391109),(400,125358017413317),(401,9445705861470262386784),(402,77379665139024360343650400),(405,9445804936813304217769),(406,179227241021511),(407,118210990497894),(408,14362935495),(409,15369789542),(410,15772442726),(412,520009946500537307541098911380584740356183),(416,963886874463207449),(418,534836342184368728903346888740),(420,70125630574459423805980768),(421,9445881514498905596000),(422,76473819351562374651633688),(425,1153061709118423142),(426,14429962393),(428,1031434277173223526),(433,117111747002517),(434,1031441426414870677),(435,17181941913),(436,33551602663466231138893870),(437,94568200896553),(438,13758644370),(441,12616769557),(442,135251071541395),(443,14698168466),(444,15771910290),(446,135805726679142),(447,139105066270805),(449,263409364281494835454388893334736641538110714181451782),(454,17114718310),(455,128452353245149422426816524),(457,140750106263696),(458,14429937817),(464,1139540461855670368),(465,11007139993),(466,9445723876418326364256),(467,783718705347731559),(468,1107977878384066663),(469,1783483732595408962),(470,1765436344710070278),(471,8449581680389965119590),(472,1805968741356404742),(473,855787295105851545),(476,138548398407797),(477,1513254010118275088),(478,1513262256791060496),(479,12752068710),(481,968391028209033363),(482,14027432032),(483,14027399264),(484,114912455172192),(486,14026940512),(487,941364485729419361),(492,64079304002078295380885549),(494,14647120165776485146642),(503,107598235323379625314517013),(506,12544200349672429617172),(509,102762974757775526815367188),(510,15368290332),(511,1044961022195704019),(514,119311307415716),(522,103367843581523604846297110),(525,968391031362732128),(526,8560307183028459061350),(528,999917878962077846),(531,103367511472574634396368969),(532,844313797104766910084247978009),(538,7261949420227588158694346490978342),(543,1032473428561996332260836057124),(551,119311441764448),(554,119311441666144),(555,119311441272928),(557,119311307448416),(558,119311307055200),(560,119310501748832),(561,977398781112287329),(562,977398781111894113),(564,977398780306587745),(565,977397680794959969),(568,1531274456680013844),(569,124826276785104381853261853),(575,135255098646747),(577,1841997538375368710),(581,871548477969045275582340440096),(590,871548477895258297637496496160),(597,67798335417630530643303592438320824365),(598,121510733455456),(599,139103053766752),(602,121510330736736),(603,139103053717600),(604,121510330343520),(605,139103053652064),(606,9076870068534930620518),(607,139103053258848),(611,9298154428528259072097),(612,8154442781860312612961),(613,1135028616360591457),(614,9298154428527721807969),(615,9298154428528259014812),(616,103367511405016791560798230),(618,1126035161068372130),(622,9076843043636752203878),(623,2576128491667288936085706539925510),(624,34894779011851728648353300423902981272930318041118),(625,12913288357382577635358),(626,122610245099616),(627,140202699612256),(628,122610244640864),(629,140202699579488),(630,122609976205408),(631,140202699120736),(632,1837526928123854914),(633,96768365895782),(634,1148548761293144224),(635,1004422578033639521),(636,1144036915529629793),(637,1144036915530088606),(638,10805780625),(641,9261323995170582331555),(643,122610379333728),(644,141302211256416),(645,122610378874976),(646,1067479020399657044),(647,122610110439520),(648,122609573568608),(649,121510599204960),(650,141302077005920),(651,121510598811744),(652,141302076940384),(653,119311038685280),(654,9445732885817342951520),(655,9445732885817342558304),(656,9445732885816805687392),(657,17114579119),(658,9445723876418527690848),(663,77380587633865029775368294),(664,9076870068534930358374),(665,129208187396260),(667,1071984267951915110),(668,15235047526),(670,1067478471247413351),(676,13134568226422339960868),(678,792726454156927129),(679,1769972933713297474),(690,1144045712696664167),(696,131407277252710),(697,131406874861670),(698,9076870065234516426854),(699,15638012006),(700,131404995551334),(701,128108474212454),(702,2023526),(703,1049464070926041191),(704,128106594902118),(705,1130522268021588116),(706,8449563641799851057254),(709,1806001730732261442),(710,107598678076772488548032553),(716,107599010086637867270250537),(718,15637749862),(719,16577650790),(720,17114783846),(721,16040943718),(722,140203773485158),(723,140203772993638),(728,16040452198),(730,114852675792886373586264109),(738,1751958535203815490),(743,15053106174029839482925),(756,17114710238),(757,262470491963644309505084358662),(764,1825580282690812405835944039596036),(765,64077680585016466613837849),(767,12544348967910376710164),(768,1031442525658071142),(769,1031441426146426982),(771,1130495875447152743),(772,9445881518899972260015),(773,9445881498006969516134),(774,109962437927015),(775,13903864545800483934175238),(783,116559507521561),(786,120960709206169),(788,1044950023857815697),(801,30529029805961730265759748),(803,7748657933629921458304944926089245),(805,9445881521099733803110),(810,1032478869355459468289701797907),(831,130857454297190),(834,130855373922406),(835,10268835942),(837,1603346895534333988),(843,14020102025498220863580),(844,38690238323562511285583892),(849,107599010100150317097525289),(857,1108014716117729467),(858,57430913249733199866814610),(861,484581366410975943123347069784183116185604),(865,1417364),(867,8376927351593282970459234346778646),(868,125909249663177),(870,140754468774108),(881,954856040003764308),(882,77379406898120326785867945),(890,1153061708313116862),(891,62870636635070971071570060),(892,609135717711038861861134155878),(898,262470491963644302907209203716),(899,32039854998554296940249104),(901,17249067104),(902,141304223744096),(904,17249050720),(905,2105440),(906,3501389870579092290673567386909221339546042372),(907,19948973304261590514810884),(908,14429765779),(909,139648178307113),(910,9224362947534483267686),(911,59157542118928731860879056489618776132),(912,15089733908562725355524),(913,1463728159052103746),(914,140203102093414),(915,21270041497080665636292930020198449222),(916,2596440618179518897985284561633316),(917,3514709),(918,2576128492272046993798200480104454),(920,990910679572709445),(921,10805780582),(922,3252489),(923,14757800630218742456338),(924,16979886228),(925,999917329072070758),(926,2072672),(927,126035018123768025208995866),(928,3186967),(929,140754468823228),(930,3350807),(932,2924825),(933,115153431089379335219609608),(934,1417380),(935,3219739),(936,986372990857019539),(937,2760987),(938,3547421),(941,3350817),(942,1022575348745992497062811754541),(943,968391031362732127),(944,3481959),(945,3186983),(947,3350823),(948,2793769),(949,3547433),(950,574473397570513122317489586324),(951,3547437),(956,3350841),(957,3383611),(958,3416379),(959,1286291),(960,8449595192838920413280),(962,8560320698775345209508),(963,1044949473564606560),(964,38387305919409498479984711),(965,3285319),(967,9445881521097653338208),(968,3514697),(969,3514711),(970,110512261349529),(971,124826092412252981700476978),(972,9445795925764081000544),(973,116561655046169),(974,505140291044899408327942021265),(975,8412688192243150422169),(978,109962035609672),(979,263409364515664910702711220642207776411029629382557702),(980,12819325072),(981,94568872820780),(983,933445479859504793384852684860),(984,3449173),(986,2596457946921479298736985873817625),(988,16980287641),(990,77380624446271335833870439),(992,92369849565224),(994,139648849559678),(995,125355198398564),(996,135252682285219),(997,1153061708111732832),(999,89070912028700),(1003,3514721),(1004,1044961019443880099),(1006,129757741351014),(1007,3449189),(1008,107904783424503264880459836),(1010,9445872513899271192773),(1011,3383655),(1012,9445881498006969508009),(1014,117658617004118),(1016,116559105376340),(1017,89070643593240),(1018,12550758563),(1019,138549337931900),(1020,1693422186348159063),(1021,1031448573240443021),(1023,990909026882715794),(1026,7969952794534355320979),(1027,115460643597584540124495934),(1031,140204511084690),(1032,140200350539946),(1034,14056995509797953273944),(1035,972894628239057046),(1037,2596457951153310035264936822022185),(1040,3383679),(1041,1067470223769706644),(1044,1153040815645655136),(1047,316950432235930107864447950873),(1049,7416383839136856023180),(1051,1031440875518107732),(1053,139103590449254),(1054,115460643593079840716890174),(1055,1126035162545299666),(1056,1108014716520022118),(1057,8191327264458147430550),(1059,109961364119641),(1060,140754468429993),(1061,118210990121097),(1062,972895730502148192),(1064,117661167190105),(1065,7969894252137715851417),(1066,8781695138458540515430),(1067,1031440875450998868),(1068,17181941989),(1070,1108014714238320742),(1071,9445732883614561083488),(1072,77380624306646005100716135),(1074,968389382095708262),(1075,15369470121),(1076,4259758152510924064703371286466590236755279974),(1082,1144024266716463193),(1085,1450142),(1088,9445732885817342435424),(1090,91269733965926),(1097,135250735972496),(1100,1053962173263609884),(1103,113945981437185900166365278),(1105,968384431541919880),(1111,11342733414),(1113,11678261344),(1114,140199075192976),(1117,9445633789030669918345),(1119,940873120095325166373106581563),(1124,1139499776368328793),(1126,140751716851796),(1127,17114325136),(1130,107603622263554153680511012),(1132,137451571470506),(1135,102265454215226),(1138,77078097771412606093410400),(1141,115457101809208839960903742),(1147,8191322758109136601190),(1148,1564816),(1149,140754468315296),(1151,77380587638362029581074456),(1152,14429962387),(1153,972870438513442961),(1154,11342733460),(1155,8560320698774942449828),(1157,116559508078676),(1158,92919001432212),(1159,9372022480062891016295),(1161,16980345005),(1162,13208400242012121243718),(1163,1139548708125474840),(1164,8670965126723062169697),(1165,17181409440),(1168,954867581117472852),(1170,9445881514501724487782),(1173,5192923325111300024258005931589728),(1174,11879653534),(1175,1153025970829336672),(1176,118210990252134),(1177,2150123604822501335320604474130436),(1178,1153060608197337276),(1180,11342626918),(1182,11678261405),(1183,1153026520585150560),(1184,17114669233),(1185,66801195268999681261404313),(1188,8560307181928007909478),(1190,881490688558824596560239435812),(1193,9445872493556493942880),(1195,127556637712486),(1198,9445732883618118344800),(1199,17114808422),(1200,20771662145633012813227876524625338397),(1202,139104798343341),(1205,140202162593894),(1206,4685995468910360191049),(1211,117657945514073),(1213,140754468954238),(1214,9445881513400602271846),(1215,1062977070777794662),(1217,109962370818149),(1218,13909331477518141128740),(1219,3121529),(1221,114852675792886373586272315),(1222,1135036313546424476),(1223,140754468946156),(1224,1153061708111528038),(1226,9445795925764081000593),(1227,3416405),(1228,871548476862218111511825719321),(1229,3481957),(1230,135254360178835),(1231,14647012050793696116740),(1232,14429831312),(1233,1031441426145919072),(1234,1026915284316102803),(1237,1108003167420047512),(1238,2941285),(1240,140754468454576),(1241,1153051262348238993),(1242,3416445),(1243,76472380284824053840314470),(1244,88520954921062),(1245,102765963355508643472253010),(1246,135251608363152),(1247,17046626407),(1248,15369314470),(1249,6937113983237732256552517451874326),(1250,1153052361860161737),(1251,139103590187110),(1252,14020102025496744124445),(1253,963880277393449032),(1254,990910679572709523),(1256,2596457949340068704134306480930842),(1257,9076798002144061595846),(1262,316950432235930115561029345305),(1263,871548477969045276132028710937),(1265,113945612425733335698653222),(1266,3449209),(1267,14295728275),(1268,9076770979996407218326),(1269,2596457946921811353640012016230425),(1270,21270183535851542438757256940415844384),(1271,17114833132),(1272,117658684162150),(1273,936841641494454412),(1275,14295728281),(1276,7674750851107746095244),(1277,1139545961427255459),(1278,21270224100671354205007912149505785888),(1279,17181286560),(1280,1153052362061512873),(1282,9076766468696171503718),(1283,8634121187518869840077),(1284,756693258352721960),(1285,1153052362330144937),(1288,14362271847),(1289,2474709017822220544144454808125460),(1291,3088725),(1292,968391029215666279),(1293,10939973734),(1294,12617719955),(1295,2072724),(1296,117108324352147),(1297,968391031363149926),(1298,1107977878182740071),(1299,12544240881519320178708),(1300,9076653863863087022183),(1301,990912329042010260),(1302,109958210052137),(1303,1135009364772757533),(1304,12617851043),(1305,3416421),(1306,17114300576),(1307,127555094257800),(1308,77380587633863379367034982),(1310,9408970009754893353000),(1311,1032479775680835256241600561188),(1312,104464947372182),(1313,11745435798),(1314,255046176864330879080394727460),(1315,125907370319974),(1317,8560262138232535400584),(1318,140754603163886),(1319,1603338098971279396),(1320,792726454156943496),(1321,15234908262),(1322,8560320698775009566884),(1323,127554960040072),(1324,16913301621),(1325,2596462901100041495323103640150054),(1327,114852675792886372512530491),(1328,972894630654935187),(1330,114852675801898520173576237),(1331,1108014716520284262),(1332,9445723872020011360352),(1333,115457138711704186097770583),(1334,4228177943),(1336,103916331548700),(1337,12617883817),(1338,17114063001),(1340,103365704179860),(1342,1062952328209211555),(1344,16510312598),(1345,1044931881915932808),(1347,3137917),(1348,8449568162993879007334),(1349,900808996184825928),(1350,77379812735497147649933408),(1353,115457138711704185225273406),(1354,15369314452),(1355,12617883811),(1356,129757943210147),(1359,8707894644217054699668),(1360,3121493),(1363,94905362591999278646181930),(1364,114852675801898521180602428),(1365,1603340847884836900),(1366,1126024166086713446),(1368,140754603163836),(1369,17114079391),(1371,129208187396292),(1372,1107977877578735719),(1374,69219342060617927582621799),(1375,77380661420849021799030880),(1376,11879587993),(1377,309517654213071936775535353876),(1378,140754468946140),(1379,8449599696438547857613),(1380,1053962173263970376),(1381,122607426191521),(1382,140202900865211),(1383,1532068),(1384,1153025969554137233),(1385,17181941995),(1386,137451571470490),(1387,3383639),(1388,633895425966095133300089233584),(1389,1032480683002389265717458739241),(1390,140754468339872),(1391,14429765785),(1392,2596462903820161541497008299548708),(1393,2072811),(1394,108205022599511867673821254),(1396,1153051262549885097),(1397,124258102878310),(1398,905332389907341457),(1399,140754468700347),(1400,102762421346446116274118676),(1401,812120101421584147896101838865),(1402,102762421346442267177754644),(1403,972895731106496665),(1404,107598678076773038438522948),(1405,309517654655852345188011106340),(1406,2072740),(1407,16845881510),(1408,11007139988),(1409,1144042409799172196),(1410,16510312614),(1411,316950433490362758519331454996),(1412,15369314467),(1413,1153060609606656188),(1414,990910129817329812),(1415,1112510068736827588),(1416,114852638899398225428971549),(1417,114852675792886372848066589),(1418,9445795944457926213803),(1419,846825343594380069245912014918),(1420,8560194570494699421849),(1422,115457101809206639528230974),(1423,8560194570494699421841),(1424,110512261349521),(1425,1144045712361414830),(1426,137454121836754),(1427,140754468700333),(1430,63477776523861256272513163484960849951),(1431,7047448962611205562504),(1432,2088983),(1433,115457138711690440658632763),(1434,990910679573217442),(1435,1126035162142490787),(1436,8560284664479895593158),(1437,9076793500193768792262),(1438,1135024216703516796),(1439,7748489605217978261790201287196774),(1440,115457138711705835902058558),(1441,135252682334377),(1442,87971199082632),(1444,9298154428528259072029),(1445,116009819480210),(1446,9372081031802963378322),(1447,995415926924345531),(1448,102762974748764479068282905),(1449,1148510274225070183),(1450,972861642219094112),(1451,114852675801898521180471356),(1452,1126035161068355733),(1454,140749300826256),(1455,1153052361323290800),(1456,484618585038254266976980523600410250084373),(1457,71031402511887018530930834),(1458,2596457951153826611658495611338840),(1460,2596457951152867254853227287904276),(1461,9445881513400602067119),(1462,14429962399),(1463,117657945448533),(1464,3137913),(1465,11678261401),(1468,17114833084),(1469,117112149713044),(1470,1032480683002335215376782557204),(1471,108203214782563847118823462),(1472,17114202272),(1473,963857191877664917),(1474,1108003167218630805),(1475,881448370804924729788666847273),(1478,110512261333150),(1480,1153060609606779037),(1482,102762974748767778006278164),(1483,1053962173867958469),(1484,1053962173263708200),(1485,115457138711701986201788447),(1486,77380661200134151915905161),(1487,58492847021105095271810230176469745680),(1488,1876141),(1489,479165427428918230971432000754586971471888),(1490,107598678076773038303813667),(1491,107598678072269438676475945),(1492,1053968221517553861),(1493,1540282755446382614),(1494,103363891265576),(1496,116558433779753),(1497,1135035763589218428),(1498,9335183030162460082276),(1499,2089110),(1501,2089126),(1502,8707894651365222940836),(1503,1062975419295498403),(1504,761199056936648728),(1505,138548666662953),(1507,139102986240040),(1509,7859258841836089974932),(1510,12544308438262711230531),(1512,125906699231380),(1514,12683935772),(1515,13872528069059850985545),(1516,1153024871250657433),(1519,1153061708850094302),(1520,990909029164441747),(1521,107598678076774687773073476),(1522,125908242702482),(1523,140754468282525),(1524,115461233893394898830147678),(1525,125357748199465),(1526,77380034168492421826535621),(1529,1126035161941205205),(1530,16980418729),(1531,959368986084155450),(1532,1026909785482362908),(1534,7969952822022749978770),(1536,316951037510582242059179712585),(1537,871548477969045276132096270416),(1538,1153060607526346940),(1539,886400735498763035597200875593),(1540,107900983327660189825146950),(1541,95667780509840),(1542,1022571721747150195846537592854),(1543,990910679707459780),(1547,16979959977),(1548,14295531673),(1549,1022435877098930329),(1550,38690238400132501983690840),(1551,871548477895258300936769216537),(1552,37054826845408350561438958887478198304),(1553,959382179283705925),(1554,114852675792886373586591836),(1555,1053962173935091798),(1556,1153061708312854687),(1557,1126035161941205139),(1558,31133566489239492302782484),(1559,9445872513898667016349),(1560,114852675792886372848328764),(1561,1112507869512106132),(1562,972894628037730454),(1563,118780098020886115820675078),(1564,871548477895258300936567914521),(1565,109962908074121),(1566,7707880206266945763076401764466748),(1567,114852675792886373519163437),(1569,140754603163883),(1570,1153052362061250641),(1571,126034243374027727887212580),(1572,135252682203289),(1573,17114144921),(1575,77078282319927483605622948),(1577,855776848537370768),(1579,127554691580068),(1581,137454121795686),(1583,972864940955304072),(1584,972865491113812104),(1585,118211795796121),(1586,871548477969045275582340005917),(1587,7221379650771543236786418746949652),(1588,17114300592),(1590,9224371956933029175443),(1591,777463219196379063835288641562),(1592,15369470115),(1593,9371783744745506840637),(1594,1112484776747786402),(1595,1139541563179401385),(1597,21270183535851542438757254739513311261),(1598,1044928033423917201),(1599,12544348967910376710169),(1600,115154907256802178608382014),(1601,65289373713512167852130448),(1603,972873187292528776),(1605,7969754636150751019153),(1607,8560194570494699405465),(1609,1148553160682152146),(1612,999917878962200774),(1613,140204511772847),(1614,1153061709118160998),(1615,140750106353840),(1618,108505446138378965351972886),(1619,130307430449349),(1621,2596457951152719667388187985289241),(1623,1144007225158811774),(1626,17114194089),(1627,15369789586),(1628,8412688192243150422164),(1629,13171551798107648524348),(1630,294039359974751091526189386406822727663676),(1631,14020097521899197399100),(1632,13490266214),(1633,13134568225872584286281),(1635,2535603290470288584192343247396889),(1636,314474553264236059777560969261),(1637,9445809455258419200176),(1639,16510140575),(1641,122060220711059),(1643,31405607858369791250091547909589499936),(1645,102762421346442267177754649),(1646,841834289289466077568756686868),(1647,1153060608667132061),(1649,1044945076458168472),(1650,1044945625811288209),(1651,1112518865903722660),(1652,107598678076772488548261924),(1653,1144042962843959422),(1655,309521885859327508242703425577),(1656,8449581680390569533588),(1658,109962438385801),(1659,9113736533434378551460),(1660,1144036915731415198),(1663,130307497607292),(1666,2596457951152682773895092763861012),(1669,905319193217540233),(1670,1153060608600146108),(1671,102763306790159455309299732),(1672,881516070650823149021578207252),(1673,37783433399995283477897301),(1674,777463219196383572382852685850),(1676,1153052362061488304),(1678,75566940555442764249710789),(1680,1026937274548166740),(1683,9445804952208547651729),(1686,1053967671761666148),(1687,1053962173263577112),(1688,1153061708313092311),(1689,14130782477844977737801),(1691,1153051262549885073),(1694,140204578537635),(1695,9335106465120168116248),(1696,968391028745904274),(1698,7895936133009253769302),(1699,519972726879294643526573485491114769743938),(1700,529902416081260367648156778536),(1702,140754468831419),(1705,125357748199527),(1706,12618144956902162472982),(1707,13872528069059850993705),(1709,76776124651994073097543806),(1710,846815670748801462532628119574),(1711,12617834659),(1712,7748489600081334899592928856531006),(1716,963863240063991894),(1717,954856040809250900),(1718,115154907216264833153146968),(1720,2596457951153826611656295782744124),(1721,106393183441624262758826016),(1722,118761685459092),(1723,8449581680390435315910),(1724,13134644787066249257001),(1726,113945612398711187842842662),(1727,118761551372441),(1730,15302557813),(1731,7707944579147365280365010823684125),(1732,13134545706773861965860),(1733,125905155538984),(1734,8412616112100734443564),(1735,107598235323386772274356229),(1738,75565907353110006476275858),(1739,9335106469518751998149),(1740,1031441426146427043),(1741,68916889258322026468835528),(1742,7969952822025300287636),(1743,11007107219),(1745,1144003376062832766),(1746,1144017670318006398),(1747,116558433886297),(1748,115457138711701986202050622),(1749,9335119974269178806296),(1754,122060287959187),(1755,90719507546152),(1756,316951038063980059568843890724),(1758,12618036868861838139465),(1759,13872528069060052295753),(1760,1135000025904070780),(1762,959355791273533464),(1764,1044931881915941027),(1766,1134996176539451420),(1768,1139548708125507612),(1770,114852675792889671651598413),(1771,103368729025234195102474310),(1772,6494015113553259995281),(1773,16979927203),(1775,564565947767651419570452988041),(1776,110512529809561),(1777,2596462903820678117882869701902383),(1778,84022521314141358921023511),(1779,8412688192242478907539),(1783,1603372183966228548),(1785,574473397201542202150809305240),(1789,94905362591999278646140963),(1792,963866537726501010),(1795,139104127500388),(1798,1144003376331268222),(1800,883922437347187605057835679766),(1804,13208332681419566948390),(1805,135252682252451),(1807,125905893925000),(1809,963858841145106578),(1813,1026909785281077351),(1815,310368426671689280234072842794520241963068),(1818,2535603293493636227464836533420061),(1820,1135037413527871660),(1824,9445804950007443751057),(1825,294039692342597266566112623630429551607868),(1826,9224227824150619791507),(1829,21270183535851542844558601114628628505),(1830,8634067138275356352716),(1831,1067482315444486307),(1832,7969952822025300287635),(1833,8707894651365222940835),(1837,17114521753),(1839,125358554259597),(1840,7220854769332968556382571364810788),(1841,118211795427476),(1843,1212477),(1844,13909421561056030588988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446912 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa22279c25509e5 0x23444a580c507b2 0xc3c2f543d9919a 0x1c54111854908de) (w 0x1f7c5a0813b13a2 0x1944295852d0ef6 0x206c4098819104a 0x19cc37e8a6515b6)) (q (w 0x239c4a882b70d36 0xa6c5c082ed1136 0x9640b982910556 0x654343828f00e2) (w 0x21f41ec88b71a42 0x199c42788fd0bf6 0x234414485d3018a 0x239a062c94b119a))) (q (q (w 0xa6414a889b03ce 0xa2614d828a83cf 0xa2e43d82d50695 0x1c9402f8bed12fd) (w 0x78430f430f871a 0x6f42c2434b818a 0x241c2f0879c87b3 0x11be199805f0fba)) (q (w 0x38d423f876d0a41 0x18dc2cd850d0ab2 0x342c03e842b123a 0x1fc406480f901f6) (w 0x19cc23781a104be 0x2e04332869b12a2 0xa4444d894f11ce 0x18c030825902e6)))) (q (q (q (w 0xa3c0fd885910ae 0xf6445b86870afa 0x314199805f119a 0x31a1a5c34b10fa) (w 0x139c1a940c78082 0x18bc11a8b2287b3 0x132c243446f8aba 0x9d40b581470cae)) (q (w 0x23c47c8b8d05da 0xaac05e80910126 0x323c165886704ce 0x11bc28688590696) (w 0x6942d589c104aa 0x107a0a3c0c50dae 0x251c1f284e519ee 0x1a44215843b0892))) (q (q (w 0x51c48e80690b1e 0x1434554881913ca 0x9540f3846f0b92 0x23440d285ab1382) (w 0xd2c33c86d7119a 0x21644a786fd0cca 0xf3447c4147818a 0x5dc17685650c6a)) (q (w 0x187a1f2c34b0dae 0xb0444d4585828e 0x21f41d183e503ce 0x2334468891d0b0a) (w 0x253c34a86650cf2 0x51c45b859110b2 0x161606285330696 0xb5c1638d0b01fd))))) (q (q (q (q (w 0xa3c1aa80d1058a 0x38d42158437128e 0xe8c1f281e71136 0x199433c88cd11a2) (w 0x164442c894f0d2a 0x14cc1a58147116e 0x22dc5d88585018a 0x143454c43e5828e)) (q (w 0x23340f388d08b0b 0x17ee0628859129e 0x339c54c81c5199d 0x2484274800e8e2b) (w 0x23e45b986910856 0x9e440c887d13ca 0x172428686271552 0x96443d85fb0e2a))) (q (q (w 0x199433c83e50492 0x31442c894f0dfa 0xd2c0a388b70b22 0x17ee069827087cb) (w 0x96443d83a711f2 0xb1c2fd46278492 0x199421b8e348bf7 0x18dc48786348e2b)) (q (w 0x17ec0378715079a 0x16441d38719128e 0x2ec2397c627116e 0xb1417688b702ee) (w 0x79c3bf889b0e5e 0x253c34a88cd11a2 0x189c36b867910b2 0xf9406281a10fe2)))) (q (q (q (w 0x38d23abc34b028e 0xb143ab876d9242 0x79c3bf889b0e5e 0x19e436b88cd11a2) (w 0x21644a786950cca 0xd2c0a388b70b22 0x3141f281a10fe2 0x327c0a0887a87cb)) (q (w 0x1cbe14d81419236 0x19940bb82d70ed9 0x1db624485208eaf 0x25b40768d7109a6) (w 0xd5431589470876 0x1d5c48e866505da 0x2ec414781fb1136 0x79c37e83e50b52))) (q (q (w 0x22dc2c888cd11a2 0x21644a78695028e 0x1e761a58679018a 0xf3441088070a41) (w 0x35c471a88010912 0x1a5437e86650d22 0x11fc2868bbc8fd7 0x306c2108525074e)) (q (w 0xf3456f868901a2 0x10ac21d8449128e 0xadc47c82c50fd6 0x7ec44d87570f3a) (w 0x1a40f38bb1051e 0x16441f285a9123a 0x253c34a8147116e 0x2334468867910b2)))))) (q (q (q (q (q (w 0x16120a3c34b018a 0x9644a081c503d6 0xd2c06282550492 0x2544164868304e6) (w 0x5ec1e241eb828e 0x143409887570c66 0x326c45b86af0b22 0x1bc3028cb50c12)) (q (w 0x79c341834b0cea 0x239c34d88cd11a2 0x31442c894f0e5e 0x226c16482ed1566) (w 0x25440f58c690556 0x387c4854131828e 0xbb4098807902e6 0x51c4a882c903d6))) (q (q (w 0x115415f40c5818a 0x51e15a86ce8263 0x79e2ad83910c59 0x7ae26983b50a39) (w 0xad605680c91219 0x6d447c82531bb1 0xad465787c51482 0x3ac52887c4857f)) (q (w 0x3344968267195e 0xafe15a8caf057e 0xd2e4cb8a330e3d 0x2a41f781930e09) (w 0xfcc1fa83d507ae 0xe4633789971466 0xf962ce81bd1081 0x1c8424984a509e1)))) (q (q (q (w 0x14b400a80a107e6 0x34442a48be30c9e 0x1654184866f0a8a 0x13f44494015888a) (w 0x2c021f7c8a301a2 0x1dfc5188caf1c1a 0x1c4c4ff44938556 0x10241ef895a894b)) (q (w 0x1f1227ec42b087a 0x1b92286c9e71462 0x112c27e83c7095a 0x13f6444842b10ea) (w 0x2b622adc1a50a65 0x16ac2374585878e 0x143238fc1a51382 0x31fc4ad4721855a))) (q (q (w 0x6e44d080b312a2 0x1f644e08ce50f8a 0x16244b481a5152a 0x16bc66089bf1c6a) (w 0x2224225866504aa 0x291c4b44757857e 0x1fe45eb83310b1e 0x24a438184110cee)) (q (w 0x26fc2c78e348eff 0x32bc62b479d8cca 0x1e740de859d0e32 0x1d5c494877f12b6) (w 0x2c4c40c87b113ca 0x2224332844b0e06 0x2e323abc69b057e 0x143419184fd04be))))) (q (q (q (q (w 0x10f44a883c712b6 0x2224215844710ea 0x254227ec713057e 0x17c44ad8823198e) (w 0x270412f865b0d12 0x1ac0dc8b8d04e6 0x16dc2b2811305ce 0xf1c3cc86350b92)) (q (w 0xafc44485af1982 0x1dfe38982550d72 0x17242e9871f12d1 0x16f458a471f84aa) (w 0xfc03183cd03ee 0x6d432c81dd0316 0x99c05987c51356 0x302467445bd857e))) (q (q (w 0x18cc2ce85f30652 0x1c4c41447ef8c6e 0x10343f088d48ffb 0x208c67583210b76) (w 0x16543fe87ef1c72 0x97c4b483e31972 0x16f40c681a5195e 0x19dc66389510a1a)) (q (w 0x1ae415f88890822 0x1dfc49482550cca 0x237438f869b09fa 0x16f647987570e26) (w 0x149425a8e4f0be1 0x1f143e481b505ae 0xf7c2278e51195e 0x16544b089510a1a)))) (q (q (q (w 0x24a446e86b912d2 0x44c31a450d8d12 0x16ac2ad81e119c6 0x1c4c12a82bf0a1a) (w 0x2682286c4fd0efe 0x14341e6862119c6 0x143627e877f057e 0x2542116c6890459)) (q (w 0x25842df85c117e6 0x18cc2ca859d0aca 0xf3417689690c6e 0x143411681791366) (w 0x24a42de895b0d12 0xbdc46e84fd0efe 0x1d5c34d82550e26 0xbde45388f318e6))) (q (q (w 0x305c386893f1255 0x253227ec2ad17ea 0x2d443d9899b0e1e 0x19bc1bf82ad07a6) (w 0x1b4c1b889188a1b 0x1a24331853d030a 0x24e427e850d12b6 0x9941bf8093011e)) (q (w 0x25440368969031a 0x2fd457e82ad1bb6 0x229c15f88890e42 0x2540dc823c830b) (w 0xa6c15f8ad511b2 0x23c657423d857a 0x195c56782651502 0x25bc17b829b047a))))))) (q (q (q (q (q (q (w 0xc820c2c493030a 0x2cc59a840d08b6 0x16b452a423d8012 0x2b541d98094857f) (w 0xec4944095857a 0x11242ca8d7085ef 0x12cc6ad44938e06 0x13f44bd8b9089fb)) (q (w 0x9e40c288c289fb 0x51a29ec8890a1b 0x1c3c4bd84fd0bb6 0x287454b87c4828f) (w 0x156e5b9810089fb 0x2a418883fb1b1d 0x16f61e2831e87f7 0x282a09bc1bd026d))) (q (q (w 0x112434845bf8e26 0x1c364f387ce8da7 0xb9a38fc713127d 0x1c7e12a871f0e26) (w 0xbb2390ca970e19 0x13fa3abc71302ee 0x7a42f5407580ea 0x2b3c478477f83da)) (q (w 0x21f23f0c8c11b82 0x117c08047ef8dc6 0xa6c50e48078076 0x1a7c44388f10fc2) (w 0x1c3c42c47e18d2a 0x21062ed8d3e9053 0x104c324856714d5 0x208456b84d90c9e)))) (q (q (q (w 0x1d603a85008827 0x29c22b3c24516e5 0x95417248578536 0x21e61e3862c90eb) (w 0x24144038e510f9d 0x5dc22e80b916f6 0x225e12a8e1e9127 0x13ea466c7870a41)) (q (w 0xdbc1e2852102a6 0x23561e38524878b 0x52c43d48e388b6 0x2d417482ef025e) (w 0x14e40db894891df 0x243e1f182fe920b 0x24660ba83c9001d 0x1ba490c3c900dd))) (q (q (w 0xd0a0b4c17502d2 0x23921c2c389070a 0xe2622783df0d02 0x7742a6803516b9) (w 0x8e01188de91cb 0x2df2495caa1117d 0x3dc4864937894e 0xb842d581e501e6)) (q (w 0x1e944b687c49277 0x2e4486493f8fda 0x24342318756921b 0x243616c835505c2) (w 0x2e043878a59127d 0x3cc0ee81b50eae 0x3c449d890d0192 0xb641aa82e109e6))))) (q (q (q (q (w 0x1fda486c2e1030e 0x26d415a83a30046 0x16ac52c86911006 0x7740f281b50b0e) (w 0x1c3c47c82bd006a 0x10ac37d825510ea 0x2434279867501e2 0x134c66940238e26)) (q (w 0x9c40758266921b 0xb6c0ee803511f2 0x240c60580fa85b7 0x3443f6490396e6) (w 0x24ee16d81b50192 0xad401a822d0fd9 0x6d4011893b01fe 0x24ee16d81b916e6))) (q (q (w 0x1fdc3e78d050fe1 0x2bf41d180b90fc2 0x1bec06d81c7056a 0xa44481809b036a) (w 0x75c01a88f905ca 0x6e45b9802301fe 0x1e921d1c93b05b6 0x3fc01d83a3056a)) (q (w 0xb6c0dc8b73036a 0x2bb43d243a38046 0x13cc208812d05f6 0x1bc064893b036a) (w 0xb6c0dc83a3019a 0x18fc6528e188fc3 0x1b1c40086910c7a 0x1f84194843b127f)))) (q (q (q (w 0x3ac49681e50b0e 0x24ec1d180bf019a 0x6e448181ab0df6 0x13cc33a802305b6) (w 0x163c33a893e8747 0x368a3f0c43b0652 0x1bec3f080bf176e 0x6e448181b50356)) (q (w 0xe8c279802305b6 0x2edc17b80fe9207 0x334496818685ef 0x2dcc1d1890305ee) (w 0x1e9401182db0372 0x6d448182f70192 0x8c16d81b916e6 0x322c11642f78746))) (q (q (w 0x1c244ad490381a2 0x2dcc48183a305ee 0x8e01182db0372 0x8c45a82c915a1) (w 0xbde2b3854c85b7 0x1ba055c2b10155 0xe8e066826b15a2 0x239449682d50519)) (q (w 0x153601182f7000a 0x15340dc80230745 0x75c2318c608747 0x8c56882ed18a6) (w 0x159e1d1854d05ee 0x23e401a846301fd 0xe8c17b8c190ace 0x2dc459945678822)))))) (q (q (q (q (q (w 0xb5443048b58d22 0x954176486191f2 0xb6c2b3886111cb 0x13cc01182f7000a) (w 0xec23080fe8acf 0xd40eb8b5c90c3 0x75e2a682f70046 0x240e348864913c5)) (q (w 0x3fc2b3845d0189 0x75c01182f70746 0xe7e1cf83c49277 0x1bdc4b388fb00a6) (w 0xa443fe85ab0fd6 0x23e415b867d0822 0x239416a81e50b0e 0xe8c07f842b0ace))) (q (q (w 0xbdc00284f305b6 0x27ca1e2c1d70046 0xb5447c81290ffa 0x3e407f856711ca) (w 0xbdc00283a303ae 0xf1445041298046 0xb540f285ab0252 0x8c17b800511ca)) (q (w 0x1fac49343c583ae 0x30b40298895055e 0x1ff437b83c5073e 0x104404d81ab0522) (w 0x161c47c82b70cfa 0x218447282d503ca 0x3e407f842b0ace 0x13cc16d854d0746)))) (q (q (q (w 0x75c01182f7000a 0x2c0a094c1291276 0x24ec0948929185a 0x218447282d503ca) (w 0x1416d84f30ace 0x26c2a681ab0046 0xbdc1d181d701f2 0x358466e80c48253)) (q (w 0x20044018821132e 0xfda1e2c6670d22 0x265c24d85679ac2 0x200c45088619042) (w 0x1ec6df80ab1002 0x118c1e2894b0cd2 0x10ac14880b90e02 0xf164df80690136))) (q (q (w 0x1fac02982af12b1 0x351437b889d073e 0x10ac14884570ffa 0x7942c389bf056e) (w 0x4a412a82ed11f2 0xe8c0eb80ff01f2 0xbdc002854d036a 0x4a627982db0046)) (q (w 0x200440188611129 0x19a403d86910156 0x1c041e28463123a 0x10ac14881290172) (w 0x1a413682b70136 0x7942c385ab137e 0x3e412a818705da 0x6d41d181d701fe))))) (q (q (q (q (w 0x8c17b80050a9a 0xb6c0c284f305b6 0x2ae09e89668047 0x74c01a88f904e1) (w 0x133472641298046 0x61e1bc837706da 0x75e5218b7301f1 0x75a16dca43190d)) (q (w 0x8a17bc0c9015e 0xbdc3d2839f8336 0x117408043a3923a 0x1ee46e043c582ee) (w 0x8c279896d0cca 0x1c4c42f88f88a9b 0x35fa37bc1770eae 0x35a417b854d08ba))) (q (q (w 0x1a463183a30046 0x1f121d1c2f709e6 0xe8c1cf854d9896 0xad46b543a385ee) (w 0xe8e2d780230746 0x3184525892d1505 0xbdc51b8b7308be 0x1f8437d8ad090c3)) (q (w 0x1e943f681ab04d6 0x24b40378a8303c6 0x2dcc16d8c61017e 0xbdc2798a19146e) (w 0x1c042a648e590c2 0x2fc05c81d68a9b 0x1fb43d2854d0fc2 0xbde17b84f31432)))) (q (q (q (w 0xbda2a6c25f03ad 0x239422e81e30356 0xa3217bc25510c2 0x2a0c496828d858e) (w 0xbdc430c0230302 0xbdc15a87f085ef 0x229217bc3a310c2 0xe8e44e88a7027a)) (q (w 0x2dcc0e8825f05c9 0x75e01181d70372 0x8a2a6c54d0045 0x1c3c5a64861834a) (w 0xaf416481b5056a 0x2bb4231426d84da 0x1534136800488c7 0x75e0dc8b7303ae))) (q (q (w 0x1e92136c4630ead 0x6ac1ae87ed0fc2 0x32417d80bf03aa 0x13cc068812d036a) (w 0x75c13582ed0df6 0x8c0e881b916e6 0xbec037812d04da 0x32406680d104d6)) (q (w 0x6e40da81d103ae 0xbdc1f5802309e6 0x36243ca87a483af 0x71c6c587c7031a) (w 0x129c57d879684db 0x37043e785d30d36 0xa6c15682ab11be 0x1a4437d80050522)))))))) (q (q (q (q (q (q (q (w 0x9b43ed8a331006 0x362c3e38e2b0a52 0x71c3f683d31b6e 0x13cc33a8023031a) (w 0x10ac0eb82f70cd2 0x3c61cf82b501e2 0x1f1c1a285af0f49 0xbdc0c687ed10c2)) (q (w 0x75c146892d03c6 0x3c416d80c909e6 0x3c6011819b0046 0x23e40f1c3cd0a49) (w 0x3c2136c4fb08ea 0x1b8a078c1d715be 0x75e33286690816 0x82c0fc8c331609))) (q (q (w 0x17cc26882390fe2 0x1a444008ad7181a 0x163c194843b03ae 0x1fb41bc82ff0f4a) (w 0xec279867505f6 0x2fc0e9828d00de 0x3ac07980d10192 0x23e417686fb05ca)) (q (w 0x76409480ef006a 0x8c0cd802301e2 0xd61e680848047 0x3fa075c3271af9) (w 0x193414340ef82ea 0x192414240f18502 0x40c2f540f38ca2 0x52c1384103820e)))) (q (q (q (w 0x1ac32d8c750132 0xe9c2be41298012 0x3ba0e9c27104ea 0x9ac119806f1a16) (w 0x3fc1938dd681df 0x1bc68581750496 0x75e22b8d7482eb 0x1eaa0ecc3310ae9)) (q (w 0x82e0d381f98342 0x1c4c38f82130c6d 0x24b458f4239849a 0x1c72125c2c711f2) (w 0x208c11e424d889e 0x5743a58b108503 0x14ec2818662850f 0x10cc2e98cc6856b))) (q (q (w 0x18dc2db856485b7 0x145c17642f78c6a 0x11f427c43458a2a 0x27a21aec4250842) (w 0xf2c4fc439f889e 0x118e47c82dd0867 0x11f647c82d90595 0x1c4c279c8b305d9)) (q (w 0x1bd435784f68a07 0x13ca28ac2c9149a 0x16b40f244f38e16 0x15363888adc8a77) (w 0x140c46786ed10bd 0x15d638986051166 0x2232326c45d16a9 0x237409e83b3052e))))) (q (q (q (q (w 0xa3c38487130c36 0xe321d9c35511a6 0x4f438a88dd0b22 0x38ba30dc67711a2) (w 0x6242c886fd0aba 0x1a1c46e81d3038a 0x186453a80cd051a 0x21ec12c82490c26)) (q (w 0x2f54253861b0eae 0x19dc21883b30522 0x23440e3835511a6 0x626462869b0cca) (w 0xfbc11981531a15 0x1a4211835515be 0x114c631868907be 0xebc46b43b381a2))) (q (q (w 0x9ca1d7c5970b22 0x2f54108455d846a 0x184e4f387aa8423 0x1aca30cc07111f1) (w 0x2134465461b866a 0x10c4222886f11a6 0x1d4596860e8d67 0x135c34e848b044e)) (q (w 0x1b8e50e8bac8917 0x2b7c0568d5f0f55 0x289c46b471d83ae 0x2874132820b0136) (w 0x1eaa105c99704c6 0x234c56f8181143a 0x1184077474b8416 0x268c0968d7681df)))) (q (q (q (w 0x184a3cac3c708b6 0x14d415f485f9462 0x237e2c0890490c3 0x116c38883c70a39) (w 0x239626984d9096e 0x70429c85771291 0x2e44d58b5891f7 0xf8c32d8b4b04ce)) (q (w 0x8940d8490587be 0x182a112c5690ada 0x113c60745698e16 0x6ac5bf81bc9277) (w 0x1c243568c42927f 0x13bc43d86329283 0x1482374c7090dd2 0x251638485231166))) (q (q (w 0x92a4a4c7130f31 0x246a125c1bd0b02 0x22cc46d894d855a 0xb1437d87010dfa) (w 0x14824b0c2c911ba 0x1b045898489079a 0xb5c16c88db0cca 0x200c4da8291055a)) (q (w 0x200441086e109a6 0x1b8615b86730d3e 0x21bc4b1c2791151 0x23444fb885f12e3) (w 0xf1401b88ca92e7 0x199434887f90876 0x232c22f83ae92eb 0x398c46989750b36)))))) (q (q (q (q (q (w 0x19cc13c886f0172 0xaf446289610dc2 0x223447c82c911ba 0xab446d88d10392) (w 0x162406f497592e6 0x161c47c824b19ca 0x163c52388d692f3 0x25e446583310b2a)) (q (w 0x19cc469843d0d22 0x21bc4b082c911ba 0x78446b497b8046 0x113434885950b1e) (w 0x92a4c0c02310de 0x22a44c088cb0596 0x1b8446d866512ea 0x25844b982ad05b2))) (q (q (w 0x23e446e88c50ce6 0x72444682c9057a 0x112c28146e191a2 0x8c43785890d22) (w 0x199437083bf0cea 0x234442f82ad11b6 0x14ea4b9c25300c6 0xe44b988d701be)) (q (w 0x19944c088cb04a6 0x234442f82ad11b6 0x14ee37083bf0cea 0x2a5443080b30f55) (w 0x1a442c488d701be 0x14ec11688d3087a 0x8c43789811196 0x199437083bf0cea)))) (q (q (q (w 0x234442f82ad11b6 0x25ce65a85028a77 0x1bf438188dd04aa 0x217c15688db0dc2) (w 0xc0c6f7497591a2 0x2e0c46b8be104ce 0x290c11685ab01b2 0x2524031806b19c6)) (q (w 0x1b841df80230a06 0x7244468b131466 0x1b0424486bf0b92 0x25d429d8803136a) (w 0xa4414d88c50d36 0x217c15688db0cca 0xdaa29dc25511a2 0x14ec45481d3019a))) (q (q (w 0x217e370887b0492 0x25d613380b906d5 0x14ec45488d110be 0x98c0c0861290bf) (w 0x14ec4b1461391a2 0x193406487aa9313 0x269e33b8e351327 0x99c1d788d30302)) (q (w 0x21bc05c835508be 0x23440e4888d1312 0xa4429d88a90dc2 0xa6c462869b0cca) (w 0xebe30982ad11b6 0x22341aa89a711a5 0xa4437088d10392 0xa6c462869b0cca))))) (q (q (q (q (w 0xdac12f82ad11b6 0x232c2cd86130302 0x25d429d88a9075e 0xebe29d88a911a2) (w 0x14ec454897511a1 0x1a244ce8bfc9313 0x264c43749a787be 0x269c469843d086e)) (q (w 0x10ac4c4818104be 0x1b844688613075e 0x10dc3ab886e875f 0x1a24469885f087a) (w 0x184e37083af04e6 0x38d43ab8e010a05 0xa4415688db0d2a 0x388c17249898cce))) (q (q (w 0x7e446b898913ee 0x2624064836a9313 0x23440e4888d0c26 0x2eec46e827110be) (w 0x22a42be85910ce2 0xebc13986890a76 0x14ec45489750dc2 0xe411643af91a2)) (q (w 0xf4c0f288cb11a6 0x277445485870b1e 0x19a437e82791ae2 0xebc5ea84a70522) (w 0x236c14d88c50d36 0x25ca29dc67515fa 0x23744b1861380ae 0x2bf446d83af0a76)))) (q (q (q (w 0x14ec12a89628a77 0x21ec0a886f48a77 0xefc4b146e1871a 0x26c133453b8a76) (w 0x236c1d78b6910bf 0x29d443d48d195fa 0x1c0c46e89738eae 0x234c1e988d10dfa)) (q (w 0x1a6c29d886f06aa 0x2f5414d84a7118a 0x2bf446d83af0522 0x3446ae453b84c6) (w 0x252468c3af017e 0x2364171893d045e 0x8be0b5887a812b 0xbba03fc07f05cd))) (q (q (w 0x1c0445982e390f6 0x166c45448d98df6 0x1f446581e5127b 0x17cc2c386350796) (w 0x35c440988210dbe 0x258446d89c9094e 0xb5416c8bd515fa 0x19cc34f82630522)) (q (w 0xaf447c88dd118a 0x19a429d82b70592 0x110435941e5875e 0x14ee1d7842b088e) (w 0x35c401b85910d0d 0x2314080869b094e 0xab414d825f11b6 0x7941d7866917aa))))))) (q (q (q (q (q (q (w 0xa4401188a90a76 0x3ec066887a8d67 0x79447c82ed04be 0x40236fc6fb0a76) (w 0x1acc36f803704be 0x19dc0bb853b03ca 0x1ace230884d11a6 0xb1416388d911b9)) (q (w 0x1b7e37d82e90592 0x20c48c8cf90a49 0xbbc16482c711f2 0x5dc230884d05d2) (w 0x5d44dd81008107 0xf4c2308063006e 0x1acc389808282eb 0xba411782e68d67))) (q (q (w 0x1c4c171422f8e26 0x8bc16282c71166 0x23664e488da85c7 0x23145ea82ad12c2) (w 0x236a48cc3af057a 0xebc5ea82ad18fe 0x22a24c4c99712eb 0x262417149938e3e)) (q (w 0x262646986b310de 0xebc334897b12c5 0x7124d4c22f134f 0x134c29184f304aa) (w 0x386c05f897d1756 0x1a0c5db8bbb078e 0x1b1437d88dd0b92 0x129c34d89dd197e)))) (q (q (q (w 0x1ec446d88c51032 0x2f544ba82ad0536 0xf4c29d81e50cd2 0xa443dd83af11a6) (w 0x262440189a9134e 0x235a4bac6b310de 0x26743d5497d83f2 0x26a63448e1b1313)) (q (w 0x26be29d81e512ea 0x23e416282cb0389 0x92c4b149b38592 0x11d437289629377) (w 0x1acc43780e90a4a 0xb14459897508aa 0x1c4c4d788f90792 0x228e68588a28d67))) (q (q (w 0x3aa4bac9bb10dd 0x1a4472f835b0356 0xe42d78b210a52 0x37c0d2897908c6) (w 0x228c4ba83cb12e2 0x7941d7866907d6 0x23e416382c50a76 0x237435987010ce6)) (q (w 0x25f201cc2dd0592 0x21bc4548a1d1aae 0x209c4f289a712f6 0xb6401c88d31666) (w 0x14ec0f283af0cd2 0x19cc15e88c5056e 0x1acc16488dd0e02 0x269c147886e8073))))) (q (q (q (q (w 0x209c4da89e51232 0xadc4698b33104a 0x237438082bd118a 0x2dcc45140eb8592) (w 0x66c4d9871885bb 0x9e44548db70496 0xe407582dd10de 0x14ec0f282c5058e)) (q (w 0x26a40f240398d66 0x1eaa075c0390a76 0x2b5c20a4463811e 0x15c3fc88dd1002) (w 0x23c2c48a1f11b6 0x71c6db83bf01be 0x14ec0f280bf12c6 0xf4c33b80390d66))) (q (q (w 0x15e1d780eb11a6 0x57424d842916a1 0x2edc46e82110e02 0x19a402b82710302) (w 0xe4359853b03ca 0xebc07588d307a6 0x17d41c087a680af 0xfcc27f807502b6)) (q (w 0x104c4cb87d70ad6 0x2004401880b0fce 0x15f410f85910d22 0x9c413a81d30356) (w 0x8c1e986770cd2 0x56e24d84d90e02 0x2b5c46b88011aad 0x14ec06488d103f2)))) (q (q (q (w 0x7e638080231152 0x7e40ad81fb1119 0x7941d788c71072 0xe435983370a76) (w 0x22a407588d30cee 0x56e02b886f0046 0x1c2414481890a29 0x386c2318a1f11b6)) (q (w 0x23743418a75176e 0x7941d783eb02b6 0x3ac01c86b30a76 0x15c43780231152) (w 0x1a244b688d28073 0x232c1d786690afa 0x166c6df40578072 0x209c45489e501d7))) (q (q (w 0x19a44b68a93037a 0x19cc01c88cb075e 0x1d2c1b5415b8e02 0x36fc40189b51232) (w 0x7941d788a90b36 0x19cc01c88cb0a76 0x1a41ae41f98e02 0x7e401181bd08d6)) (q (w 0xadc163815b11a6 0xebc1f5827504ee 0x231434f86d70072 0x35720adc0571502) (w 0x36dc40080d515ae 0xebc33481c71302 0xe4465853b03ca 0x56c05f87010ce6)))))) (q (q (q (q (q (w 0x234a0fcc1f90423 0x200456b8d551312 0x844454859b1b7e 0x19cc01c88cb075e) (w 0x386c0ad80bf0e02 0x15c29d81e503f2 0x14540c488da80af 0xd5414d8a75055a)) (q (w 0xebc1f58709051e 0x237416480231152 0x184c1df415b80ae 0xebc13c88a904aa) (w 0x287c46d815b10de 0xb2470d8bb708c6 0x79402b88dd0d06 0xb244b940578a76))) (q (q (w 0x266c6c481bc82b7 0xfd413c87b31152 0x7940c683af0612 0x62601c88cb0a76) (w 0x2940c480df12c5 0x236c253853b03ca 0x1fc5ea83af055a 0x15c385868304e6)) (q (w 0x21ba06fc2c9176e 0x37e02b80df02b6 0x22a20c4c057045d 0x20bc13c8d8d034a) (w 0xa6c15688c511b6 0x14ec0f283af17aa 0xab446d41e58072 0x6240f286fd03f3)))) (q (q (q (w 0x1b7a108c0df11ba 0x37c46e86fd03f2 0x844437805702ee 0xab446c88c483f3) (w 0x26d40c4829b17aa 0x166c0fc8dbf1006 0x84443780231152 0x19cc01c88cb075e)) (q (w 0x36fa0c4c0df11ba 0x21bc4f28023127a 0xebc48c81e51032 0x237433980391196) (w 0x200a0f2c18901be 0x234c2cd8dbf0416 0xebc011871d1152 0x19cc02b80391196))) (q (q (w 0xe60f280df11ba 0x79402b836b1325 0xe60c489610072 0x15e0b6871311dd) (w 0x1654369843f1005 0xf5c09c819081bf 0x54c27b41398c9e 0x174427841898de2)) (q (w 0x103a0c8c6970d7a 0x116c3c041e58172 0x82e38587ca83f3 0x8461ef844f0811) (w 0x147c29284ef1241 0x15ec4bf42899166 0xdc2ad435d8636 0x1c444a9436b8172))))) (q (q (q (q (w 0x103e59d8b0c875f 0x2c62209c4a11331 0x1a2459b41bb8376 0x10fe2698520882b) (w 0x25604a82bd0219 0x762086c19d10c1 0x14e40e0857d0d0a 0x7662ca86d2833b)) (q (w 0x3f607d8cf501f9 0x16f21e7cd27079d 0x24cc0904463878e 0x6640c985d50406) (w 0x1d544cd8d891986 0x11141fa87b70f66 0x6245ef41218612 0x2f341c841898bfa))) (q (q (w 0x265c33385950612 0x21fa1c8c5d50b9a 0x274a27bc87d089e 0x1c8c18a44ff889e) (w 0x1c3c42442f385e6 0x14ee5bc8184862b 0x1c322adc2af0071 0x15dc1a4456b9462)) (q (w 0x10b41f94349878e 0x1d411387a68af7 0x59c0a88c828b7b 0x94401c416780c2) (w 0x126433686bc8d2f 0xd640de86f88d67 0x1b7e1528a3886b3 0x3a37cc689083d)))) (q (q (q (w 0x35b4532416982d2 0x240a386c6fd0ce6 0x3a38ec6750c76 0xf1c0e6472389de) (w 0xa643da41cd8e16 0xdb41bb84c68e97 0xce62168338898f 0xbf2216c90f1669)) (q (w 0x21ea3c0c00d0016 0x1e1c31b852109d2 0x209437344e98e26 0x10e463d477d8efa) (w 0x1a5437f815d09b2 0x1e9e1e38a688873 0x1b7a14ec29d1439 0x1b3641d86cd1b2e))) (q (q (w 0x192e2d087090c95 0x136c2248af30905 0xd1c00883428f57 0x115c1ef879e8023) (w 0x228415580568f6b 0x58a02bc489094e 0x1a420b1c3b10eb2 0xf1c0b44759913e)) (q (w 0x1f2e33a891482d3 0xe2413c29915b5 0x2c9c01c45e38bc6 0x69e0d380389073) (w 0x12844f6815709e9 0x13ac37584490e06 0x21fc320863909a6 0x19cc444838d0cee))))))))) (q (q (q (q (q (q (q (q (w 0x2ab41c685e90cea 0x2b3443882970cea 0x21ac33b887f07be 0x20ee33988890392) (w 0x21dc424c57710a9 0xe3433b887f1076 0x20ee33a86731112 0x20ec42ac65d12bd)) (q (w 0x20ee33a86731112 0x19cc444867510a9 0x1c2c27586f490ab 0x1c0c24c8cd690c3) (w 0x2184269807f02ae 0x1c242f4827509ea 0x21dc22282c904e6 0x20ec43e88551092))) (q (q (w 0x21fc32086710c72 0x19cc444838d0cee 0x1a9414f44f58cea 0x22241c684f5110e) (w 0x34ba14fc6730cea 0x17840f344f58976 0x13d231cc05f03cf 0x176c4c744af895e)) (q (w 0x1c4425d84af122e 0x2b1415688fe895f 0x92e23e824a8977 0x11f61e385770f0d) (w 0x12be38884af0975 0xb2e38782cb1981 0x371420089fb1a7d 0x13d63878a1f0976)))) (q (q (q (w 0x21fc0c68b2f0841 0x134c26c80df00d2 0x27f443b846b00ce 0x1c0434f82cb00f2) (w 0x55c44482b711f2 0xab40028b7905ce 0x2f9c438886b0936 0x369c14f831504aa)) (q (w 0x13d443e8669095e 0x108641488830e1e 0x1b3a320c18d15f9 0x2aac2e486d5069a) (w 0x1c046ab88031466 0x1c3c2578da7053e 0x2de4444434d90da 0x245c367434d869a))) (q (q (w 0x26dc12885e7009a 0x1cbc48d84bb024e 0xab4387834d143e 0x20a444184210c82) (w 0x8c4489404d89ea 0x17bc157870f04a2 0x37145e087388463 0x21b41568ddb13ce)) (q (w 0xabe32b804c84a3 0x326c29185110dd1 0x16a46f9434d9166 0x10ac1c488510843) (w 0x1a4098812c8977 0x216448844bb8976 0x99c5f2840a89eb 0x16a431b45ef8172))))) (q (q (q (q (w 0x129401c4671878e 0x5323c3c1770dd3 0x21ec02882ab016a 0x2b6459c8037099e) (w 0x3c1af835708ea 0xf1c2d487a70f2a 0x1460bb84a50e26 0x5360bb845d102d)) (q (w 0xbd617a82f90ad9 0x17ba17cca1d0fed 0x20dc50e8c7105f6 0x12960d082fa86bf) (w 0x5dc40b82670196 0x32e05c83df0816 0x288a267c1b10add 0x22dc45c88b10766))) (q (q (w 0x1f0c20b43b38046 0x41404e83db011a 0x1aa4617408d84ba 0x25432b8148813b) (w 0x52653e8038812b 0x165418487af1b7d 0x1a0455f43db888a 0xfdc3278b868f87)) (q (w 0x343a327c9971466 0x12644cb8a3316c2 0xa441b98d0e9077 0x265c24c87af1076) (w 0x1b642b747af9006 0xca456b87e71b7a 0x2a0414d807e8adf 0xe2424c2bd160a)))) (q (q (q (w 0x68c01c42a98552 0x67e0cf80388347 0xe2151c2a30071 0x17b401c42138426) (w 0x179e2f380388bdb 0xe22eec5dd0071 0x85c01c421d843a 0x86e10d8038842f)) (q (w 0x7ca0fbc1fd03ed 0x7f40fa41f383fa 0x6a60fe81a883eb 0x17c20f8c1f10071) (w 0x7f402945f183fa 0x7be0f7803880a7 0xe2025c04b0071 0x90c01c485594ae))) (q (q (w 0x93e12780388487 0xe2430cba10071 0x85401c486f93fe 0x223660b8038842b) (w 0xe23a6c74d0071 0x378401c426984d2 0x22a65398038913f 0x30f2462ca790071)) (q (w 0x7f44d248c783fa 0x23460fe8e389197 0x492469c9650071 0x2a5c01c412583fa) (w 0x7f60fe89b691af 0xe20d9c1b30071 0x1b0c01c4247848e 0xa9e15380388d87)))))) (q (q (q (q (q (w 0xe227ec4fd0071 0x1c8401c42b38566 0x8e611c80388e43 0xe214ec29d0071) (w 0xe7420340398462 0x7c410d42318732 0x1adc1cc839b0546 0x197c2038b351c9a)) (q (w 0xa8c0f88d948437 0xa8e04982fe83e3 0x2d321ccc0b91b89 0x68c45e439b8166) (w 0x28743e348d9834e 0x10a40e548c5918a 0x1bec41c87f68853 0x1f042cb8d570ff2))) (q (q (w 0xdb41bb84c9113e 0x265c40186770882 0x2d43e7849b08e2 0x132605c87f10136) (w 0x161c2f687f90fed 0x1f1c0d3855f0ac2 0x11c44cb88030992 0x126c04d82fb0602)) (q (w 0x2e43f880b50f9e 0x1fb422c8af68603 0xc0617e82ff0602 0x1326180855b04c9) (w 0x35c22f6c30104cd 0x126438186691cce 0xc045e587f10882 0x36dc2cb82ff05f6)))) (q (q (q (w 0x69c3e384c90fee 0x1a5440787c4834f 0x13243fb81a70d26 0x19dc57b87ec834f) (w 0xbf417f85ed034e 0x19dc0d3826685ff 0xc0417f84590fda 0x2841fb41a78f4a)) (q (w 0xc3bb42ff87ae 0x29405480a104f6 0x2862d585328007 0x2a638982f70a05) (w 0x1b0425082ab114d 0x200c4da86650522 0x22439b42f7822e 0x20b401188348113))) (q (q (w 0xb2461485148603 0x626356818887af 0x13264ca8ca715d9 0x62228ac0091451) (w 0x164c603418986f6 0x164e46580bc8a67 0x2f62055c0ab12d1 0x1bda2f6c2e91582)) (q (w 0x214c43d875704da 0x15945af426d82ee 0x2f6412c87a88def 0xa6409a45ed8bda) (w 0x2a4c2808075044e 0x1a5437f84d9027a 0xa6c2f641358932 0x1b3c66f8bb48bdb))))) (q (q (q (q (w 0x276158809d1c0e 0x10e239bc7fd0c6d 0x5e410647778532 0x10142af47a98f52) (w 0x4243a783ac880b 0x6542e98a3e8213 0x165c39786e918e6 0x2c525474f8e26)) (q (w 0x1abc69e834f06a2 0x182c4928d190312 0x1c242bb896b0c96 0x2e620c4c5a1071a) (w 0x13413c834f911a 0x195c41c84c10f72 0x156c36786a70d52 0xe41a743518bce))) (q (q (w 0x156c36786a70d52 0x21ba1a7c2790bce 0xe402681fb1286 0x1a9c35486571072) (w 0xd442f3855b0d9e 0x1ccc1214039869e 0xd466a488c2869f 0x15aa305c48b0e09)) (q (w 0xa3c2c9464b90ae 0x1c3c1568afd143e 0xfac01c81c70b27 0x213444a47338e1e) (w 0xb2c44a480f913a 0x122438088f901be 0x2ac429d82e7031a 0xab457e8ac50e3e)))) (q (q (q (w 0x1c3c45086750cd2 0xb2e399888b04aa 0x374241cc5e51ba2 0x1b5417386a70dee) (w 0x20e415682cb13de 0x1c3c399888b04aa 0x22640928b4e8597 0x353458582a70bb6)) (q (w 0x1aac150870f15de 0x184a092c8290596 0x9e444582550592 0x21ac150c125114a) (w 0x9e444542cb82b6 0xa8615088a68c27 0x229c51a8ac10059 0x225a016c2a110d6))) (q (q (w 0x228444586ab8076 0x163c2c48591112a 0xa4442b869b1ae2 0x21ac01686f78cea) (w 0x126438184410542 0x229433488a70596 0x28743e7402d824a 0xa82165cc710543)) (q (w 0x182a150c261033e 0x208432a87d70622 0x2004401880b0f5e 0x1ba424c84410d22) (w 0x85c44781ef16e6 0x1f3c0be819f0292 0x174434b82a1015a 0x162429485d30b96))))))) (q (q (q (q (q (q (w 0x20c406d82cb1142 0x1bf433a86691122 0x494452802d0d2a 0x68c309417d8b92) (w 0x22942e9886b04c6 0x184a0f7c17d024a 0x7bc450886b10ce 0x3b444e417d82fa)) (q (w 0xe94290845709a6 0x1c4c0bb8463088a 0x16a403d8895063e 0x2efc54c8e530b0e) (w 0xfac05e87cf0a6a 0xb437e86750cd2 0x174c45082910b92 0x26c09288a50552))) (q (q (w 0x343a0f7c17d04be 0x11bc18187131256 0x9542d589c10ac6 0x21ac22382791116) (w 0x26c12f81ef1b3e 0xb437e86d70cd2 0x228442b82910b92 0x22940be82a90ba6)) (q (w 0x9e443541ef824a 0x9b43fe8520842f 0x5dc23d84810ce2 0x2641d181150e26) (w 0x32432d86890252 0x222c31382171572 0xb436b8267034a 0x228414d82910b92)))) (q (q (q (w 0x22940be82a90ba6 0x1f3a150c1ef024a 0xa8418fc2670342 0xaa42e988a103de) (w 0x5f609288a502fa 0x339428189a10745 0x225412a824b0372 0x6942c3858f18ae)) (q (w 0x9e44f2888b0d22 0x2aa438688191142 0x19d433482910552 0x229401686fd0dae) (w 0x7be223817d024a 0x9e445088671115 0x23aa150c2950e1a 0x1e5c189827f0bea))) (q (q (w 0x375418883ed0922 0x330c2a286bf0d7a 0x208451989b50caa 0x14a434888011006) (w 0xa841fe88a10b12 0x19d4334883103de 0x229401686950dfa 0x7be223817d024a)) (q (w 0x19d42c48d13045d 0x494452802d0d2a 0x181c722427f82fa 0x22844338265017a) (w 0x223c42b82bd04fe 0x7be43583eb03de 0x22842c48d130f0d 0x1a5433a8bd50596))))) (q (q (q (q (w 0x5f409288a5005a 0x1114407427f83de 0x344c0f7842b0862 0x1a540be86750b12) (w 0xa8609288a5005a 0xa5444787130419 0x5dc150870d0522 0x19d433485891a26)) (q (w 0x494452802d0d2a 0x83613f81ef02fa 0x36fc2158431101d 0x1a5433a8d130d22) (w 0xa44554881913ca 0x7bc10688a10596 0x229401686fd02fa 0x1e9a0bec669024a))) (q (q (w 0x122424c827f8e26 0x1a3c2c786f7112a 0x83445082cb02fa 0xb437e866903de) (w 0x2282016c125114a 0x24c5f24125834a 0xa9457e826518b6 0x232c036417d8666)) (q (w 0x20e3888afd0106 0xe4036817f0b25 0xb41f5817d04ca 0x1b6156870f051e) (w 0xaf4087417d862a 0x5f4445827910d6 0xc243d7406d80da 0x1b445285970cd2)))) (q (q (q (w 0x174c612410f8882 0x5f64da8a330d46 0x32744c886af1131 0xb9414883a282ff) (w 0x2e0403683550eae 0xb4343825902e6 0x228c2cd889483df 0x126422083a31ae2)) (q (w 0x229434a86fd0cd2 0x836453867300da 0x75c50d80ad1699 0x2282150c57d01a2) (w 0x62c4da81a114ca 0x168c47581f7104a 0x294c0e0819d0be6 0x1bf4016857d169a))) (q (q (w 0x19cc03688a50d2a 0x20844754311914e 0x166c6df85f31002 0x2254199805f097a) (w 0x3ec07788cb0052 0x22140648d9f168a 0xb42be81c7015a 0x1b445286950dfa)) (q (w 0x229c18882b70ce6 0x83415082a9056e 0xaf403180610522 0x9640b98b8103de) (w 0xa6016806d0d0e 0x225454982dd1139 0x1a44400810f1042 0x228438985970882)))))) (q (q (q (q (q (w 0xadc01482cb051e 0x1bf434a867303de 0x9640b98b81114e 0x21ac343806300c2) (w 0x2294016866904f2 0x37c092402980da 0x229437e86690932 0x3be0c6867300da)) (q (w 0x17cc2da8a8711d5 0x8e431b86350b92 0xadc31480ef0e26 0x19c0ef83bf007e) (w 0x6f4660888f112a 0x167433481370046 0xa44458255005a 0x1b445286950dfa))) (q (q (w 0xadc281406d8ce6 0x1a542f985b111d6 0xb240bf40ef8ce6 0x229c1c687091a32) (w 0x222c2ce825500da 0x292a014c02d0052 0x160401d88df140a 0x1b61ef80a2805b)) (q (w 0x15ac44587b9042d 0x28e014889b055a 0x99444580b9042d 0x29942da82910c96) (w 0x174c33380291136 0x496031836a821f 0x10ac150868704da 0x9e46ab858d10d6)))) (q (q (q (w 0x1b5c014889b038e 0x1f7c2e986670ce6 0x2294087881913ca 0x1c8209bc29b0146) (w 0x5fe014889b17aa 0x53405c80c9063d 0xa444d827910d6 0x2cc58487ce829b)) (q (w 0x226c0a6888b152a 0x16bc44a414d8052 0x6d438681df089a 0x2cc12f87cf115e) (w 0x15ac148866502fe 0x7be12a80291136 0x16fc106cd190be1 0x15f42ce83e501de))) (q (q (w 0x7bc133818d1556 0x226c449886b04aa 0x204c41085d30052 0x228408788190fbe) (w 0x22940bf86fd029a 0x4dc132410f8146 0x222c13c886b0172 0x1bf40a688a1021e)) (q (w 0xa444d80a3114a 0x21aa051c71302fe 0x28c453827902b6 0xb2412a84f2821f) (w 0x229c087888b196a 0x20542da40a38146 0x19d433285d30b12 0x2cc3ec87ce821f))))) (q (q (q (q (w 0xa444d8a950b56 0x1a2c348413784aa 0x1f7c4f2818d0b2a 0x330440c8c57112a) (w 0x43c2da81bd0b3a 0x5fc09b88a10ba6 0x229438186650c96 0xa444d856b055a)) (q (w 0x21aa09bc0a30896 0x8a209bc1370046 0x30c4e1414d8b2e 0x175c3a28a9f06d2) (w 0x30fc2558c310b92 0x2e6c53582270b6a 0x200c56b8821136a 0x1a6c33288911002))) (q (q (w 0x229c26c808710ae 0x228418f80c9176e 0x1c0c33b8437029a 0x287c45282650522) (w 0x2e4731889d02fe 0xa444d827910d6 0x21e05181371116 0x26e444a80371689)) (q (w 0x1fe42c8859b0d0e 0x228418f80c9010e 0x1c0c33b8437029a 0x398c4528291113a) (w 0x21ac05c8a1f04ca 0x28c09b888b04f2 0xa6014889b02fe 0x99c20583e317c9)))) (q (q (q (w 0x2e453085ee810f 0x8ba051c31b08be 0x1a209bc7130f52 0xa220bfc3890262) (w 0x116c1e387e90dca 0xa5c4c541ef8e12 0x89e14b8a5e842f 0x23ca114c5890719)) (q (w 0x16d424c8291026e 0x19b42e9817d15b6 0x222211cc803136a 0xb2e154850d09fa) (w 0x25bc08b85970472 0xb766388da48473 0xa44e488f30536 0x8e44b4853d03f6))) (q (q (w 0x25bc08b8803136a 0x36f44c6843e83f7 0x1cdc319805f0aca 0x18c12c83cd03a6) (w 0x3ec23089290082 0x75c5a280c912b6 0xfac6d187c504ce 0x14344448177059a)) (q (w 0x24a4222805a8083 0x2a6413385a90136 0x17244b480410342 0x129c36282a90e9e) (w 0xa434d828f02ee 0xb344798c731112 0x1bec381872f0a1a 0x200c56b89b503f6)))))))) (q (q (q (q (q (w 0x19b40e381171002 0xa9c01c404192de 0x16e0b880288073 0x1020b8c2a909f9) (w 0x230c0e48951028e 0x1bec1474147830a 0x11c44cb88030d22 0x60456f895b0cee)) (q (w 0x126c22081a9017a 0x287c04188cb0136 0x199c02082ad15fa 0xb2c0c288c30b2e) (w 0xfac0a3802912d2 0x20c4fb89508107 0x61446182ad0e36 0x116c23e88d483f7))) (q (q (w 0x1bec3818d790912 0x200c56d8a33147e 0x25bc2e981170532 0xa4041895103f6) (w 0x165c1658195028e 0x20e0c288c312d2 0x1c4c3da845d04d9 0x1c0c17b8264828f)) (q (w 0x5c42cc8649028e 0x25a428688890172 0x200c51980831252 0x25bc0c288c3022e) (w 0x51c0208950828f 0x4e20a3c1851186 0x126441d83f3032e 0x222209cca33132e)))) (q (q (q (w 0x51c4a8850d0f72 0x7ee04d8a1e832f 0x15243f1872b07ea 0x1b4436784890b92) (w 0x111418482ad0b2e 0x65c1bf80831252 0x230c4b48195028e 0x20e0a3870f030a)) (q (w 0x230c04181710e35 0xab416e4083830a 0x20a0a3c53d0106 0x361c014417185ba) (w 0x26d433282ab0536 0x61446181171006 0x5c40a3896f0e06 0x45e0c288c30e36))) (q (q (w 0x21c13380c90949 0x254405c845d0c9a 0x20c0c288c30082 0x230c38d8117028e) (w 0x12e40144041830a 0x11642cf802c8107 0x2de05b8028805b 0x45e2928cf9001d)) (q (w 0xfba0a3c16d0051 0x7f448d416d9096 0x1020b8c2ad0072 0xf1c2b4418587b2) (w 0xe3430a8116832f 0x7f66c58266822f 0x3a11cc4371169 0xcfc1fa426d8e16))))) (q (q (q (q (w 0x200c32285050d22 0x126c49b8b690fa6 0x183439288bc854f 0xa2165c8b10b2a) (w 0x26c05a84710936 0xb761c88014859b 0x233c176861d0515 0x1d5a145c70b079a)) (q (w 0x11143f542f790f6 0xadc47c88b10c1a 0x19cc344835502da 0x118402843118082) (w 0x35c4386860d117a 0xc4445c812d0862 0x19cc25386690e26 0x1a6c46080410dfa))) (q (q (w 0x30c26840519182 0x37ec19e87410576 0x9ec00188b10ee6 0x5d46b882ff07e6) (w 0x18421883d30bfe 0x14415086871172 0x20643bd8ad70f62 0x19cc37e8b571026)) (q (w 0x22b4504815b0082 0xaa43348291106a 0x1a6c1558029094e 0xab4460829b1156) (w 0xcc4165405190da 0x105c3c5832c8187 0x2edc13d80bf0eea 0x1c541a880c3066e)))) (q (q (q (w 0xfac208867707a6 0x22fc4098ad70d36 0x5d633484410e06 0xa8645c8e5b10d9) (w 0xec40018ac30445 0xadc2e780711bf6 0xd543ba87790d0e 0x19cc239864704f6)) (q (w 0x5d445c82a10082 0x21b42538835115a 0x204c410877b0882 0xe3348703117e) (w 0x7f20b6c68902d9 0x22e41a882cd16a6 0x22f430683eb02da 0xc33a810f1c6a))) (q (q (w 0x1c0c45f88190f62 0xa4443680510882 0xaac01482a90cd2 0x230414d88ab0d36) (w 0x6c1434003855a 0x114023801d0037 0x1460ae8123023e 0x2a431a88f90ab9)) (q (w 0xc8c43d83490f7a 0x1a2438983c706c2 0xcdc02880a988aa 0x19cc6b885871172) (w 0x1bf45ab881f0eaa 0x518082 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,851272694254338072),(2,140750106206368),(3,1148555360443547838),(5,128657491853459),(6,128657491853475),(7,9445732883617782431840),(8,54504919585414888494128214616442478662),(10,7221379650771432484256134839115782),(11,2353017036080757964170407656497157),(12,10872832007),(13,6378301697733667179850445971551130435292862073161214268145668),(14,387334858533429264),(16,13208400238713586335751),(17,1384601),(18,1153051262348558505),(19,9445791439210440949862),(20,1277980),(22,968384432145899622),(24,427415755685924351888863206407067406483460),(25,9740205152083120300036),(26,6493974569610130817120),(28,17181941804),(30,92369178460297),(31,109961364504713),(32,2080894),(33,109962438312073),(37,86321394720812),(38,139104730939416),(39,1153024869438513289),(40,856061003129563655721323363952526354385290047128220135082767348342804),(41,112160656171053),(43,68914416984725353526960213),(44,113945981302062516437450784),(45,10805313564),(46,1751925545827958790),(47,15638241382),(50,124826313813719212006031422),(51,96768365756518),(52,13423403111),(54,968391031363125350),(55,11678236816),(57,99135754527523827993837585),(58,106390194929471084095537169),(59,66498742336049359281455145),(61,37783285762986250428973076),(63,1153025970829320343),(65,121510329843740),(67,1031443076219437204),(68,14757800630218742456341),(69,1134990127547465752),(70,2393542236974530723470984396062739),(74,1157528470877970589),(75,135255098613915),(78,1153060608129867876),(79,102762974726248130400165907),(80,129207985578148),(81,125908377215129),(84,9371990942768992649312),(85,628949710695774612193207296060),(91,117108257234972),(97,9408803357874566537256),(98,17181605972),(99,495226796502250184435368616080),(101,8449581681490282094688),(108,963857191877664914),(110,4686035998007800537113),(111,2596440618179260612037006848499748),(112,135253420482723),(116,9445732883617312546912),(117,13872528069058777129001),(118,316951037731938662395660656713),(119,115461234109567681145127008),(120,11584834534455803985946),(121,11585001168741595570202),(122,109961968525449),(126,7969894252137246015636),(129,2150123604822501389363800002658310),(132,222843110825224777774106017798),(133,10404346509174138716187),(134,1031441426146468003),(135,38690238377612853840928813),(137,1144045712696524903),(139,4848072840620946621021713198792800),(140,959382731590189211),(142,703168077861741313346922250257),(144,9683596973184320242387442383595701802462825578502),(146,972894630990520465),(148,9113448264571158691987),(150,14362927207),(152,1153061706769440864),(154,4259921471596003727859043532168247972051746822),(155,12617998432),(156,4649875534353010953815196511762462762443546630),(157,7748657933629921552881087796363295),(158,4686035998007800537148),(159,115457138711701983651422231),(160,17181409467),(163,10805780508),(164,1062952328209129516),(166,316950433342806820876242493481),(167,7379557909382296707220),(172,703177749821822150881258446868),(173,17114013792),(175,871548476862227118710610698257),(177,29015916919841163460083718),(179,8228220744356410417305),(180,77379443782593026330927200),(181,10805829728),(182,14430052505),(184,9445872493004523274342),(187,10805780576),(188,10805715040),(189,5940563246247708852321),(190,8458081755156015600148533045731369),(191,9445881501856064921696),(193,871548476862200095464048795673),(194,9445858986051112845408),(195,76170296588517272074731617),(196,1148528417710063713),(199,15237474508084322050083),(200,67798335417630530643303594639089156162),(203,1148528417710063712),(206,130856246337638),(207,11074297900),(209,11342749740),(211,5977434210895741386796),(212,1026913085091495981),(214,1126035162478100684),(216,1324083581899038754),(217,14294548520),(219,92919941062758),(221,70125113921495876399997030),(222,11342766182),(224,11208515686),(225,11745419366),(226,783718705347706983),(228,1745053),(229,102762974726247580644352020),(230,9408812365624181522528),(233,855779597987651734),(235,118207768854624),(236,113643749941746546550513737),(237,576942928943622281823312289932),(240,15369314406),(241,9445723876415306342496),(242,990910679573102745),(243,9445804950009323208909),(245,9445723876411010965585),(247,9408821379422116716640),(248,75565907348593211769765932),(249,837765199679471661),(250,1053937981793255469),(251,1053944579064422445),(252,1031444725486919776),(253,2072597),(254,125904014688296),(260,1153061707574919358),(261,140203504885856),(262,5192920852254458537920291166093357),(263,70428046519326764671738004),(264,990910129816895584),(265,130304812818476),(266,465521676315952694070445441068),(267,114852675792886373586264093),(268,8449581680389965537382),(269,42208100654907829184900358589826498604),(270,8707709976288884260908),(272,89464606297067124970258440),(273,7748657933629921552881087796363311),(274,7261830582517546880698291272876066),(275,114852675792886372512522269),(276,140203772420197),(277,1031445275377049801),(278,14429790352),(279,12752224352),(280,1067471873238515917),(284,2596462901704984092539427211427899),(286,68916889244808478203207776),(287,742796666782169733297973993489),(289,102815075868716),(291,140750106132524),(293,1144024819090038953),(294,9224362946984592326752),(295,11879563308),(296,1139527813913968664),(308,11342610476),(310,9408839395470363328608),(319,120959769190496),(320,586852495510515058776629993568),(324,77380661285724537820135520),(325,1148532816629465184),(326,11141374105),(327,17181409433),(334,102814606057516),(335,10201522200),(337,14161297557),(338,16980599013),(339,31058337211135849512114013670658990197722671456276),(340,1548332),(343,139105066483736),(345,954847241964257324),(346,9076856545637393793187),(351,8449626716386238996644),(352,2535603293493636227464835526787101),(365,2535603288354631497357650615836697),(366,4650189992478368913418629255229568959832629254),(369,1540192),(373,1153025970829140064),(376,10872832067),(377,32040223973972566092587012),(378,13208400238713586081830),(379,104464209092704),(380,1135010471063265404),(381,13221773458),(382,13355991186),(383,102762974726248130400198675),(384,2684551175),(391,9445881513402011557990),(393,309054435489329930952084327940960844097060681967255556),(396,1044961021390299300),(400,125358017413317),(401,9445705861470262386784),(402,77379665139024360343650400),(405,9445804936813304217769),(407,118210990497894),(408,14362935495),(409,15369789542),(410,15772442726),(412,520009946500537307541098911380584740347989),(416,963886874463207449),(418,995414827412619360),(421,8458052039456695282286245492465732),(422,1148553160748703840),(423,102814605688876),(425,1153061709118423142),(426,14429962393),(428,9076829518542272659558),(430,1062975420436652134),(431,1031443074541363284),(433,117111747002517),(434,1031441426414870677),(435,17181941913),(438,13758644370),(441,12616769557),(442,135251071541395),(443,14698168466),(444,15771910290),(446,135805726679142),(449,263409364281494835454388893334736641538110714181451782),(450,99135939067030405934293062),(452,1148536116775272544),(454,17114718310),(455,128452353245149422426816524),(457,140750106263696),(458,14429937817),(460,117108861214744),(461,76776087812544721012932757),(463,9076766475296261193824),(464,1139540461855670368),(466,9445723876418326364256),(467,783718705347731559),(468,1107977878384066663),(469,1783483732595408962),(470,1765436344710070278),(471,1139527817203515488),(473,689098027625414696),(476,138548398407797),(477,1513254010118275088),(478,1513262256791060496),(479,12752068710),(481,968391028209033363),(482,959350843202666592),(483,14027399264),(484,114912455172192),(486,14026940512),(487,633897239908289924001361887329),(491,1153061708313051233),(493,316950433342806823076943700028),(494,14647120165776485146642),(498,135255702184038),(509,59157542118927522824338441170095153157),(511,1044961022195704019),(514,8560320698775278100644),(519,609132695986992827071574098068),(521,871548477895258297637697462297),(522,1126025815354130595),(525,968391031362732128),(526,8560307183028459061350),(528,69218973125754597615665304),(531,103367511472574634396368969),(532,21270224085809726688531402261012881428),(534,120960776315042),(537,905316444572622988),(538,7261949420227588158694346490978342),(540,314474553190431069083340611609),(551,119311441764448),(554,119311441666144),(555,119311441272928),(557,119311307448416),(558,119311307055200),(560,119310501748832),(562,977398781111894113),(564,977398780306587745),(565,977397680794959969),(568,1531274456680013844),(569,124826276785104381853261853),(574,110511723954272),(575,135255098646747),(577,1841997538375368710),(581,34897276696675924313303985907417418868548287266822),(585,2535603293493636213954037919850556),(590,871548477895258297637496496160),(598,121510733455456),(599,139098422247448),(602,121510330736736),(603,139103053717600),(604,121510330343520),(605,5192928277173725415071922598445145),(606,9076870068534930620518),(607,139103053258848),(611,9298154425226368270433),(612,633894216708157554252724904081),(613,1135028616360591457),(614,9298154428527721807969),(615,59488916131985557472325830197121450018),(616,103367511405016791560798230),(618,1126035161068372130),(622,9076843043636752203878),(623,2576128491667288936085706539925510),(624,34894779011851728648353300423902981272930318041118),(625,12913288357382577635358),(626,122610245099616),(627,140202699612256),(628,71335183637425651043844192),(629,140202699579488),(630,122609976205408),(631,140202699120736),(632,1837526928123854914),(633,1148522370396700768),(634,140752857301059),(635,8006571527915635900440),(636,1144036915529629793),(637,1144036915530088606),(639,9076798001594171441248),(641,104465417224288),(643,122610379333728),(644,141302211256416),(645,122610378874976),(646,17046683673),(647,122610110439520),(648,122609573568608),(649,121510599204960),(650,9076653863863086899303),(651,121510598811744),(652,141302076940384),(653,119311038685280),(654,9445732885817342951520),(655,9445732885817342558304),(656,9445732885816805687392),(657,17114579119),(658,9445723876418527690848),(663,77380587633865029775368294),(664,9076870068534930358374),(665,886400735498758529248056123433),(667,1071984267951915110),(668,15235047526),(669,139100838764670),(676,13134568226422339960868),(678,139100033384544),(679,1769972933713297474),(685,16980090924),(691,285877395888804933197215550180401905650629715603996692),(695,68624012027707590131695635995086626854),(696,131407277252710),(697,131406874861670),(698,1148549311115952224),(699,15638012006),(700,131404995551334),(701,841834289141910140477302784068),(702,2023526),(703,1049464070926041191),(704,128106594902118),(705,1130522268021588116),(706,633895425966095133299619266656),(709,1806001730732261442),(718,15637749862),(719,16577650790),(720,17114783846),(721,16040943718),(722,140203773485158),(723,140203772993638),(728,16040452198),(730,114852675792886373586264109),(734,19184980752855808919665196721040052378852324820328400097099782),(738,1751958535203815490),(743,15053106174029839482925),(750,15906725932),(753,15906676780),(755,16980484140),(756,17114710238),(757,262470491963644309505084358662),(758,17181401241),(760,9298226494919463764013),(764,1825580282690812405835944039596036),(765,11141374099),(767,12544348967910376710164),(768,1031442525658071142),(769,1031441426146426982),(772,9445881518899972260015),(774,109962437927015),(775,13903864545800483934175238),(780,1564689),(781,1108014715043799142),(783,116559507521561),(786,120960709206169),(796,9445804948359854268518),(800,2072613),(801,30529029805961730265759748),(806,959350843336982624),(807,567610264020821997588389257824494290280468),(824,9445795941158921568352),(831,130857454297190),(834,130855373922406),(835,10268835942),(843,1450028),(844,38690238323562511285583892),(853,125907571646617),(857,114852675792889672121458773),(858,57430913249733199866814610),(861,484581366410975943123347069784183116185604),(865,1212460),(867,8376927351593282970459234346778646),(868,125909249663177),(870,9445872505103245181030),(873,113643749941746546751840329),(879,9445872502353325260902),(880,9445881488109754048614),(881,103364361027624),(882,77379406898120326785867945),(884,10738204716),(890,1153061708313116862),(892,999917878962176198),(898,262470491963644302907209203716),(899,32039854998554296940249104),(901,17249067104),(902,314474553190458098379565531181),(904,17249050720),(905,2105440),(907,19948973304261590514810884),(908,14429765779),(910,38690164622163406668628006),(911,12617850976),(913,77380661267705738512556128),(914,140203102093414),(915,21270041497080665636292930020198449222),(916,2596440618179518897985284561633316),(917,3514709),(918,2576128492272046993798200480104454),(919,2097339),(920,990910679572709445),(922,3252489),(924,16979886228),(925,999917329072070758),(926,2072672),(927,126035018123768025208995866),(929,140754468823228),(930,3350807),(932,2924825),(933,2596457946921479298736984867184665),(934,1343532),(936,986372990857019539),(937,2760987),(938,3547421),(939,104465417052256),(940,2596462902913983753180694719479896),(941,3350817),(942,1022575348745992497062811754541),(943,968391031362732127),(944,3481959),(945,3186983),(947,3350823),(948,2793769),(949,3547433),(950,9445732879216514170973),(951,3547437),(955,314474553190431069082333978649),(957,3383611),(958,95207594317150802842206270),(959,1825605051164074658084741137432582),(960,128657491853511),(962,8560320698775345209508),(963,10268442668),(964,38387305919409498479984711),(967,9445881521097653338208),(968,3514697),(969,3514711),(970,1031441976707850336),(971,124826092412252981700476978),(972,9445795925764081000544),(973,116561655046169),(974,5152041561213383597174247869874205),(975,8412688192243150422169),(978,109962035609672),(981,556756453206606048288759752616345313026054),(983,62642465759313500431897750160894763076),(984,3449173),(986,8412683688642851577952),(988,16980287641),(992,92369849565224),(993,9445881521099197046880),(995,125355198398564),(996,135252682285219),(997,1612349146651205702),(1003,3514721),(1006,129757741351014),(1007,3449189),(1008,4722830401464919441430),(1010,9445872513899271192773),(1011,3383655),(1013,348475731228220551986710135194813152591901),(1014,117658617004118),(1015,954856038057279512),(1016,116559105376340),(1017,89070643593240),(1018,12550758563),(1019,138549337931900),(1020,1693422186348159063),(1021,1031448573240443021),(1022,119311038808160),(1023,990909026882715794),(1026,7969952794534355320979),(1027,7859218291844841676948),(1032,140200350539946),(1035,972894628239057046),(1037,2596457951153310035264936822022185),(1040,3383679),(1041,1067470223769706644),(1043,1032480683002389265716452073501),(1044,2072805),(1047,316950432235930107864447950873),(1049,7416383839136856023180),(1051,1031440875518107732),(1054,115460643593079840716890174),(1055,1126035162545299666),(1056,9335119975919050227736),(1057,8191327264458147430550),(1059,109961364119641),(1060,17181884603),(1062,972895730502148192),(1064,117661167190105),(1065,7969894252137715851417),(1066,127554691334188),(1068,17181941989),(1070,1108014714238320742),(1071,1343509),(1072,1876012),(1074,968389382095708262),(1075,15369470121),(1076,4259758152510924064703371286466590236755279974),(1079,17181179948),(1082,104466222489760),(1084,9445804952208547586144),(1085,1450142),(1088,9445732885817342435424),(1108,12617850924),(1111,11342733414),(1113,11678261344),(1117,9445633789030669918345),(1119,940873120095325166373106581563),(1122,8412562058464073646124),(1123,7707880206265322436082167028613165),(1124,1139499776368328793),(1125,1026913085091373101),(1126,77379812744506545927929952),(1127,17114325136),(1128,1135037413527871533),(1129,139104798343212),(1131,12617801772),(1132,90716420538408),(1137,9445723874768790487136),(1138,9335011878527105228887),(1141,115457101809208839960903742),(1147,8191322758109136601190),(1148,1564816),(1149,118210990202982),(1152,14429962387),(1154,137453249388713),(1155,8560320698774942449828),(1157,116559508078676),(1158,118210788745311),(1159,14295916706),(1165,17181409440),(1174,11879653534),(1175,1153025970829336672),(1176,118210990252134),(1177,2150123604822501335320604474130436),(1178,1153060608197337276),(1180,11342626918),(1181,990910129817288800),(1183,108205096607172241304387685),(1184,2089195),(1186,1148539965535813728),(1188,1062960024790573152),(1190,17181941920),(1195,127556637712486),(1198,9445732883618118344800),(1205,140202162593894),(1206,4685995468910360191049),(1211,117657945514073),(1215,1062977070777794662),(1217,109962370818149),(1218,13909331477518141128740),(1219,3121529),(1223,140754468946156),(1224,1153061708111528038),(1226,9445795925764081000593),(1227,3416405),(1229,3481957),(1230,135254360178835),(1231,14647012050793696116740),(1232,14429831312),(1233,1031441426145919072),(1237,1108003167420047512),(1238,2941285),(1240,140754468454576),(1242,3416445),(1244,88520954921062),(1246,135251608363152),(1248,15369314470),(1250,1153052361860161737),(1251,139103590187110),(1252,14020102025496744124445),(1253,963880277393449032),(1254,990910679572709523),(1263,871548477969045276132028710937),(1266,3449209),(1267,14295728275),(1269,2596457946921811353640012016230425),(1270,21270183535851542438757256940415844384),(1272,117658684162150),(1275,14295728281),(1280,1153052362061512873),(1283,8634121187518869840077),(1284,756693258352721960),(1288,14362271847),(1289,2474709017822220544144454808125460),(1291,3088725),(1293,10939973734),(1294,12617719955),(1295,2072724),(1296,117108324352147),(1298,1107977878182740071),(1301,990912329042010260),(1302,109958210052137),(1303,1135009364772757533),(1304,12617851043),(1305,3416421),(1307,127555094257800),(1310,9408970009754893353000),(1313,11745435798),(1314,255046176864330879080394727460),(1317,8560262138232535400584),(1318,140754603163886),(1319,1603338098971279396),(1321,15234908262),(1324,16913301621),(1325,2596462901100041495323103640150054),(1330,114852675801898520173576237),(1331,1108014716520284262),(1333,115457138711704186097770583),(1334,4228177943),(1338,17114063001),(1344,16510312598),(1348,8449568162993879007334),(1349,900808996184825928),(1350,77379812735497147649933408),(1353,115457138711704185225273406),(1354,15369314452),(1356,129757943210147),(1360,3121493),(1363,94905362591999278646181930),(1364,114852675801898521180602428),(1365,1603340847884836900),(1366,1126024166086713446),(1371,129208187396292),(1372,1107977877578735719),(1374,69219342060617927582621799),(1378,140754468946140),(1379,8449599696438547857613),(1380,1053962173263970376),(1381,122607426191521),(1383,1532068),(1385,17181941995),(1387,3383639),(1390,140754468339872),(1391,14429765785),(1392,2596462903820161541497008299548708),(1393,2072811),(1394,108205022599511867673821254),(1396,1153051262549885097),(1397,124258102878310),(1400,102762421346446116274118676),(1401,812120101421584147896101838865),(1402,102762421346442267177754644),(1403,972895731106496665),(1404,107598678076773038438522948),(1405,309517654655852345188011106340),(1406,2072740),(1407,16845881510),(1411,316950433490362758519331454996),(1412,15369314467),(1413,1153060609606656188),(1415,1112510068736827588),(1416,114852638899398225428971549),(1417,114852675792886372848066589),(1419,846825343594380069245912014918),(1422,115457101809206639528230974),(1424,110512261349521),(1426,137454121836754),(1430,63477776523861256272513163484960849951),(1432,2088983),(1434,990910679573217442),(1435,1126035162142490787),(1436,8560284664479895593158),(1438,1135024216703516796),(1439,7748489605217978261790201287196774),(1440,115457138711705835902058558),(1441,135252682334377),(1442,87971199082632),(1444,9298154428528259072029),(1448,102762974748764479068282905),(1451,114852675801898521180471356),(1455,1153052361323290800),(1457,71031402511887018530930834),(1458,2596457951153826611658495611338840),(1460,2596457951152867254853227287904276),(1461,9445881513400602067119),(1462,14429962399),(1463,117657945448533),(1465,11678261401),(1469,117112149713044),(1470,1032480683002335215376782557204),(1472,17114202272),(1473,963857191877664917),(1474,1108003167218630805),(1478,110512261333150),(1482,102762974748767778006278164),(1483,1053962173867958469),(1484,1053962173263708200),(1485,115457138711701986201788447),(1486,77380661200134151915905161),(1487,58492847021105095271810230176469745680),(1489,479165427428918230971432000754586971471888),(1490,107598678076773038303813667),(1491,107598678072269438676475945),(1492,1053968221517553861),(1493,1540282755446382614),(1497,1135035763589218428),(1499,2089110),(1501,2089126),(1502,8707894651365222940836),(1503,1062975419295498403),(1505,138548666662953),(1507,139102986240040),(1510,12544308438262711230531),(1512,125906699231380),(1514,12683935772),(1515,13872528069059850985545),(1520,990909029164441747),(1522,125908242702482),(1524,115461233893394898830147678),(1525,125357748199465),(1531,959368986084155450),(1532,1026909785482362908),(1536,316951037510582242059179712585),(1537,871548477969045276132096270416),(1538,1153060607526346940),(1542,1022571721747150195846537592854),(1548,14295531673),(1550,38690238400132501983690840),(1551,871548477895258300936769216537),(1552,37054826845408350561438958887478198304),(1553,959382179283705925),(1555,1053962173935091798),(1557,1126035161941205139),(1558,31133566489239492302782484),(1562,972894628037730454),(1563,118780098020886115820675078),(1564,871548477895258300936567914521),(1565,109962908074121),(1567,114852675792886373519163437),(1570,1153052362061250641),(1571,126034243374027727887212580),(1572,135252682203289),(1575,77078282319927483605622948),(1581,137454121795686),(1583,972864940955304072),(1585,118211795796121),(1586,871548477969045275582340005917),(1587,7221379650771543236786418746949652),(1590,9224371956933029175443),(1591,777463219196379063835288641562),(1592,15369470115),(1595,1139541563179401385),(1598,1044928033423917201),(1599,12544348967910376710169),(1600,115154907256802178608382014),(1601,65289373713512167852130448),(1609,1148553160682152146),(1612,999917878962200774),(1613,140204511772847),(1621,2596457951152719667388187985289241),(1627,15369789586),(1628,8412688192243150422164),(1629,13171551798107648524348),(1630,294039359974751091526189386406822727663676),(1631,14020097521899197399100),(1632,13490266214),(1635,2535603290470288584192343247396889),(1636,314474553264236059777560969261),(1637,9445809455258419200176),(1641,122060220711059),(1645,102762421346442267177754649),(1646,841834289289466077568756686868),(1649,1044945076458168472),(1650,1044945625811288209),(1655,309521885859327508242703425577),(1656,8449581680390569533588),(1663,130307497607292),(1669,905319193217540233),(1670,1153060608600146108),(1671,102763306790159455309299732),(1673,37783433399995283477897301),(1674,777463219196383572382852685850),(1676,1153052362061488304),(1678,75566940555442764249710789),(1680,1026937274548166740),(1686,1053967671761666148),(1687,1053962173263577112),(1688,1153061708313092311),(1689,14130782477844977737801),(1691,1153051262549885073),(1696,968391028745904274),(1699,519972726879294643526573485491114769743938),(1700,529902416081260367648156778536),(1705,125357748199527),(1707,13872528069059850993705),(1720,2596457951153826611656295782744124),(1721,106393183441624262758826016),(1722,118761685459092),(1723,8449581680390435315910),(1724,13134644787066249257001),(1730,15302557813),(1732,13134545706773861965860),(1733,125905155538984),(1735,107598235323386772274356229),(1740,1031441426146427043),(1741,68916889258322026468835528),(1742,7969952822025300287636),(1747,116558433886297),(1748,115457138711701986202050622),(1749,9335119974269178806296),(1754,122060287959187),(1755,90719507546152),(1756,316951038063980059568843890724),(1758,12618036868861838139465),(1759,13872528069060052295753),(1760,1135000025904070780),(1762,959355791273533464),(1764,1044931881915941027),(1766,1134996176539451420),(1773,16979927203),(1775,564565947767651419570452988041),(1777,2596462903820678117882869701902383),(1778,84022521314141358921023511),(1779,8412688192242478907539),(1789,94905362591999278646140963),(1795,139104127500388),(1800,883922437347187605057835679766),(1804,13208332681419566948390),(1805,135252682252451),(1807,125905893925000),(1809,963858841145106578),(1818,2535603293493636227464836533420061),(1824,9445804950007443751057),(1825,294039692342597266566112623630429551607868),(1829,21270183535851542844558601114628628505),(1831,1067482315444486307),(1832,7969952822025300287635),(1837,17114521753),(1840,7220854769332968556382571364810788),(1841,118211795427476),(1844,13909421561056030588988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446912 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9c6c582b71339 0x138419981ed0abe 0xcfc18288bd0306 0x144458860d0612) (w 0x1dec344813b0446 0x194c18187d3104a 0x2df434c88130b0e 0x2d5c6b88cab105e)) (q (w 0x22b402086730dfa 0x111c34d84a70cd2 0x13ca028c8b9014a 0x1bd411a89a104b2) (w 0x13ac38582c91776 0xa9a0bac0511172 0x1c0c0ae88bf1542 0x1a6c33488b102ea))) (q (q (w 0x39a0bac0a5088e 0x1f3405f87350066 0x138c0228047176e 0x1d1c3aa81590246) (w 0x2df434c89ed103e 0x19a4381815d117e 0x294223869b094e 0x5d419b80510dae)) (q (w 0x4c638581308067 0x22e402881750066 0x2a640e28bba8067 0x19c418785a90492) (w 0xca459884d080a3 0x14445883310e4a 0x1bf43818ad70a1a 0x1eb42e488bd0df6)))) (q (q (q (w 0x17fc66382db16d2 0xcc208867707a6 0x1a6c0018447014a 0x230401488ab094e) (w 0xab415482ab0536 0x1f941ab40038522 0x14615580288067 0x5661ef845119e1)) (q (w 0x29ac2f9857d0979 0x30c45e83330082 0x124c41085870c1a 0x89c33b88131ae2) (w 0x1c0c45888b90662 0x117422f84530942 0x5d6215869b0cca 0x362c35788230015))) (q (q (w 0xd743018c5b04be 0x7b63418c930666 0x148c00383a7189d 0x134c1ff8c9303da) (w 0x10ac34d815d13da 0xb243fc858708d2 0x10e402086831776 0x89c40c89e51172)) (q (w 0x22ac0ba886d0942 0xc45b80510536 0x230433287030522 0x8a42f441ed855a) (w 0x1fe402081ed117a 0x27b426988b90872 0x2794215869b02ba 0x21b425082271032))))) (q (q (q (q (w 0x14414d88ab02ea 0x1c0c1488003116e 0x7b615688c10cca 0x19cc020838d0bd1) (w 0x1a6c3328493021e 0x18346b842878e06 0x18d2150c6650cea 0x334c12c82d90af2)) (q (w 0x70c6c589a1133a 0xccc02f841d080a 0x22c414388bd0542 0xed40f684510d12) (w 0x207426987d70826 0x1c0c0ae822713da 0x10ac34d86650942 0xa6c455817510da))) (q (q (w 0x14415482ad1182 0x7b61488003116e 0x3bc2d882591379 0xe6c19981fd097a) (w 0x30c41088bd0082 0x35c440985870b2a 0x10ac34d8665044e 0x19dc22d83311162)) (q (w 0x7b422789f11172 0x230414d88ab02ea 0xc45b8051055a 0x13a2061c57d0522) (w 0x26f40058559079a 0x16c46c58a07081a 0x101453383ff0736 0xccc02f8725097a)))) (q (q (q (w 0x15f4227845b0662 0x2f5c4c385b4850f 0x122414388bd0ba6 0x116c45886650186) (w 0x113c4f888b90cee 0xa6c455817503da 0x14415482ad1182 0x30e1488003116e)) (q (w 0x2edc0e186e109e5 0x1bf402082c91776 0x1c4c15688c10186 0x100c4a240c383da) (w 0xa2c06c826709de 0x113c4598515074e 0x1a0c5db8bbb0592 0x148c2878b80850f))) (q (q (w 0x133a143c2870492 0xbcc31980010be6 0x148402a807305be 0x1e0c00883b5077a) (w 0x17142e487650f46 0x1e4461f82170a9e 0x200c40587e7136a 0x11b424484a91002)) (q (w 0x3b4150869109a6 0xa1c02086fd0e1a 0x1c4c061860d0652 0x10ac34d8665115a) (w 0x230414d88ab02ea 0xa4402882a9055a 0x22e433b845b1162 0xc45b81ed089e)))))) (q (q (q (q (q (w 0x15619486c68003 0x5fc1a9895d1479 0xd32061c4eb0416 0x1bac5cc82ed0462) (w 0x2934273865f0d5a 0x13bc43d85750d06 0x1bec0008003116e 0x230437e80410e06)) (q (w 0xa2c1364175855a 0x40ba85231166 0x230437e80410e06 0x7345ce4175855a) (w 0x21b405c8a090202 0x11f40e6819682ff 0x22e445e843d021e 0x1c24061879502fe))) (q (q (w 0xe9c62788bc82ff 0x148c003838d0452 0x2eec341894107ae 0x1c2460f84d30592) (w 0x1fe42c384370822 0xdc46786e0800f 0xb7c38480fb0202 0x28c45e810f0312)) (q (w 0x10dc003886d0172 0x20743eb881913ca 0xaa4000817f1626 0x22ac3328003116e) (w 0xab446081750536 0x162457c400780a2 0x22f418185d30313 0x199405c80a30816)))) (q (q (q (w 0x8246c58abc832f 0x134c45e82c91b6a 0x112c60f810f1c6a 0x25ac33a819710da) (w 0x1f5c00388b907be 0x2c4c40c881d0fbe 0xc45b829102fe 0x1a6c33282a900a2)) (q (w 0xa6c45582ad1182 0x1e38481750002 0x2edc0d580bf0fc1 0x38d41c488b91776) (w 0xa4433a860d00d2 0x19940288003116e 0x22ac15688c10d36 0x5fe458844d0536))) (q (q (w 0x1e14266825f0811 0x34c431c83df0186 0x1c94199805f0662 0x14408d8003116e) (w 0x1c3848001055a 0x307c2794197871a 0x70c2f486e109a6 0x1f5c1648bbb176e)) (q (w 0x22f42e985b5103a 0x11340bf838d032e 0x230433282a900a2 0x5d414d88ab055a) (w 0x5fe00388b10e12 0x1fe460e8e431171 0x56c2ca84490942 0x174c2da881913ca))))) (q (q (q (q (w 0x1441488197117a 0x199414d88ab0552 0x5d400082ad1182 0x21b405c80071162) (w 0x56e00188b702fe 0x10ec29284890541 0x30c50488b90516 0xb0445887090522)) (q (w 0x21b40ad86750c1a 0xa4400388b102fe 0x19940288003116e 0x22ac15688c10d36) (w 0x1e0ba80010536 0x2cd462d84790999 0x7f404383e3063a 0xccc2be8b3f0736))) (q (q (w 0x204c2c388bd1042 0x2c4c3ce8e350926 0x22dc14884490942 0x1994028811b0006) (w 0x22ac15688c10d36 0x19cc0ba80010536 0x26f2061c0070082 0x9240f985c70cae)) (q (w 0x168c2ec83cd0c5e 0x2e646c581a1004e 0x1c4c25a84ad0f0a 0x165445e83330b0e) (w 0xf8c0fe415b9162 0x15f459f839b166a 0x20840ad817f8082 0xc45b82271026)))) (q (q (q (w 0x1a6c33282a900a2 0xa6c45582ad1182 0x10433981750002 0x22f42c380c3000e) (w 0x10b20adc8b10b2a 0x26d410b85c91532 0x56c244817f104a 0x22dc2c38595117a)) (q (w 0x1a6c33280510006 0xa6c45582ad1182 0x10433981750002 0x362a0adc8b1000e) (w 0x22f43ee825f139a 0x26d410b8a650b92 0x1a446b888030912 0xc45b829102b6))) (q (q (w 0x1a6c33282a900a2 0xa6c45582ad1182 0x10433981750002 0x32c3da415b800e) (w 0x10ec22688b910da 0x6fc28140cb9162 0x1adc5a082b5056e 0x2cdc26984e510f6)) (q (w 0x2cd427f825f01ae 0xf7c3448211084a 0x5fe020829b055a 0xca407681eb0021) (w 0x17143c1817f1172 0x20844da8791187e 0x12a440088031016 0x1a4445e8489092a))))))) (q (q (q (q (q (q (w 0x1834034870d0542 0x30c38980cb02b6 0x22dc14888ad1162 0x199415480510006) (w 0x22ac15688c10d36 0x19cc0ba80010536 0x2a2008c0070082 0x2a618d87950b52)) (q (w 0x2e641c585b31265 0x12d42568123023e 0x39445c893b0912 0x26c05c886d087a) (w 0x64c2a282670606 0x1d543ef818d0332 0x14a440f881915c2 0x174c0878a650b12))) (q (q (w 0x20d445680a9117a 0x14400188b70522 0x199414d88ab0552 0x1040ba82ad1182) (w 0x61a054c011000e 0x21c059825f1b32 0x21b2061c2ad0636 0x43c21b844b0766)) (q (w 0x22dc05480c3117a 0xaa4028811b0006 0xa6c45582ad1182 0x4419b81750002) (w 0xe6c0d482668153 0x29944098821167e 0xc45b8291117a 0xab4460869b0552)))) (q (q (q (w 0x19cc0ba829b1156 0x442bb80070082 0x1082003c0a90afa 0x2a400380a30432) (w 0x440008003116e 0xe09286868003 0x1c8a003c0bb0051 0x2daa008c06f1166)) (q (w 0x1c444a640a98492 0xab438f40c382ee 0x12bc2f282791732 0x5dc05e40c38186) (w 0x2e6412a854d04ca 0xe8425f84b70016 0x30c38882ad0daa 0xe40d482628197))) (q (q (w 0x71c38882ad10b2 0x40a065c00d0196 0x3961418c6f03d2 0x30c06582ad0741) (w 0x14ac2e685468187 0x1c4456980c28197 0x16242c888bc8187 0x265c51982dc8207)) (q (w 0x294c62d415b888a 0x96c00b899e82eb 0xd020bfc65104ba 0x16c43174187888e) (w 0x1a0c1688608832f 0xa6c3fa88108333 0x99405987ec8353 0x12ea0d4c29b0352))))) (q (q (q (q (w 0x736428870b03de 0x1ac43c781a9030d 0x112c385843d0586 0x2a467785dc8353) (w 0xbac1e389550022 0x309c14b8991039a 0x12b425c84b50052 0x23a434d842b0912)) (q (w 0xb2449788b90352 0x21440c383af12b2 0x10f4225870b01b6 0x21440cc82888023) (w 0x10ac225870b01b6 0x101c32f8c9a8153 0x21441448187161e 0x10ac225870b01b6))) (q (q (w 0x61c0548b968333 0x2a60cc80db10a2 0x121c11e80bb0221 0x1abc27383e11456) (w 0x66418d83170152 0x1c2c215828900d6 0x36c42881a90896 0x33bc45c40a9830e)) (q (w 0x1a6c0e681ef12aa 0x256414882a91322 0x12d425b8011184e 0x1c2c0548489095a) (w 0x36c42881870896 0xb2421e81a911d2 0x2a622581310023 0x44635685a50f85)))) (q (q (q (w 0x233c45985a70de9 0x4c638588810a3e 0x4c425684b51591 0x1e6c1c480690222) (w 0x1c2c00884eb0152 0x46226844b0856 0x2b1a054c1b70569 0xdbc0614111896a)) (q (w 0x86c0f840c38896 0xa6414b819f11c2 0x260148009124e 0xf7c59a819f0e99) (w 0x10ac2258851096a 0x932098c79b01b6 0x66c56786b70312 0x20643ef82791162))) (q (q (w 0x2409885d314ca 0x84420380bb0606 0x30c49386fd166a 0xdc41b780110082) (w 0x4444918667096a 0x36c42883df0896 0x31b2004c42b0f36 0x105468e88c909ca)) (q (w 0x84420382a50d12 0x112c21584b71b36 0x36c428879b07be 0x10ac59a40bb8012) (w 0x36c428879b07be 0x9e458488b08187 0x243cd842b1b36 0x30e06180db10a2)))))) (q (q (q (q (q (w 0xbb440982b700c9 0x21ec470829314ca 0x142c28488490dd2 0x1a427f84d309da) (w 0x12e401480db10a2 0x19cc225879b0186 0x249c00880410dfa 0x2a2032c9230176)) (q (w 0x22c46ce839b0336 0x10ac032861b04f2 0x2ec06d885107be 0x30c00484ad1592) (w 0x1a24008844b0f36 0x282008c0db10a2 0x9e44588065834a 0x30c2568ac90022))) (q (q (w 0x26004844b0f36 0x59c6a081150785 0x210c50d8c3508fe 0x15f41ef839501a2) (w 0x32440240118666 0x255c11a8b730f4a 0x4419884bd09ba 0x2fac2c8857d0666)) (q (w 0x1e92008c1c70b0e 0x286c4dc80fb015e 0x2ee38082388153 0x1032061c29b026d) (w 0x12cc014413188f2 0xe22f8002826f 0x5c20b3c70f06cd 0x2764b3870f013a)))) (q (q (q (w 0x343a0b8c27910fd 0x157c13383030136 0x32406a887e830f 0xfa42be80970132) (w 0x32416c82748313 0x6a60518d2e8333 0x68462d8dc50261 0x2adc0d483e10146)) (q (w 0x180c18d83330d92 0x21dc22e80108263 0x1dfa008c59b04f2 0x6a610382050092) (w 0x11a20dbc1790069 0x72401441cd81aa 0x7a61e58d368393 0x18da0f5c0970ea1))) (q (q (w 0x7b647c82d5079a 0x6420f7c5cd0eb9 0x1c4c19241f18dfe 0x4ce099802883e7) (w 0x7f6184842f1425 0x31a102c3cf0c59 0x259a063c87b04b2 0x81e38086fd0e7a)) (q (w 0x15c47682951ae1 0x361433985ed0f0e 0x1a5438982071296 0x6f2104c73d12ce) (w 0x6345c68c7d1aa6 0x1dc42e782410352 0x1c4030805d0906 0x88c4aa88bd045a))))) (q (q (q (q (w 0x1dec410876f0276 0xf541e982790b0e 0x35c4409881f0ca6 0x23b425389c91956) (w 0xaac154829b0052 0x361442d89090522 0x111c34a82070ce6 0x4c00d41a99296)) (q (w 0x47c0918223003a 0x2940ae8653054e 0x1dec13c882f1956 0x20643d8881f0eaa) (w 0x19cc4098821165a 0x1264360881d0fae 0xa12009c695088e 0x345200dc2230212))) (q (q (w 0x29c1d682690bf2 0x96c1fb8c370136 0xadc6d4801b0ca6 0x4c014816f10ea) (w 0x204c4108b2d0ef6 0x27c40e87d70ce6 0x1a5436088190f62 0x6e03884470932)) (q (w 0x2b3c35a81f50345 0x2a0448087c916c6 0x23b439782bd012a 0x8b403180610036) (w 0x255413c8689117a 0x361442d89090156 0x1ae410386d71296 0x6e44181a905c6)))) (q (q (q (w 0x19dc0208e5b12a9 0x21ec176401d8ce6 0x1c241eb823516e6 0xb245dd8e5b14ea) (w 0x13ac02040958082 0x281c3308110813f 0x16a46bb8ab70f02 0x7e422d831b078e)) (q (w 0x2ae3858040814f 0x48a084c371140d 0x16120fac0a502ba 0x7e659a8e51095a) (w 0x1fe139807f04e9 0x47c09180471265 0x35c2768422808f 0x139c02041238d12))) (q (q (w 0x79622e81e48417 0x15fa108c3631045 0x85e319862d125a 0xf92004c44d0011) (w 0x197c48242198afa 0x8a62ad88d28437 0xc6211cc29b10cd 0x8c671423d8b52)) (q (w 0x93612b89948483 0x9a12ec665197d 0x1184426402780be 0x9b612a894884d3) (w 0x60a141c3e31ca1 0x19dc21341838886 0xa1e3378cdc850b 0x92a144c69511d5)))))))) (q (q (q (q (q (q (q (w 0x11840b4424b8592 0x76633381d882d3 0x7ba145c67d0a65 0x106c0f941ef8d42) (w 0x7d624d81f483e7 0x3322150c0230751 0x34c09442a78cee 0xaae01183588253)) (q (w 0x232160c6650e19 0x19dc05d408d8182 0x15633e80548177 0x7b2060c7131199) (w 0x199471a41ed85b2 0xb2e3328d708587 0x392a166c65b162d 0x19bc1fd42db8cda))) (q (q (w 0xb7e333849285bb 0x64206fc66f01bd 0x19e42b741918cd6 0xbce339875885d7) (w 0x45a02bc49900ad 0x10ec07641178c2e 0xc16337864e81db 0x296a12bc2570991)) (q (w 0x19b43d7430f8876 0x4d633d81348623 0x39218ac6730fd5 0xa4c09040e58526) (w 0xc5e35280408243 0x10218cc6b10081 0x1a04020431d8d06 0xc963568040863f)))) (q (q (q (w 0x102196c6af0081 0x1c24020433d8b42 0xb3e16780408683 0x1021a4c6ed0081) (w 0x17f4020434d871a 0xd4e302804086a3 0x102164c2c90081 0xb4402042d385a6)) (q (w 0xd5e277804085a3 0x1021acc6f50081 0x1bcc020435d8de2 0x106377804086c3) (w 0x44a1b3c6d709f5 0x1b5c27c41138dae 0xdae36b86b686d3 0xa21b7c4c50051))) (q (q (w 0x2c401440b5816a 0xac615880288163 0xa21bfc4c30051 0x49c014416f82de) (w 0x4ae0958028824f 0xa2025c04b0051 0x4bc014416582ca 0x45608d81148053)) (q (w 0x132a029c11b00a5 0x46c05e412f8236 0xe2608d84cc817b 0xcaa08dc11b02f5) (w 0xd5c037417b925a 0xe2e1e9857a8657 0x21a21b4c15106d1 0x8c46cd438d87be))))) (q (q (q (q (w 0xb3c1ae423187be 0xe462568a2a859f 0x39021cdc57710f1 0xac436a43a18aee) (w 0x1b521d1c4890936 0xa3a158c2b106de 0x24e4465436f8e1e 0x98c0b380bd011e)) (q (w 0xac401c86df143e 0x59e38782ad0bca 0x2bc2158c59d15d1 0xab41d180df06e6) (w 0xdce0ec8803132e 0x152404d818d0e71 0x28cc1b985c918ce 0x11240ec8803132e))) (q (q (w 0xc242ca86730e02 0x3140b38d2d1592 0x2b4c38786df0e7a 0x3d403341678e1e) (w 0x19e12a8add143e 0x172418243738e1e 0xe4562898f0912 0x2fac6ab88030e1e)) (q (w 0x11040fd83731162 0x248c48e86730e02 0x1aa438786df0e7a 0x4dc562430582ce) (w 0xe21b9c6a90e1e 0x1c0438780df032a 0x1ae404e873d0ce6 0x126c38780c5038e)))) (q (q (q (w 0x1b7c39e80c506e6 0x27618281670e1e 0x37e57a8a1703b1 0x4dc06f80671179) (w 0x59c35486df158a 0x1c3c062809d060a 0x1cf4380867303f6 0x14bc2d1820480cf)) (q (w 0xa9436685df00be 0xc1c1c7409d8e7a 0x1262ea849f0092 0x2e643eb8d730561) (w 0x7640ae82791016 0x2b246968449009a 0x1224260837f0f72 0x263c36a86570d4e))) (q (q (w 0x1cf43808673013a 0x2763878067055a 0x294c48786cb18b5 0x7ee5758b9882cf) (w 0x59c3ff839904f2 0x1e04005800d14a6 0x19c04e85e50bb6 0x1c3c03382ad180a)) (q (w 0xbcc2cb81fa80cf 0x11442f98c2711ca 0x1e0433384bd0856 0x197c32b8693080e) (w 0x2e5c2f28e070cba 0x15dc68686d50da2 0x276602873d0e02 0x1c3c0b3c8f900fd)))))) (q (q (q (q (q (w 0x1b2c102c1e903f7 0x19c04e85770cae 0xda439d43058e1e 0x243c0ba406d80da) (w 0x1b3c2ed800b001a 0x301404e84c1060a 0x2e6204ec0670e1e 0x2bac0bacd2f04f2)) (q (w 0xbf41b6870f051e 0x812182c37914a6 0x195c353800d0bca 0x816033870f0aee) (w 0x1d0c00685e5131d 0x7ea006c70f040a 0x17940f4862d06fa 0x1c3c3a1800b0782))) (q (q (w 0x3418280670aee 0xd6c147803c83f7 0x7a436a82b1072e 0x1d0c00583c10bca) (w 0x1c3c006830503f6 0xdda006c0670aee 0x1cf4147846519a6 0x137429c86d108ea)) (q (w 0x1b3c29b86110066 0x1c3c49a809d0aee 0xf600686a900ce 0x7ee2208437128d) (w 0x119401983cb02cd 0x1cf4387828f126a 0x9ac43d82e68067 0xf401988f701ae)))) (q (q (q (w 0x1c3c368847708ea 0x1aa404e80670aee 0x2f2019c57d001a 0xf61318a1f1196) (w 0x27449a825506de 0x1b4409b85e700ce 0x276006870f0d52 0x27417383a111f1)) (q (w 0x316a033c70f00ce 0x1b4423b80670ae6 0xcc00686a90e1e 0x34354870f131e) (w 0xce1248196801b 0xd72006c2ad0019 0xcf418b834d0592 0x12f2033c70f001a))) (q (q (w 0xcb4192809d8f02 0x53a06bc33d0cba 0x53e0a98169016a 0x59e13c800105c5) (w 0x316c556819d121d 0x1cbc438869b19de 0x221c43688830532 0x122439e871302ce)) (q (w 0x16dc2dd85d90106 0xb8a0cbc5b90bba 0x65c5a4819d80a2 0x5d61ce873d02ea) (w 0x65e18e82c906c1 0x2e0c1938345083d 0x99c2b6806b0492 0x154c0d581c50b22))))) (q (q (q (q (w 0x9cc13a85270666 0xb2a102cb370cc6 0x15f4344859116de 0xf34089863484d7) (w 0xac647c82c505aa 0x198c10283330aa2 0x1f9c0cb86fd04d6 0x1a6c46886c51026)) (q (w 0xa7c43882910552 0x199438980c305c6 0x1cf4443887d10da 0x11d41bd85c90912) (w 0x5d4256847708f2 0x53c43d417582ce 0x14411782ef0492 0x2ae41bb414f82ee))) (q (q (w 0x11dc4688185166e 0x81618e873d08f2 0x19940be88031aad 0xccc62d417d8b2e) (w 0x1bf434a82ca84d7 0x55417b43058ce6 0x3dc133415582ee 0xf340428555001e)) (q (w 0x5dc47c82d50562 0x552042c713051e 0x9ac04282f7019a 0x11ec468820500a6) (w 0x53c5a4837b08f2 0x1c4c1ce873d0f0e 0xbdc1b382c8810b 0x4ac07d815101a2)))) (q (q (q (w 0x21423a85071692 0xa3c0bb839d0e7a 0x70417e40858e26 0x2bdc56f83c300d2) (w 0x454007836704d2 0x23e416382bd079a 0x11740bb87130592 0xbdc066881682ab)) (q (w 0x12b4041845d02aa 0xbda042c177010a 0x3a102c65b1892 0x2d2422e83df06ce) (w 0x23e416383cd029e 0x21423b82050592 0x1c4c0bb839d0e7a 0x2d242008154810b))) (q (q (w 0x11d41b38d750256 0x23e416383cd001e 0xa3c0bb873d0592 0x2140ba412b8e26) (w 0x34b20aac023010b 0x18d20bac32d064a 0x36e20e8c1d503a2 0x81644388830dfa)) (q (w 0x32e404c826f0689 0x18d42fd85af022a 0x20c12a871303a2 0x188428981f884df) (w 0x97c1bc866304de 0x1c4c061821b0336 0x16dc2dd837b04aa 0x21438f85d90b72))))))) (q (q (q (q (q (q (w 0x7e45a4805083f3 0x1c7c1ce873d06f6 0x6942f841f9810a 0x84c1ce873d03f2) (w 0xd620fcc0850e3e 0x140c285821386a6 0x9be38982c905da 0x6e45c6803f03b9)) (q (w 0xbb4281817902d6 0x17c2158c2550e26 0xc143fb886f1c9e 0x9540ef85870b56) (w 0xc5e2c7830485fb 0xbf40da87a50fee 0x119c201826685fb 0x122403482fd19a6))) (q (q (w 0x9541378291073a 0x3c215873d0496 0xb5c47c83cd0e26 0x1c7c0aa81f90562) (w 0x6f40ef4345810a 0x320412e435b8b3a 0x19cc3468009110e 0x3541f3842486c3)) (q (w 0xd9c344836105fa 0xd1426984750a0e 0xb5c125835b00d2 0x9bc15882b7058e) (w 0x1c4c12a871f0522 0x2141ce84890e7a 0x1a42042c1f902aa 0x1bf45b241559cd2)))) (q (q (q (w 0x2720fcc6650d2a 0x2ac06b8185067a 0xf1c3898a00813b 0xb4403741858b5e) (w 0x14417742b185a6 0x17c40d1405b80b6 0xb8a0d1c1df034a 0x111443b41df8552)) (q (w 0x84c45942ef8f36 0x13fa109c7130a16 0x10217ec09f063e 0x84a020c09f063e) (w 0xd72109c8b305a2 0x18c21a2c31d05a2 0xd86042862f0a32 0x221a1b4c28d05ed))) (q (q (w 0x45a1b6c73d02ce 0x2d7c2bf857115be 0x21ec17b812b03da 0x5dc389808510a6) (w 0x19442ea80e4822f 0x2e9c2a482b70d3e 0x266c17b826f0a96 0x1c403082590ef6)) (q (w 0xfcc34387ad0f66 0x256418483d3148a 0x10ac22e8457129e 0x218c2448927022e) (w 0x165c333853f1222 0x23c40a782e3032a 0xdb438988c10bda 0xd9c13740e58e7a))))) (q (q (q (q (w 0x11c21b9c47510f6 0x26c01581cf0ed2 0x3fc0d5823b129e 0xa343ab881701f6) (w 0x25641b9815302a2 0xf1c2308269001e 0x6541b6817701ca 0x1cf424488c10b2e)) (q (w 0xd9c1a440e58e26 0x214007863308ea 0xdc4089805e81ff 0x4ac16481ed0c66) (w 0xd54119887b079a 0x2b7c4298c83022e 0x214011828f01a2 0x372208bc1770e26))) (q (q (w 0x113c118412b8336 0xa6c5188b3c82a3 0x6ee0dd8b7282a7 0xf9c0c481150131) (w 0x2ac1764189815a 0xd041ae41cf8592 0x3243fb4231869a 0x2ec15b82751c36)) (q (w 0x8c460859b0afa 0x288404b81148467 0x29641dc83330192 0x249c02889590466) (w 0xc13282671cc6 0x1a1c030857d0172 0xd04176409784fa 0x8ee164823384b2)))) (q (q (q (w 0xcc2146c68702e6 0x122020c4bd0082 0x35c1184049876e 0xdc619e834d0562) (w 0xd76164831d06b9 0xdce38084371805 0x202c3eb8b2d0b79 0x3a1bec8011042)) (q (w 0x7e21bfc1770e26 0xbc26f8385070e 0x342a017c3470686 0xd0e1ba8b450386) (w 0x1f1a168c2d104e5 0x279c3e343478336 0x5bc127839286eb 0x21520b2c24702ca))) (q (q (w 0x255445e822d00f2 0xb0c21c858704f2 0x5044768165052e 0x199434a8673048e) (w 0x1fa03cc2e30896 0x1e40a0c2c9063a 0x9e412a88bc80f3 0x4ac1ba424785ce)) (q (w 0xb0c00985871296 0x14129816f0eee 0xb8c381844b0cca 0xa540a086730d2a) (w 0x91c47c807100f2 0x1e613c88bc800b 0xaf44764005800a 0x161238005049f)))))) (q (q (q (q (q (w 0x3542288d531271 0x4ac4a587c71b6a 0x8b403882530026 0x255413c8587117a) (w 0x134c1548777060a 0x57422584a113da 0xa6c476869b0522 0x91e332870300a2)) (q (w 0x95c1a389010259 0x50c108811b171a 0x161c6a982ed0c6e 0xefc33a82c304aa) (w 0x5d403c82750f92 0x65c164831d0cbe 0x1f5c20983b5048e 0x2c4c4f6881d09a6))) (q (q (w 0x112c38184a102ba 0x14414880db0cca 0x1414d88ed0d36 0x94e12a81ce82eb) (w 0x9e445e81b91166 0x5d4164831d04e6 0x303436d8dfa84af 0x15419480ed0362)) (q (w 0x290c11680bf12aa 0xbb42818179043e 0x1a44400877b077e 0x6c645e82550ce6) (w 0xadc16b831511f1 0x1e643b389230362 0x2aa42e485cf04aa 0x1a4424a8803136a)))) (q (q (q (w 0xa443328909060a 0xa6c47680510552 0x6c645e86fd0ce6 0x2344290815106cd) (w 0x92c0f683cd010a 0xb5c15486b90352 0x5462c382c711f2 0x4ac10d80851669)) (q (w 0x9540d4879908b6 0x161c0a883bf1aa6 0x5d400288bd0362 0x1b92002c27904ae) (w 0x3a41e48b3509ca 0x9e445e822d01c2 0x252c4aa868907be 0x10ac0048447087a))) (q (q (w 0x992002c175000a 0x3a60028341048e 0x2fe41ba82990035 0x66c03c401b81b6) (w 0x6e074825f0036 0x6e00d827911b1 0x9d470d808f0f8d 0x3a400d82c9063a)) (q (w 0x1e61a080048037 0x6c03c824704c5 0xdf2002c0050e26 0x6e34a848d09ae) (w 0xd041ac835705ed 0x3a61a4852080f3 0xb2417b831d1891 0x14441809502a3))))) (q (q (q (q (w 0x1fe4081868682eb 0x2552081c0051106 0x2794081819b86aa 0x220c3328b111032) (w 0x5a464141a9800a 0x33e22b84ed019e 0x320c21d845d0411 0x5a645e892317d6)) (q (w 0x26c1e9843116d1 0x122440b80fb1296 0x1a540b4827f08c2 0x96412a81750dfa) (w 0x14441824916e6 0x6a40678955019a 0x5d4174829100a2 0x2dcc12a825910f6))) (q (q (w 0x33e00288830492 0xb8406681d304c5 0x954124887b019e 0x40a066c0051106) (w 0xd544aa84d900b2 0x27dc4a584410046 0x55c0a381730942 0x1d5c0ba86fd05ca)) (q (w 0x1660028883019a 0x252c5f5845f0249 0x14441813d0ff2 0x220c45e81a90336) (w 0x2c4440c89e5000a 0xa4402880230cca 0x220c066875700b2 0x220a02cc175000a)))) (q (q (q (w 0x252a066c0050046 0x255424480570c4a 0x2fac22480bb0596 0x220c00e86651246) (w 0x5d437e8695000a 0x33445e8059056e 0x117c08c8408803b 0x15c014894b0296)) (q (w 0x51c02880590912 0xa60028883016a 0x2084549816d12a9 0xa412e80579026) (w 0x220c13e8295003a 0x5d437e8695000a 0x1641278059056e 0x220c02880b5118a))) (q (q (w 0x15c00e4029800a 0x220c33282971626 0x5d437e8695000a 0x93c0148059056e) (w 0x3fc292401d80b2 0x11845f582088053 0x45a02bc42b08ba 0x15c014852502da)) (q (w 0x23e416382d5079a 0x1c4c02c8175051e 0x14441801d02ee 0x7401188bc803b) (w 0x44a002c0051106 0x7440ea801d9996 0x2554344853b04ee 0x18c040849b08e2))))))))) (q (q (q (q (q (q (q (q (w 0x2cc047811b1296 0x51404d8347015a 0x2b7450f826305ce 0x1c3c03382ad04aa) (w 0x220a02bc00512ce 0x1c3c156828f04f2 0x1660028967117a 0xab40a0405780ae)) (q (w 0x144b380cd8e1e 0x161c00e8634819f 0x361403180810d22 0x2b4059811b1b4e) (w 0x98c1738347028a 0xab412a8add143e 0x259c03386750e1e 0x33c02c8207000a))) (q (q (w 0x7602b89971006 0x2bfa01cc70f0071 0x5bc0c086d111f2 0x2bf448d8bf9024e) (w 0x259c38782ad143e 0x259c39e801d000a 0x82c0cb4005800a 0x15e2f9835c803b)) (q (w 0x15dc1cd80851519 0x21428e4059878e 0xc745a188b2819f 0x34641b840fb8592) (w 0x3fe1a085770742 0x992081c4af110d 0x15dc2984119816a 0xc740dc82d0824b)))) (q (q (q (w 0x5a61698b6c8297 0xbbc1e380cf0f31 0xaa40a040cf8856 0x5d625a83a482df) (w 0x14820cdc0ab02dd 0xbdc03c83570c3a 0x18743b68cee80f3 0x21ec1ab8359069a)) (q (w 0x21f20d4c0ab05da 0x33bc28784a7166a 0x70c0df83590cbe 0x22cc1098353068a) (w 0xa44438869b0352 0x504424827300a2 0x544436831d0592 0x5460cd80ab000a))) (q (q (w 0xb2417680e500f1 0x66c0a8810302ee 0x140a03cc0ab000a 0x59c03c415186a6) (w 0x66e000814080f3 0x6120d4c2791181 0x3ec12941b186a6 0xc341a5407980f2)) (q (w 0x162433a872881f7 0x2dec65e41d18cce 0x1c0c250815483ab 0x55633385d30532) (w 0x1514101820103e9 0x1ecc3aa899b1b12 0x14a466d83090f6e 0x8cc624806e8403))))) (q (q (q (q (w 0x80e164831d16e6 0x1c0c2508cbb1af1 0xbb2103c5d30532 0x25403c42098492) (w 0x84e02881408417 0xf7c65e80e10731 0x369c4bb8877063e 0x55414c842b0892)) (q (w 0x21b444385d30e06 0x84c33a85890a52 0x26b449f40e18682 0x5ec0c685f31556) (w 0x5ee33a8589171a 0x1fdc141890108d1 0x8064938201018a 0x80412685c902f5))) (q (q (w 0xbb40a1806f0102 0x1f2413982750296 0xd04333831d0592 0x19d42c4844b02aa) (w 0x112c0aa88c104aa 0x16241a0821301c2 0x33410580790cea 0xd040a0406f800a)) (q (w 0x81c5e1408180a2 0x82c066806f0102 0x6ea037c079000a 0x22da040cc5f125a) (w 0xc6416740cd8046 0x50e037806681c3 0x201c5b982450375 0xb44a3417b8b02)))) (q (q (q (w 0x204080402d8172 0x251c22c803b0b02 0x32e2016c02d02f6 0x30ac1bc403b88a6) (w 0x35c53383350662 0x3fc3178d190be2 0x22bc1a6859d04aa 0x50c037833d0682)) (q (w 0x2041a0819a8103 0x18b41e083708103 0xd341a0857703d2 0x5ee037828c8287) (w 0x20403780671786 0x1dc34282108377 0xe7432f8acb0d0e 0xb4c1b8823106b2))) (q (q (w 0x50c43d82590492 0x384381857701fe 0x50e19e8341069a 0x20643ef88471cc1) (w 0x84c14c84a1118e 0xd34070814302f6 0x654037833d0682 0x174c04085970cce)) (q (w 0x1e40dd8703000a 0x1e6028811880df 0xbe2040cbd502c9 0x4e2070c2a911ae) (w 0x33208cc66b0612 0xd040b7414393ee 0x175407d406f80de 0x83431740fb892e)))))) (q (q (q (q (q (w 0x5be2fa81ee82cb 0x11cc6c782ff0e09 0x5ee03780050936 0x2242f581050239) (w 0x5fc3cb822307ba 0x1dec00283ab0b16 0xa4c037869f1042 0x25b4024816f0113)) (q (w 0x263c09b8daa820b 0x1c3c1578ac51616 0x4760288079110e 0x246a09bc18d04c5) (w 0x7442e486d5024e 0x1904225870f00a2 0x140378701023a 0x28c40d44127943e))) (q (q (w 0x49c08e8dcd00a2 0x5be0288264824f 0x22bc0d44127824e 0x49c006811d1b9a) (w 0x1e9208ec16f00de 0x15f459f87c11982 0x1e92093c6730162 0x1444578877143a)) (q (w 0x344c2c485951982 0x4742e986950ce6 0x21b20bfc06f000a 0x12640be817f00f2) (w 0x1bc33987010882 0x1e920bfc11d000a 0x330449c891f01aa 0x6ec46587c08377)))) (q (q (q (w 0x5fc06e857d167e 0x2084028812704c2 0x161c2c485951026 0x126468986b302fa) (w 0x174c38086730882 0x1bc08e8695000a 0x421581d4823b 0x174c148881b0582)) (q (w 0x1624294806f0d2a 0x1c43e4127800a 0x8c43e417f816a 0x4740bf82648377) (w 0x28c43f841d580a2 0x14408e80070162 0x1c30f416f82de 0x1440ea816f04ca))) (q (q (w 0x56c401411d823a 0x25620adc49b03b2 0x63c26c83d110ca 0x190c0bd837d0626) (w 0xbfc16e8ba70d76 0x11cc4cb8a3301f6 0x56c4008803124e 0x6542cb8d570d3e)) (q (w 0x447888631222 0x14333829b055a 0x110403787010ce6 0x1a74383416f8936) (w 0x13641b9837d00ea 0x1f5c5d3816d12b2 0x200c4058a3301f6 0x56c2cb8d57124e))))) (q (q (q (q (w 0xdbc43189111182 0x14333802302de 0x110403787010ce6 0x7420adc11d0936) (w 0x19c36785c9026e 0x221c15782ad0e1e 0x1104380800502b6 0x5b4458413780de)) (q (w 0x5f41f580231a92 0x126c34a82df0e02 0xa6403786730882 0x56e002811d026e) (w 0x21b443b893110fd 0xb7c09e82c102b6 0x4dc34a829902fa 0x1bc3808673000a))) (q (q (w 0x4de08e849b0882 0x92c67289011b81 0xab44ac85af045a 0x1c0424d80a50852) (w 0xab449381a902ba 0x4dc05280df0cce 0x47403786730e02 0x8dc089415b800a)) (q (w 0x31dc31b82e70b6e 0x24fa0b7c2550e1e 0x1c459087070bea 0x25620bdc06f000a) (w 0x16bc0b7817b045a 0x247a0bdc3b500de 0x5ec23580690df2 0x60c28083d109a6)))) (q (q (q (w 0x1f5c5e68b51172a 0x202c3f3899701f6 0x162434888011006 0x37c06d844107d6) (w 0x126c05284290ce6 0x4740ad815d0e02 0x4dc03780050cce 0x34660892681f7)) (q (w 0x4dc05280df01f6 0x47403786730e02 0xf446040fb800a 0x3ec06d83eb04f2) (w 0xf609b811d02b6 0x4c1dd87530215 0x1d540fa811f008a 0x27ac40f830d09b6))) (q (q (w 0x2c4416d874b13da 0xf42e986950532 0x57405280df0852 0x199c220849b026e) (w 0x1bc3808673000a 0x8c4434013823a 0xab40a18250807b 0x4c3f7803d038e)) (q (w 0x21b400089f6807b 0x1cc45274045916e 0x117c1be8a330912 0x249c2fa88030baa) (w 0x25b4179869103a2 0x398c4ac84d9086e 0x253c47880b90d3e 0xa6c15688631222))))))) (q (q (q (q (q (q (w 0x1bc38086730cce 0x140ca85890026 0xdbc4fb894e81bf 0x263a06fc01301be) (w 0xabc3878ac51082 0x23c207dc87d110e 0x2e404b82650536 0x11406f800d129e)) (q (w 0x4c037803d01f6 0xf2c0a2811a807b 0x1c3c0b78add05ce 0x37e2d78255055a) (w 0x32c05d80490111 0xadc3d282f11736 0x26c40598bf7031a 0x99413180c50e5e))) (q (q (w 0xab43878ddb01be 0x2084404825501b6 0x200c519880d0eaa 0x14a440087e70042) (w 0x1a4440587d718ca 0x19cc00286670b12 0x112c037870102ba 0x293c61189de8093)) (q (w 0x99c480818d12b2 0x1fdc4f380b30496 0x28cc12a85af0256 0x1a4440587d71006) (w 0x199c380844b0b12 0x86c0378673000a 0x22408289268113 0x253c0a988f11736)))) (q (q (q (w 0x8463280491222 0x1f9c41087550fae 0x2004406880b1012 0x199c29485890d22) (w 0x1bc3808673000a 0x379a010c15d0896 0x24e43fb80b3039a 0x34457894f1982)) (q (w 0x4c08e806f0042 0x253a006c03d01b6 0x2e62010c0c50e1e 0x12c45718bc70982) (w 0x8413c88c1178e 0x36009803d001a 0x21dc1cc85af0255 0x2aac0c68c1904ce))) (q (q (w 0x19cc34a82df0ba6 0x2c4440c87df0942 0x14333829900de 0xcbc207403d84aa) (w 0x21fc228859f00da 0xec48f402d805a 0x2dec037802d10ee 0x2cb402e8772805b)) (q (w 0xc0413d8de300ea 0xe6401684d9086e 0x1c040dd803d115e 0x1284339869505be) (w 0x20743eb88131042 0x199c14c806f1622 0x1e92016c1c7000a 0x330448f89830e32))))) (q (q (q (q (w 0x1ddc0aa82c1115e 0x1a5416f802d0896 0xa6403784a10ce6 0x251a016c0050cce) (w 0x348448e87f902da 0x2e4130403b90fa 0x2aac4368001031a 0x21fa01ec5d3040e)) (q (w 0xe2bb8003071a 0x21dc48f80d10151 0x1fe421585270006 0x1142cb814d1036) (w 0xb7c380803b007a 0x208425086730d2a 0x20644f287df1026 0x199c14c806f1622))) (q (q (w 0x22e2001c02d000a 0x307c45b88b10ebe 0x112c3bb82790582 0x20743eb802d0006) (w 0xa642508b1105be 0x474009800d0d2a 0x1c0433980050cce 0x78c641400380de)) (q (w 0x25640458457001b 0xa2a009c1030e7a 0x36fc0098dbd0db2 0x28cc56b87e71006) (w 0x19cc2948d890fb6 0x14460859700de 0x2eaa016c73d124e 0x9dc41580bf0f26)))) (q (q (q (w 0x18cc2f985710dce 0x134c1b388d109d2 0x10442818521056e 0x18c03083cd04b2) (w 0xb42be86870026 0x394460827f032a 0x5dc33980050046 0x40c2f688f10d3e)) (q (w 0x1bc001873d0e26 0x2e45bd8dde8027 0x9fc19081e4805b 0x5d4080802d01ca) (w 0x4c010845d0172 0x1c4c002810302ee 0x1d2455540138006 0x2fc015818d01ce))) (q (q (w 0x290c51b8157171a 0x172428182ed00d6 0x111c13685af0496 0x1c4c12a805b014a) (w 0x1df4078402d85c6 0x7fc10b89330be6 0x17242ea85cd0326 0x19cc3338545149e)) (q (w 0x1624294806f0d3e 0x194c143403d800a 0x1f8c3bd872b0062 0xc603780050fb6) (w 0x1734269876d0241 0xadc0188545007a 0x1840bc83cd0a06 0x1c4c333807100c6)))))) (q (q (q (q (q (w 0x1418485890a52 0x23412d87168063 0xca40fe8c2d043e 0x8b447c89590a06) (w 0xb449380170062 0x1433385290b12 0x71c48888630ce6 0x30c478869f145e)) (q (w 0x4c05284470e7a 0x1bc389825500b6 0x35423340178006 0x68c6e08085074a) (w 0x24e41ad82d703da 0xb8c1df81bd0432 0xfac00b859d1982 0x1c4c12a801301b6))) (q (q (w 0xd9a00bc0030e7a 0x14745cb816b1276 0x116c46885b711c6 0xf1c0c2826d010a) (w 0xc389873d00de 0x6d415a8bb2805b 0x5e46e087f702ea 0x13fc116828309ca)) (q (w 0x1c4c39e844f0d12 0x44c10b40318436 0xf6037837b11a2 0x7b402981db04cd) (w 0x148404284b50806 0xf34014803d06ce 0xbb447c82c7058a 0x95402d873d00de)))) (q (q (q (w 0xf600182e30e26 0x85c52785f31c21 0x83c5f088230606 0xa0c0c685170a36) (w 0x2fc06c8b8303ba 0x6e45218241007e 0xf40b588b302f2 0x86c01889590652)) (q (w 0x36c002858900d2 0x4c004871304aa 0x5c010802d124e 0xa02018c0030e7a) (w 0x1fdc0f6808504be 0xb8c10d83bf06b6 0x84018859d115e 0xc39e8255002e))) (q (q (w 0x4e001801302ce 0x5e18489851b7d 0x43c36e84d3019d 0x21dc0c28cc10be6) (w 0x1a542e983eb002a 0x1ec440988210ce6 0xa6453288190fbe 0x1bf4389825500b6)) (q (w 0x20b4002801300de 0x30c011887110e6 0x1d8c3b940158006 0x64c19d822504f6) (w 0x1ae429482050a8a 0x1f7c40987e70ba6 0x20644f285950d22 0x19ac37e829914ca))))) (q (q (q (q (w 0x1bc33980050026 0x3bc1b08b348063 0xc42ce88af007b 0xa9c27b887f07be) (w 0x54062802d10ee 0x299440988210046 0x71c12a805b0532 0x1bf40018713000a)) (q (w 0x200ac01300de 0x17cc117805919de 0x134c5a086dd056e 0xf1c13f800f0912) (w 0x5dc339869508c2 0xa6453288131042 0xc00a8713029e 0x14009806f0dfa))) (q (q (w 0x88c0b18046801f 0x2bec18683f10276 0x8fc5d38ba50a92 0x22c40ca85971aae) (w 0xf6c42288f511c2 0x174c3358003094e 0x204c410877b0ce6 0x1f7c40f876f0eaa)) (q (w 0xa64532881913ca 0x14009806f0dfa 0x21740c0890e8063 0x197c0938267035a) (w 0xe44198804f0cb6 0x205c3cf8175078a 0x31422e80b90f6a 0x17b40a7800f0062)))) (q (q (q (w 0x1bf4001871302ee 0x3e00a801300de 0xc102829105c5 0x654009806f0d72) (w 0x1400a800f10da 0x134c5d38d468063 0x200c06088211466 0x122424884a31002)) (q (w 0x19ac5b7817d0d22 0x1bc37e86730d2a 0x21b42cb88730026 0xf1c0028015001e) (w 0xc01881f30aee 0x12b42d18d2e808b 0x116c471805902ea 0x1c4c23e8045018a))) (q (q (w 0x116018800f0006 0x47a023c0030339 0x24cc0b184890136 0x4ec111893b0b06) (w 0x21c418183070616 0x1cbc556823f0a92 0x1dec3aa876f0fbe 0x14ac296842b10a2)) (q (w 0x207c40c85270ca2 0x206c0a688251026 0x11c14c882714ca 0x11443b8017018a) (w 0x21b40ca85970062 0x54007882d10e6 0xc38986730dfa 0x4c34a80050ba6)))))))) (q (q (q (q (w 0x33040b3400f80de 0x3c00184470582 0x4c03780470532 0xb40b34015800a) (w 0x1c4c0078015018a 0x70413940158006 0x3bc10c8164802f 0x1a440b3858704aa)) (q (w 0x204c40c882113ca 0x11c14c8aa90582 0x5433986fd0012 0xc037800f0e26) (w 0x4c2e9866b0d72 0x33941164003800a 0x4e0018038801f 0x5600182a91151))) (q (q (w 0xc00a80391181 0xc2418881d8805b 0x1b8a018c4410b2a 0x9ca01cc0030552) (w 0x17dc0d585eb0c32 0x22e43e5856d0d12 0x1f9c26c84db0f12 0x1744400801b06fa)) (q (w 0x162468986910b96 0x19cc00286670a52 0x110403786950e02 0x6e41a88ad0932) (w 0x98461c890d1b6d 0x150c687809b01c6 0x265c4da87d70d66 0xc00288251056)))) (q (q (w 0x20f2022c06f0d2a 0x11e4808cd3056e 0x11a024c8fb0f81 0x11041978049008a) (w 0xc445880030552 0x1403786730e02 0x11406e88b8808b 0x11c024404580de)) (q (w 0x208426c88b9065e 0x172c2e8880106fa 0x6c0228d130d22 0xe443680311162) (w 0x126400a88ad106a 0x19cc00286670882 0x1bc01686950e02 0x2b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12684951592),(1,1867821),(2,1867876),(3,14295408668),(4,13422501913),(5,128657491853459),(6,5192841617441486909363619796009056),(7,1044953324540207268),(8,959376678839910441),(9,2072804),(10,125350835822632),(11,135252682236006),(12,10872832007),(14,1153058958258192480),(16,14228095060),(17,1384601),(18,1153051262348558505),(19,1153050712592744550),(20,5192831713317004968010873360859232),(22,15301836840),(23,16471893554936294741679328433973944821340470456451753843171334),(24,38690238445166848855679049),(25,1153051262549614694),(26,6493974569610130817120),(29,7626750575710209321396918525952024),(30,519990008648599635052946507465147707867232),(31,109961364504713),(32,42540367076656659825509152104693678176),(33,109962438312073),(35,945851177082407568502655205473),(37,79724055724060),(38,139104730939416),(40,1548316),(41,112159648751645),(42,1022569908321459731210250272790),(43,140754266603631),(47,15638241382),(50,15772459177),(51,2072678),(52,13423403111),(55,1867902),(57,99135754527523827993837585),(59,66498742336049359281455145),(60,1253404),(61,37783285762986250428973076),(63,140753998692540),(64,17180229660),(65,121510329843740),(66,15906611296),(67,1031443076219437204),(74,10268688481),(75,623986160745001849437077381179),(78,589330189420595642534363709536),(79,122609975935072),(80,129207985578148),(81,125908377215129),(83,125908377215072),(85,17248010336),(88,10000424988),(90,10268876828),(91,117108257234972),(93,38387674885817270312353851),(94,954846693886672925),(97,1532000),(98,17181605972),(99,60452821884826260513915027),(102,116558500888616),(107,9261337509270549151846),(108,963857191877664914),(112,138548733771820),(116,633897541549340921010334974048),(117,13872528069058777129001),(118,38690312223137043749462089),(119,115461234109567681145127008),(121,11585001168741595570202),(122,109961968525449),(126,7969894252137246015636),(127,1071967224044961894),(132,1044961022799683789),(134,1031441426146468003),(136,8449581680390569566304),(137,1076488965479981159),(138,981886983952621597),(139,8154433776310056853600),(140,567611759321180188354830473545385312067590),(145,972895731106177120),(146,9076870065234717753446),(148,1112481477608767635),(150,14362927207),(151,1135028616360108061),(152,8560320691627377868824),(153,8117414157133011845148),(154,520009945263184042463725801048050069864454),(156,4649875534353010953815196511762462762443546630),(158,4686035998007800537148),(159,115457138711701983651422231),(160,17181409406),(163,10805780508),(164,1062952328209129516),(165,11745435774),(168,1076464776358379616),(172,1031442526463664276),(175,871548476862227118710610698257),(179,11275075609),(180,14429708414),(181,10805829728),(182,14430052505),(184,117657945423913),(187,10805780576),(191,81919253643288),(194,130855373971552),(195,6896593738639138200507520475922517),(196,307650986471834512163547099521025245945880),(200,8276163991409976885160648888762434),(203,140754267390078),(204,1157560356849262739),(205,140748763676712),(207,11074297900),(211,5977434210895741386796),(212,138549740404761),(216,905319743711330400),(217,14294548520),(219,792713258406576224),(222,11342766182),(224,11208515686),(225,11745419366),(226,783718705347706983),(228,1744924),(229,102762974726247580644352020),(231,96767761694816),(233,855779597987651734),(235,118207768854624),(236,13872528069059851067465),(239,786476),(240,15369314406),(243,9445804950009323208909),(244,1153051262549827729),(245,9076816018187475910803),(246,1062977068227600480),(248,555403963720946897426291376862220029476930),(251,1053944579064422445),(252,38388006990267040322519128),(253,117661972045913),(257,11678195838),(260,140750240473248),(265,17180901404),(266,465521676315952694070445441068),(270,8707709976288884260908),(272,89464606297067124970258440),(275,114852675792886372512522269),(276,16980566060),(277,1031445275377049801),(280,1126035159524556902),(284,15369461929),(285,10738606206),(286,125907840344228),(288,127556772028585),(289,102815075868716),(302,1711437685778513980),(308,118210990121056),(309,137454323122278),(310,129755862343776),(311,121507847061600),(319,120959769190496),(322,12618036868861838114889),(324,14093884498194169970750),(334,102814606057516),(335,10201522200),(336,1107976228311318631),(337,14161297557),(338,16980599013),(340,1548332),(341,1108011415837679718),(344,12818972798),(345,954847241964257324),(351,8449626716386238996644),(353,309521886412743344003530326045),(356,1564798),(357,316950433490457343457825062972),(358,103370942850712315103993926),(367,309521886412729833204916756540),(369,1540192),(373,8376954593225507672651542718652454),(375,954873082366599253),(377,316951037953358146872497913944),(378,13208400238713586081830),(381,13221773458),(382,968391031161602144),(386,4686036001856426803260),(391,316951037731938658546363129894),(395,38388006922704248745041980),(398,2023550),(401,9445705861470262386784),(402,16846250110),(405,1004398384079945824),(406,16846119038),(407,118210990497894),(408,14362935495),(409,15369789542),(412,520009946500537307541098911380584740347989),(414,16576921702),(416,2105470),(417,74356354218080137550913638),(422,16040050790),(423,102814605688876),(424,16040943742),(425,16040452222),(426,14429962393),(427,122606217838688),(428,1153052361390276734),(430,140754267521150),(431,1031443074541363284),(433,117111747002517),(434,1031441426414870677),(436,104464745963616),(437,9298289545313575714943),(438,92369178296416),(440,1044947273400696934),(441,12987079838376689066064),(443,14698168466),(444,15771910290),(446,282116585473522249616708791520854756089899409000120326),(447,999917878491947104),(449,263409364281494835454388893334736641538110714181451782),(452,9298154428527721324573),(453,102762974748768327694983236),(458,14429937817),(460,117108861214744),(463,9076766475296261193824),(467,783718705347731559),(476,138548398407797),(477,1513254010118275088),(483,14027399264),(486,14026940512),(521,871548477895258297637697462297),(537,905316444572622988),(538,7261949420227588158694346490978342),(551,119311441764448),(554,119311441666144),(555,119311441272928),(558,119311307055200),(560,119310501748832),(574,110511723954272),(577,1841997538375368710),(581,34897276696675924313303985907417418868548287266822),(590,871548477895258297637496496160),(606,9076870068534930620518),(611,9298154425226368270433),(618,1126035161068372130),(623,2576128491667288936085706539925510),(626,122610245099616),(630,122609976205408),(632,1837526928123854914),(634,140752857301059),(641,104465417224288),(648,122609573568608),(650,9076653863863086899303),(654,9445732885817342951520),(656,9445732885816805687392),(658,9445723876418527690848),(679,1769972933713297474),(691,285877395888804933197215550180401905650629715603996692),(699,15638012006),(702,2023526),(728,16040452198),(738,1751958535203815490),(743,15053106174029839482925),(753,15906676780),(757,262470491963644309505084358662),(758,17181401241),(767,12544348967910376710164),(768,1031442525658071142),(774,109962437927015),(775,13903864545800483934175238),(783,116559507521561),(806,959350843336982624),(824,9445795941158921568352),(831,130857454297190),(835,10268835942),(843,1450028),(853,125907571646617),(865,1212460),(873,113643749941746546751840329),(905,2105440),(910,38690164622163406668628006),(915,21270041497080665636292930020198449222),(918,2576128492272046993798200480104454),(919,2097339),(926,2072672),(927,126035018123768025208995866),(930,3350807),(934,1343532),(939,104465417052256),(941,3350817),(944,3481959),(949,3547433),(955,314474553190431069082333978649),(957,3383611),(962,8560320698775345209508),(964,38387305919409498479984711),(968,3514697),(978,109962035609672),(981,556756453206606048288759752616345313026054),(984,3449173),(992,92369849565224),(1003,3514721),(1006,129757741351014),(1011,3383655),(1014,117658617004118),(1016,116559105376340),(1017,89070643593240),(1019,138549337931900),(1020,1693422186348159063),(1021,1031448573240443021),(1022,119311038808160),(1040,3383679),(1044,2072805),(1049,7416383839136856023180),(1051,1031440875518107732),(1055,1126035162545299666),(1059,109961364119641),(1064,117661167190105),(1071,1343509),(1072,1876012),(1075,15369470121),(1076,4259758152510924064703371286466590236755279974),(1085,1450142),(1108,12617850924),(1113,11678261344),(1117,9445633789030669918345),(1131,12617801772),(1148,1564816),(1152,14429962387),(1155,8560320698774942449828),(1157,116559508078676),(1159,14295916706),(1206,4685995468910360191049),(1211,117657945514073),(1215,1062977070777794662),(1227,3416405),(1232,14429831312),(1233,1031441426145919072),(1237,1108003167420047512),(1242,3416445),(1246,135251608363152),(1248,15369314470),(1250,1153052361860161737),(1251,139103590187110),(1252,14020102025496744124445),(1253,963880277393449032),(1263,871548477969045276132028710937),(1266,3449209),(1267,14295728275),(1275,14295728281),(1288,14362271847),(1293,10939973734),(1294,12617719955),(1296,117108324352147),(1298,1107977878182740071),(1302,109958210052137),(1303,1135009364772757533),(1317,8560262138232535400584),(1334,4228177943),(1348,8449568162993879007334),(1349,900808996184825928),(1353,115457138711704185225273406),(1354,15369314452),(1356,129757943210147),(1364,114852675801898521180602428),(1366,1126024166086713446),(1372,1107977877578735719),(1387,3383639),(1394,108205022599511867673821254),(1401,812120101421584147896101838865),(1411,316950433490362758519331454996),(1416,114852638899398225428971549),(1417,114852675792886372848066589),(1422,115457101809206639528230974),(1426,137454121836754),(1430,63477776523861256272513163484960849951),(1434,990910679573217442),(1436,8560284664479895593158),(1439,7748489605217978261790201287196774),(1442,87971199082632),(1444,9298154428528259072029),(1463,117657945448533),(1473,963857191877664917),(1474,1108003167218630805),(1485,115457138711701986201788447),(1487,58492847021105095271810230176469745680),(1489,479165427428918230971432000754586971471888),(1492,1053968221517553861),(1502,8707894651365222940836),(1503,1062975419295498403),(1505,138548666662953),(1510,12544308438262711230531),(1512,125906699231380),(1514,12683935772),(1522,125908242702482),(1524,115461233893394898830147678),(1536,316951037510582242059179712585),(1548,14295531673),(1552,37054826845408350561438958887478198304),(1565,109962908074121),(1567,114852675792886373519163437),(1570,1153052362061250641),(1571,126034243374027727887212580),(1585,118211795796121),(1592,15369470115),(1599,12544348967910376710169),(1612,999917878962200774),(1627,15369789586),(1650,1044945625811288209),(1663,130307497607292),(1671,102763306790159455309299732),(1687,1053962173263577112),(1689,14130782477844977737801),(1700,529902416081260367648156778536),(1707,13872528069059850993705),(1733,125905155538984),(1747,116558433886297),(1748,115457138711701986202050622),(1759,13872528069060052295753),(1778,84022521314141358921023511),(1804,13208332681419566948390),(1807,125905893925000),(1809,963858841145106578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2446912 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6e05780c90c99 0xe636188d70731 0xa22022c00303bd 0x12633982b90bee) (w 0x2a2a027ca1d0f81 0x1c4c06240599436 0x4cc025868680b7 0x49202ecbd5016a)) (q (w 0x1b62be81c30b62 0x6340b08c47173d 0x171410e875b0f42 0x36a4038804b03e2) (w 0x51c17282b711f2 0x2f344da80db0006 0x2cb4002866f132e 0x110433986950932))) (q (q (w 0x1d6022806f0dfe 0x226474816d11c1 0xe540a4829d0fd9 0x1d414b80310112) (w 0x200c00186970672 0x7e42e885cb0b92 0x12642cb82cb0522 0x1f5c40088210d2a)) (q (w 0x1bfc2208d571016 0x1bc3398005008a 0x5600a80448063 0x6fc13940318062) (w 0x1d634488f91342 0x70a044c3bb1745 0x23e44d0827315ca 0x21fc344808900e2)))) (q (q (q (w 0x1d6c3d184d90f12 0x6442a7837d0a82 0x20b424581190272 0x165c0fc85d10b96) (w 0x265c5e689b50fce 0x1f5c596866f1006 0x208434a84991016 0x542208d571002)) (q (w 0x1bc37f8673000a 0x22600a8279008a 0x21fc15e89010fe5 0x4640a4837d09b2) (w 0x172c2e4882d10e2 0x265c5e681f90ba2 0x1a5c3378d571006 0xb2c04482970006))) (q (q (w 0x110400a80050b2e 0x1bfc34a84990ce6 0x5413c804500de 0x38444340158062) (w 0xb413c80150006 0x1eaa009c013002a 0x11c0f88221064e 0x3e426384890056)) (q (w 0x36a4144817f00ba 0x1dac4da8791163a 0x200c405818d1042 0x76410a8801101a) (w 0x20cc068891d1436 0x23e405d804b128e 0x1a5c17282b7058a 0x1bfc47386730b2e))))) (q (q (q (q (w 0x51c1a7866b0d2a 0x213c43e894f019a 0x4c022806f000a 0x1b0a00ac00317aa) (w 0xc361402b816e 0x19c00a8007800e 0x17d424e872c802b 0x2e6c1448b1d0c1e)) (q (w 0x202c41087d70092 0x247422481d91002 0x23e4038804b1066 0x239c34b82e5056e) (w 0x114002884f129e 0x5433c8bd50026 0x90c04086fb00de 0xc0158003028e))) (q (q (w 0x54003887c802b 0x8a402640158026 0x56001801500f2 0x5413c80030365) (w 0xc5ea88a88057 0x54009802b0c3e 0x5400388fc802b 0xaa401c40078026)) (q (w 0x5413c81b2802b 0x22a445b40158006 0xc154887d04f2 0xea015c013002a) (w 0x2c4c16f881913ca 0x19cc0028667052e 0x1bc34a80130e02 0x1e00380450942)))) (q (q (q (w 0x98c4b6819f034d 0xd3c1ca8947053a 0xaa4159800711ce 0x199c022800300de) (w 0x4c01180db000a 0x2a22001c02b002a 0x2ab4331833107c6 0xd3408480d7097a)) (q (w 0xc19e833300be 0x12241138082800b 0x2ac196801c800f 0x44f38d8a8027) (w 0x5600082630006 0x4c443b859b0da5 0x2c4440c89e504f2 0x19cc37e805f0532))) (q (q (w 0x34c43d401d8006 0x7b428182fb03a6 0x17243ee803312fe 0x20844da8b3f1552) (w 0x1a542be88011006 0xae001871300be 0x2cd2016c59b10ed 0x2aa400385c91532)) (q (w 0x2cfc01e40078006 0x21ec00388131042 0x10ac42883df0246 0x9e400888710d22) (w 0x268c17180c30056 0x15f437e8673003a 0x72414c81e1002a 0xc02f869510c2)))))) (q (q (q (q (q (w 0x462d68002800f 0xa00ec31b0005 0x16ac001402b834a 0xce2f180028063) (w 0xa01cc5610005 0x1564001403b8aae 0x1162f08002807b 0xa024c5a90005)) (q (w 0x1764001404b8342 0x1764338002809b 0xa037c83f0005 0x31c4001408197a2) (w 0x2263fd80028107 0xa045ccff0005 0x2704001408d977a 0x2be11580028153))) (q (q (w 0xa05acba90005 0x362c00140b79532 0x2fe5df80028177 0xa060c9c50005) (w 0x2a5400140cb9c3e 0x33e5f28002819b 0xa02fc05f0005 0xccc00140d38c02)) (q (w 0x37e1b2800281bb 0xa070c9c70005 0x19400140e383c2 0x9e013800280cb) (w 0xa072c7850005 0x20dc00140e7857e 0x3e6414800281e3 0xa07dc1e70005)))) (q (q (q (w 0x4340014101854a 0x41615580028207 0xa084c8610005 0xd7c001410b8ce2) (w 0x43e27a8002821b 0xa051c0a30005 0x21c001411982b2 0x46e11c8002810f)) (q (w 0xa050c0a10005 0x61c0014025804a 0x29e0538002823b 0xa088c1110005) (w 0x9ac001411f847a 0x49648380028243 0xa093ccb70005 0x199400340038d56))) (q (q (w 0x4ae0648a20800f 0xde2098c48506ee 0x4c41b581150256 0x184025890f0242) (w 0x27dc34382670536 0x140e480070172 0x1fdc04b801a800f 0x99c14d804b11e2)) (q (w 0x545e180b913ee 0x16003800501c6 0x382003c57d0209 0x40409083e3019e) (w 0x9640144005800a 0xa60308713079a 0x13e0008083009d 0x3fc060825906e1))))) (q (q (q (q (w 0x25e2bb834d0682 0x33e50e80830fed 0x21a2070c3030071 0x102071c0dd08aa) (w 0xcf406e834d0156 0x2ac07d80d68083 0x10602080dd069a 0xf1c34b80330c6d)) (q (w 0x9c04e40338e26 0x2ac02083c70182 0x9e06e834d00be 0x2c405d82790fe5) (w 0x14413282630106 0x3340698b848083 0x1e2be81bd000e 0x11a04ec0790081))) (q (q (w 0x352405d8047865e 0x11c43f40b1800a 0x1c05882790fe6 0xcfc68740478ce6) (w 0x21b445880a50826 0x29413c802c814b 0x242c08e813d008e 0x20843d887d7167e)) (q (w 0x161c4098819103a 0x3746d382c31622 0x19cc003857d000a 0xa6434a86fd0cca) (w 0x38c45c40478212 0x1f041328c7f0126 0x2cfc003800110da 0x24e2bb86950afa)))) (q (q (q (w 0x1dc4de808503d1 0x1c4c061847d00da 0x15dc2be800501ba 0x2cfc04982790fe6) (w 0x1bf4339857d0aee 0x1ec440988210d2a 0x16c253825d1032 0x42414c8005008e)) (q (w 0x59c016800080db 0x1b4177830505c6 0xa64023805b094e 0xb60848007000a) (w 0xb4023c1a9110d 0x23c132402d800e 0xb2a02dc0010f82 0x21dc2cd82310d26))) (q (q (w 0x128404b8279053e 0xa640028da70e06 0x9cc0e0805b0212 0x1c2be82c904ea) (w 0x11c04e802d004e 0xb6400b4007800e 0x1406280f10fe2 0x4d423040178afa)) (q (w 0x292c00c87ed0856 0x207441087d7167e 0x5c25386c11026 0x5b42bb80370686) (w 0x5cc03080db0afa 0x42414c86950d0e 0x3c40cc80168033 0x5e2be8005018a))))))) (q (q (q (q (q (q (w 0x3441ca81890f49 0x4f42c3891f167e 0x15f406e84410586 0x64343806101b6) (w 0x279407588131042 0x19a425386c11032 0x19cc34a81090532 0x5c37e8023009e)) (q (w 0xf340778634804f 0xb62c3871304b2 0x247c068805903ad 0x9c01683050862) (w 0x206441089e501d6 0x129c00c86c11026 0x1a1c37e86950532 0x19a4011804f0212))) (q (q (w 0x7da00bc673002e 0x70433f818b0b86 0x15dc1a187f70096 0x18c084857d01ba) (w 0xa6c343817300c2 0x7ac0454019819e 0x9d403e82d90c6e 0x97c3fb80c9168a)) (q (w 0x17c12c81250096 0x1406e80cf0032 0x1634381730afa 0x5cc00280170475) (w 0x19c04e80070d0e 0x97c07083f8800b 0xd0410440078136 0xca00bc2c90406)))) (q (q (q (w 0xac07340198092 0xe7406f80be804f 0x2c9423c838906c6 0x2bc08c80b3024e) (w 0x3a00ec01d07be 0x2892007c0110056 0x99404180bb011e 0x1413c800104c6)) (q (w 0xa6c43840018d12 0x26c34d802d84ca 0x369c2c8807b0586 0x443e886d053e) (w 0x42414c801d001e 0x6a2000c005013a 0x60008887001e 0x9c32c865d09a9))) (q (q (w 0x121a007c02b0206 0x2c32b831d1842 0xa8c05e89bd0122 0x2a408f81b9036a) (w 0x3343a6829900ca 0xac67284a102ba 0x274007812f0022 0x2c1a00ec7030cca)) (q (w 0x21c414b869b10be 0x25dc00e887d10fe 0x46c015809d0e06 0x5200ec001001e) (w 0x20c1cc402784f2 0x89c438829b04ca 0x16443fc8803136a 0x1c0c013886d10fe))))) (q (q (q (q (w 0x1404e84a10cca 0x3522013c01d0002 0xce084829904f2 0xcc1a082790335) (w 0x26c0164033813a 0x265c4da85ff1392 0x21fc2c887f91006 0x1c0c019887d10da)) (q (w 0x740138005013a 0x1c044ef401d8002 0x26f44d587f6804f 0x1f54013814b063a) (w 0x19a424d81cb0f62 0x99c007809b129e 0x2564008802b19ca 0x74443815d0002))) (q (q (w 0x7444381a9013a 0x287404181a68003 0x2007c2910532 0xc1404a401182da) (w 0x8c027859103f6 0x419b80a3001e 0x1404e84a10022 0x400188c0801f)) (q (w 0xe041b94003801e 0x265c3eb837d0716 0xbcc401880b0bea 0x1c0426c869f0d22) (w 0x2540028669086e 0x126c47880030b22 0x28c067894f0536 0x3c431891112b2)))) (q (q (q (w 0xcdc00080111422 0x29c000c005013a 0x3e43d810a8007 0x5ac43d8be90c69) (w 0x19e428e852509a6 0xcaa008c0050e26 0x11402985210866 0x2740d8826d1166)) (q (w 0x41e380190156 0x9e11a8112803b 0x1403280a9030a 0xc8c042800e805b) (w 0xc142158b6f0022 0xb40b3886d0b22 0x129c36088131042 0x1c4c0248299018a))) (q (q (w 0x404e8019078e 0x1437e86650d2a 0x21400e40038006 0x712007c00104da) (w 0x12408580b70492 0x1346974011800a 0x4c1398011008a 0x3c0b382c9063a)) (q (w 0xe00180010156 0x2d2200cc00104d1 0x12459c837f08ea 0x118404e827f078e) (w 0x28c00c812d0002 0xe0018019800a 0x221c0d480010059 0x22c008401d8006)))))) (q (q (q (q (q (w 0xb2418e801304e6 0x400e80ab001e 0x607c80190006 0xe247849f0bd5) (w 0x14194872702be 0x11142538304801f 0x34408b800c8023 0x1c4c0bb800108ae)) (q (w 0x18d404280e8801b 0x2ac15883cd004a 0x114319401984aa 0x197405a8038803b) (w 0xb241ac819706a2 0xb639e8958804b 0x10d420c8a6d1525 0x136456b87e71042))) (q (q (w 0x12019c0050652 0x11241614037862e 0x9e01380048073 0x11600080f9124d) (w 0x202023c0f9019d 0x62024c0011176 0x954065804905ae 0x30ec28140198682)) (q (w 0xc412a80cb0032 0x31c17640198002 0x20c3f640498002 0x1664ac82ad143a) (w 0xb6448f89010f49 0x2a402e8777036a 0xb0c01b860d10ee 0x199402082990942)))) (q (q (q (w 0x211c33c81090d2a 0x1fda02dc0050002 0x1740da82d91202 0x3e413c88c10152) (w 0x6ac05488c080bb 0x1efc3b08e1904f2 0x25b431e863f050a 0x221c02e895909b2)) (q (w 0x16c00280f9008a 0x104c0898c44808b 0x90401580a104aa 0x161c30688770fae) (w 0x2c441618037103a 0x199402082990942 0x19e408480010d2a 0xfa020c0050e02))) (q (q (w 0x32c013863500fa 0x28405482550062 0x6a4013c0010056 0x11402080f9110e) (w 0x14a015c001108e 0xb641aa40318112 0x10dc220810d123e 0x416180390856)) (q (w 0x1e414c86950cf2 0x28b400281090056 0xac011804f0002 0x318c062403f800a) (w 0xe421b8441123e 0x1a5433c80690586 0x28b408480790532 0xac011804f0002))))) (q (q (q (q (w 0x1e9201cc005007e 0x249c1568a1d0106 0xa84131403f8002 0xd5434480d105b2) (w 0x41c39f4041800a 0xc24183b709e2 0x1eec5cd8af3001e 0xcc142878d0fa2)) (q (w 0x25b4699863b0c7e 0x136422480790cf2 0x30042fa85f70652 0x8c0278001145a) (w 0x23c448888630df6 0x164023829b055a 0xe4015803f0082 0x265c2b34003800a))) (q (q (w 0x26c40088031042 0x99c3348dbf0936 0x318c15b82a1018a 0x19e41aa868901a2) (w 0x8c0278a2d00f2 0xac01c803f0892 0x1c04001800100d2 0x55c024400f800a)) (q (w 0xaec57983b90706 0x23c43c687d10172 0xcc06282b710c6 0x19a454982ad0536) (w 0x43c2fb85f50c76 0x30044b68d33008e 0x3c02c84d90652 0x28b403c86790e02)))) (q (q (q (w 0xfc2248023009e 0xc000802b0072 0x3d41764003800a 0x412a80cb019a) (w 0x1a4c02b871c801f 0x28bc007860d0586 0x1c0c1a0872f0426 0x4240008675108e)) (q (w 0xc7416482730356 0xae00286b90006 0x66a019c0030681 0xab44438279001e) (w 0xac16480330282 0xe00180950006 0x21dc389802702cd 0x1c4a007c0030002))) (q (q (w 0x14c0db402b8006 0x48c088807510f6 0x4241ef844f166a 0x379407940338006) (w 0xc3c70c8745027e 0x21c443f85cf00aa 0xc061827905ea 0x1f9c3bd8495002a)) (q (w 0x10c01988011042 0x26d455480270002 0x1bf433c86911006 0x31401b84890cca) (w 0x163c08482990022 0x1404e802b001e 0x9c45c1840c8073 0x148447c830302d6)))))))) (q (q (q (q (q (w 0x137c1da807100e6 0x134c13c8873005e 0x5c419480ed059a 0xe400f81ab035e) (w 0x1e4461f80430066 0x200c4058ad7136a 0x1a4424484a91002 0x1bf433c8001006e)) (q (w 0x9c00a80030cca 0x42414c8011018a 0xac007858f013a 0xf3403a4015800a) (w 0x1bc2e087f30c66 0x21ec69780d5009a 0x13b4272839f0222 0x214464c868907be))) (q (q (w 0x1a400a842b0012 0x4406280030002 0x163c04e81090532 0x26002802b001e) (w 0x23e416a82d70069 0x18da007c00305c6 0x10343fe803b007a 0x5613380030812)) (q (w 0x5200fc0310211 0xe9c487824904de 0xc05582670096 0x1418e82c904e6) (w 0x73c3118024802b 0x49c711835701ca 0x5412f80b31706 0x4c000806905fa)))) (q (q (q (w 0xb2413a80ab00fe 0x140018019063a 0xd6443d8150802b 0x2ac164809f02d2) (w 0x7400540258006 0xd741ac83250a22 0x9241a980d9039e 0xc00980ab00d6)) (q (w 0x9418e82c904ea 0x145405e82668017 0x6400a800b074e 0xb2403f805104e6) (w 0x1400180ab063a 0xbea004c0090017 0x117400d80870096 0x4e00180b91832))) (q (q (w 0x129c00889cb0609 0x120423d85208023 0x3f404c87fd022a 0x324063865b0252) (w 0x4406240159572 0x1e414c800d0e26 0x8c0278a2d0212 0x2400980030002)) (q (w 0x240bb8017000a 0x9c1b640098006 0x2c00480030e26 0x12c00a87f68017) (w 0x8c004800104ce 0x17b407c817700f2 0x1400580030e26 0x3c07b80288023))))) (q (q (q (w 0x8c006817711f2 0x97c0568127003e 0x1e400182e30022 0xbac076400f8016) (w 0x1c29087ad09a6 0x188c31581ab011a 0x494007875706d2 0x44056825f024e)) (q (w 0xb41e9843b0cd2 0xb8c00687130042 0x163c00981770002 0x8c004803f0006) (w 0x5dc00b80050016 0x30016 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h28 h32 h56 h60 h66 h89 h90 h91 h96 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446912 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1094,Z2150,(R u120 Z2837 120)⟩,⟨⟨(R u71 Z369 71),Z3953,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1468,(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨⟨(R Z598 u92 92),Z4087,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u101 (R u65 Z1704 65) 101),Z2458,(R u60 Z3270 60)⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),Z2644,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2218,(R u120 Z2897 120)⟩,⟨⟨Z447,Z3974,Z447,Z447⟩,(R u96 Z1530 96),Z2345,(R u57 Z3123 57)⟩,⟨⟨Z677,Z4107,Z677,Z677⟩,(R Z1761 u66 66),Z2485,Z3327⟩,⟨(R u90 Z899 90),(R u101 Z1941 101),Z2677,Z3689⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3913,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1207 u32 32) u56 56),(R u60 Z2235 60),(R u57 Z2919 57)⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,(R u96 Z1582 96),Z2372,Z3181⟩,⟨⟨(R u71 Z733 71),Z4129,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1837,Z2547,Z3422⟩,⟨(R u91 Z958 91),(R u120 Z2049 120),(R u101 Z2740 101),Z3722⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3930,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2267,(R u121 Z2942 121)⟩,⟨⟨(R u28 Z554 28),Z4053,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u96 Z1647 96),Z2404,Z3234⟩,⟨⟨(R Z779 u32 32),Z4151,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1870,(R Z2592 u122 122),Z3486⟩,⟨(R Z1020 u92 92),(R u121 Z2096 121),(R u120 Z2791 120),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1106,(R Z2166 u122 122),Z2847⟩,⟨⟨(R u1 Z396 1),Z3959,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1494 u89 89),Z2329,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z621 u5 5),Z4091,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1726,Z2464,(R u120 (R u96 Z3299 96) 120)⟩,⟨(R u65 Z853 65),(R u37 Z1911 37),(R u60 Z2649 60),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),Z2222,(R u120 Z2903 120)⟩,⟨⟨Z458,Z3980,Z458,Z458⟩,(R u96 (R u90 Z1537 90) 96),Z2349,(R u121 Z3137 121)⟩,⟨⟨Z695,Z4113,Z695,Z695⟩,Z1773,(R u57 Z2490 57),Z3335⟩,⟨(R Z913 u66 66),(R u37 (R u7 Z1973 7) 37),(R u120 Z2685 120),Z3701⟩⟩,⟨⟨⟨Z267,Z3918,Z267,Z267⟩,(R u120 (R u96 Z1217 96) 120),(R u60 Z2240 60),(R u57 Z2923 57)⟩,⟨⟨(R u91 Z522 91),Z4004,(R u91 Z522 91),(R u91 Z522 91)⟩,(R u96 (R u91 Z1586 91) 96),Z2377,Z3188⟩,⟨⟨(R u71 Z742 71),Z4133,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1845,Z2564,Z3436⟩,⟨(R u28 Z979 28),Z2055,Z2753,Z3746⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3938,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z2274 u124 124),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z573,Z4057,Z573,Z573⟩,(R u96 (R Z1655 u92 92) 96),Z2412,Z3251⟩,⟨⟨Z791,Z4157,Z791,Z791⟩,(R u37 (R Z1888 u5 5) 37),Z2615,Z3514⟩,⟨Z1025,(R u121 Z2109 121),(R u120 Z2795 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1114,Z2170,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z418 65),Z3966,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1500,Z2335,(R u60 Z3073 60)⟩,⟨⟨(R Z646 u69 69),Z4099,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1732,Z2470,(R u96 Z3306 96)⟩,⟨Z868,(R u101 Z1932 101),(R u60 Z2656 60),Z3656⟩⟩,⟨⟨⟨Z161,Z3897,Z161,Z161⟩,(R u71 Z1171 71),(R u60 Z2226 60),(R u120 Z2908 120)⟩,⟨⟨(R u90 Z472 90),Z3987,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u96 Z1542 96),Z2361,(R u121 Z3144 121)⟩,⟨⟨Z702,Z4117,Z702,Z702⟩,Z1813,(R u121 Z2516 121),Z3341⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1999 71) 101),(R Z2697 u124 124),Z3710⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3922,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u120 (R u96 Z1223 96) 120),Z2251,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z529 91),Z4008,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u91 Z1597 91),Z2381,(R Z3207 u122 122)⟩,⟨⟨(R u71 Z749 71),Z4139,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1851,Z2568,Z3445⟩,⟨Z997,Z2064,Z2770,Z3758⟩⟩,⟨⟨⟨Z334,Z3944,Z334,Z334⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u37 Z2294 37),Z2999⟩,⟨⟨Z579,Z4063,Z579,Z579⟩,Z1659,Z2420,Z3259⟩,⟨(R u96 Z800 96),(R u101 Z1892 101),Z2627,Z3545⟩,⟨Z1054,Z2132,Z2804,Z3801⟩⟩⟩,⟨⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z1126,Z2195,(R u120 Z2892 120)⟩,⟨⟨(R Z436 u89 89),Z3970,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1520,Z2341,(R u57 Z3111 57)⟩,⟨⟨(R Z651 u69 69),Z4103,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1750,Z2475,Z3321⟩,⟨Z883,(R u101 Z1937 101),Z2663,Z3665⟩⟩,⟨⟨⟨Z186,Z3901,Z186,Z186⟩,Z1177,Z2230,(R u57 Z2914 57)⟩,⟨⟨(R u90 Z482 90),Z3991,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1568,Z2368,Z3158⟩,⟨⟨(R u7 Z716 7),Z4121,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1819,(R u121 Z2529 121),Z3384⟩,⟨(R u91 Z948 91),Z2029,(R u101 Z2732 101),Z3716⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3926,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 (R u96 Z1228 96) 120),Z2258,(R u121 Z2936 121)⟩,⟨⟨Z541,Z4012,Z541,Z541⟩,(R u96 Z1636 96),Z2388,Z3219⟩,⟨⟨Z759,Z4145,Z759,Z759⟩,Z1866,Z2586,Z3472⟩,⟨Z1008,(R u57 Z2076 57),(R u120 Z2780 120),Z3763⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u60 (R u28 Z1414 28) 60),(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨⟨(R Z593 u92 92),Z4083,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u37 (R u1 Z1678 1) 37),Z2432,Z3263⟩,⟨(R u96 Z804 96),(R u101 Z1899 101),Z2639,Z3587⟩,⟨(R Z1074 u69 69),Z2141,(R Z2829 u56 56),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1095,Z2156,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z370 71),Z3954,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1469,(R u101 Z2320 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z602,Z4088,Z602,Z602⟩,Z1712,Z2460,(R u60 Z3276 60)⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),Z2645,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),Z2219,(R u120 Z2898 120)⟩,⟨⟨Z451,Z3975,Z451,Z451⟩,(R u90 Z1531 90),Z2346,(R u57 Z3124 57)⟩,⟨⟨Z678,Z4108,Z678,Z678⟩,(R Z1762 u66 66),Z2486,Z3328⟩,⟨(R u90 Z901 90),Z1958,(R u120 Z2679 120),Z3690⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3914,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1210 96),Z2236,(R u57 Z2920 57)⟩,⟨⟨(R Z514 u27 27),Z3998,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u96 Z1583 96),Z2374,Z3182⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1839,Z2553,Z3427⟩,⟨(R u91 Z961 91),Z2050,(R u101 Z2742 101),Z3724⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3935,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2270 u124 124),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u28 Z558 28),Z4054,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u96 Z1652 96),Z2408,Z3235⟩,⟨⟨(R Z783 u32 32),Z4152,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u37 Z1873 37),(R Z2593 u122 122),Z3498⟩,⟨(R Z1021 u92 92),(R u121 Z2100 121),(R u120 Z2792 120),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1107,(R Z2167 u122 122),Z2850⟩,⟨⟨(R u1 Z398 1),Z3960,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1495 u89 89),Z2330,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R Z625 u5 5),Z4092,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1728,Z2465,(R u96 Z3300 96)⟩,⟨(R Z859 u89 89),(R u37 Z1912 37),Z2650,Z3647⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,(R u71 Z1163 71),Z2223,(R u120 Z2904 120)⟩,⟨⟨Z467,Z3983,Z467,Z467⟩,(R u96 (R u90 Z1538 90) 96),Z2351,(R u121 Z3138 121)⟩,⟨⟨Z697,Z4114,Z697,Z697⟩,Z1787,(R u57 Z2493 57),Z3337⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),(R u120 Z2686 120),Z3703⟩⟩,⟨⟨⟨Z287,Z3919,Z287,Z287⟩,(R u96 Z1219 96),(R u60 Z2242 60),(R u57 Z2924 57)⟩,⟨⟨Z523,Z4005,Z523,Z523⟩,(R u96 Z1588 96),Z2378,Z3192⟩,⟨⟨(R u71 Z745 71),Z4134,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1846,Z2565,Z3437⟩,⟨(R u28 Z985 28),(R u120 Z2056 120),Z2758,Z3752⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3939,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 Z1384 91),(R Z2275 u124 124),(R u57 Z2951 57)⟩,⟨⟨Z574,Z4058,Z574,Z574⟩,(R u96 Z1656 96),Z2414,Z3253⟩,⟨⟨(R u96 Z794 96),Z4160,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u101 Z1889 101),Z2616,Z3515⟩,⟨Z1028,Z2117,Z2796,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1120,Z2191,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z422 65),Z3967,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1508,Z2336,Z3105⟩,⟨⟨(R Z647 u69 69),Z4100,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1735,Z2472,(R u120 (R u96 Z3310 96) 120)⟩,⟨Z871,(R u101 Z1933 101),Z2657,Z3658⟩⟩,⟨⟨⟨Z164,Z3898,Z164,Z164⟩,(R u71 Z1172 71),Z2227,(R u120 Z2909 120)⟩,⟨⟨(R u90 Z476 90),Z3988,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u90 Z1544 90),Z2365,(R u121 Z3149 121)⟩,⟨⟨Z704,Z4118,Z704,Z704⟩,Z1814,(R u121 Z2519 121),Z3351⟩,⟨Z944,(R u101 (R u71 Z2000 71) 101),Z2700,Z3712⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3923,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1225 96),Z2253,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z531 91),Z4009,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u91 Z1598 91),Z2382,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4140,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1853,Z2574,Z3446⟩,⟨Z999,(R u57 Z2067 57),Z2771,Z3759⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3946,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2299,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z581,Z4064,Z581,Z581⟩,(R u37 (R u1 Z1666 1) 37),Z2424,Z3260⟩,⟨(R u96 Z801 96),(R u101 Z1895 101),Z2632,Z3581⟩,⟨(R Z1070 u69 69),Z2138,Z2806,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1127,Z2201,(R u120 Z2894 120)⟩,⟨⟨Z440,Z3971,Z440,Z440⟩,(R u96 (R u90 Z1527 90) 96),Z2342,(R u57 Z3112 57)⟩,⟨⟨Z652,Z4104,Z652,Z652⟩,Z1752,Z2479,Z3322⟩,⟨(R u90 Z892 90),(R u101 Z1938 101),(R u60 Z2667 60),Z3666⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,Z1182,(R u60 Z2231 60),(R u57 Z2915 57)⟩,⟨⟨(R u90 Z485 90),Z3992,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1569,Z2369,Z3172⟩,⟨⟨(R u7 Z720 7),Z4122,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1820,(R u121 Z2532 121),Z3386⟩,⟨Z950,(R Z2034 u56 56),(R u101 Z2734 101),Z3718⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3927,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1253 57),Z2260,(R u121 Z2937 121)⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,(R u96 Z1641 96),Z2392,Z3231⟩,⟨⟨Z762,Z4146,Z762,Z762⟩,Z1867,(R Z2588 u122 122),Z3475⟩,⟨Z1012,(R u57 Z2080 57),(R u120 Z2781 120),Z3775⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3950,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u28 (R (R Z1415 u26 26) u27 27) 28) u32 32),(R u101 Z2311 101),(R u57 Z3011 57)⟩,⟨⟨(R Z595 u92 92),Z4084,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u101 (R u65 Z1692 65) 101),Z2434,Z3264⟩,⟨Z806,(R u101 Z1901 101),Z2641,Z3589⟩,⟨(R Z1075 u69 69),Z2142,(R u120 Z2833 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2158,(R u120 Z2841 120)⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,Z1470,(R u101 Z2322 101),(R u121 Z3039 121)⟩,⟨⟨Z605,Z4089,Z605,Z605⟩,Z1723,Z2461,(R u120 Z3292 120)⟩,⟨(R u65 Z847 65),(R u37 Z1908 37),Z2646,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),Z2220,(R u120 Z2900 120)⟩,⟨⟨Z453,Z3978,Z453,Z453⟩,(R u90 Z1533 90),Z2347,(R u121 Z3132 121)⟩,⟨⟨Z685,Z4109,Z685,Z685⟩,(R Z1763 u66 66),Z2487,Z3331⟩,⟨(R u90 Z905 90),(R u37 (R u7 Z1962 7) 37),(R u120 Z2680 120),Z3692⟩⟩,⟨⟨⟨Z261,Z3915,Z261,Z261⟩,(R u96 Z1213 96),(R u60 Z2237 60),(R u57 Z2921 57)⟩,⟨⟨(R Z519 u27 27),Z4001,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u96 (R u91 Z1584 91) 96),Z2375,Z3183⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1842,Z2562,Z3430⟩,⟨Z966,(R u120 Z2051 120),(R u101 Z2746 101),Z3733⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3936,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z2272 u124 124),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u28 Z565 28),Z4055,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u96 (R Z1653 u92 92) 96),Z2409,Z3236⟩,⟨⟨(R u96 Z787 96),Z4153,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u37 Z1879 37),Z2594,Z3500⟩,⟨(R Z1022 u92 92),(R u121 Z2102 121),(R u120 Z2793 120),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1109,(R Z2168 u122 122),Z2858⟩,⟨⟨Z410,Z3961,Z410,Z410⟩,(R Z1496 u89 89),Z2332,(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,Z1729,Z2466,(R u120 Z3304 120)⟩,⟨Z864,(R u37 Z1913 37),Z2651,Z3652⟩⟩,⟨⟨⟨Z156,Z3895,Z156,Z156⟩,(R u71 Z1165 71),Z2224,(R u120 Z2906 120)⟩,⟨⟨(R u90 Z469 90),Z3985,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u96 (R u90 Z1539 90) 96),Z2356,(R u121 Z3142 121)⟩,⟨⟨Z699,Z4115,Z699,Z699⟩,Z1788,(R u57 Z2497 57),Z3338⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),Z2689,Z3707⟩⟩,⟨⟨⟨Z289,Z3920,Z289,Z289⟩,(R u120 Z1221 120),(R u60 Z2243 60),(R u57 Z2925 57)⟩,⟨⟨(R u91 Z525 91),Z4006,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u96 Z1589 96),Z2379,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1848,Z2566,Z3439⟩,⟨(R u28 Z988 28),(R u120 Z2057 120),Z2760,Z3753⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3940,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1385 91),(R u37 Z2278 37),(R u57 Z2952 57)⟩,⟨⟨Z576,Z4059,Z576,Z576⟩,(R u96 (R Z1657 u92 92) 96),Z2415,Z3257⟩,⟨⟨(R u96 Z796 96),Z4161,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u101 Z1890 101),Z2618,Z3531⟩,⟨Z1032,Z2122,Z2797,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1123,Z2193,(R u120 Z2890 120)⟩,⟨⟨(R u65 Z424 65),Z3968,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1509,Z2339,(R u57 Z3106 57)⟩,⟨⟨(R Z649 u69 69),Z4101,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1737,Z2473,Z3318⟩,⟨Z877,(R u101 Z1934 101),(R u60 Z2661 60),Z3661⟩⟩,⟨⟨⟨Z184,Z3899,Z184,Z184⟩,(R u71 Z1174 71),Z2228,(R u120 Z2910 120)⟩,⟨⟨(R u90 Z478 90),Z3989,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1545 90),Z2366,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z713 7),Z4119,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1817,(R u121 Z2523 121),Z3353⟩,⟨(R u91 Z945 91),Z2011,Z2722,Z3713⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3924,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u120 (R u96 Z1226 96) 120),Z2254,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z535 91),Z4010,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u96 Z1634 96),Z2383,(R Z3210 u122 122)⟩,⟨⟨Z754,Z4141,Z754,Z754⟩,Z1858,Z2580,Z3458⟩,⟨Z1000,(R u57 Z2070 57),Z2772,Z3760⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3947,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R u101 Z2304 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z583,Z4079,Z583,Z583⟩,(R u37 (R u1 Z1672 1) 37),Z2427,Z3261⟩,⟨Z802,(R u101 Z1896 101),Z2636,Z3585⟩,⟨(R Z1072 u69 69),Z2139,Z2817,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1128,Z2205,(R u120 Z2895 120)⟩,⟨⟨Z441,Z3972,Z441,Z441⟩,(R u96 Z1528 96),Z2343,(R u57 Z3117 57)⟩,⟨⟨Z673,Z4105,Z673,Z673⟩,Z1755,Z2482,Z3324⟩,⟨Z894,(R u101 Z1939 101),(R u120 Z2674 120),Z3670⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3908,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1183,(R u60 Z2233 60),(R u57 Z2916 57)⟩,⟨⟨(R Z488 u66 66),Z3993,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u96 (R u91 Z1580 91) 96),Z2370,Z3179⟩,⟨⟨(R u7 Z722 7),Z4123,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1821,Z2537,Z3390⟩,⟨(R u91 Z952 91),(R Z2035 u56 56),(R u101 Z2736 101),Z3719⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3928,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1254 57),Z2262,(R u121 Z2939 121)⟩,⟨⟨(R u28 Z549 28),Z4016,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u96 Z1642 96),Z2394,Z3232⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1868,(R Z2589 u122 122),Z3477⟩,⟨(R Z1017 u92 92),Z2086,(R u120 Z2783 120),Z3776⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1447,(R u101 Z2313 101),(R u57 Z3013 57)⟩,⟨⟨(R Z596 u92 92),Z4085,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u101 (R u65 Z1698 65) 101),Z2435,(R u60 Z3265 60)⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),Z2642,Z3591⟩,⟨Z1076,Z2143,(R u120 Z2834 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,(R Z2164 u122 122),Z2843⟩,⟨⟨Z387,Z3958,Z387,Z387⟩,Z1471,Z2325,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z609,Z4090,Z609,Z609⟩,Z1724,Z2462,(R u96 Z3294 96)⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z2647,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1149 7),Z2221,(R u120 Z2901 120)⟩,⟨⟨Z455,Z3979,Z455,Z455⟩,Z1535,Z2348,(R u121 Z3136 121)⟩,⟨⟨Z691,Z4112,Z691,Z691⟩,Z1765,Z2488,Z3333⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1971 7) 37),Z2683,Z3696⟩⟩,⟨⟨⟨Z264,Z3916,Z264,Z264⟩,(R u120 Z1215 120),(R u60 Z2239 60),(R u57 Z2922 57)⟩,⟨⟨Z520,Z4003,Z520,Z520⟩,(R u96 (R u91 Z1585 91) 96),Z2376,Z3184⟩,⟨⟨(R u71 Z740 71),Z4132,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1843,Z2563,Z3433⟩,⟨Z970,(R u120 Z2054 120),Z2748,Z3735⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3937,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R Z2273 u124 124),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z568,Z4056,Z568,Z568⟩,(R u96 (R Z1654 u92 92) 96),Z2411,Z3237⟩,⟨⟨(R u96 Z790 96),Z4156,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u37 Z1880 37),Z2606,Z3506⟩,⟨Z1023,(R u121 Z2106 121),(R u120 Z2794 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3866,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1111,(R Z2169 u122 122),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z415 65),Z3964,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1498 u89 89),Z2333,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z644,Z4094,Z644,Z644⟩,Z1731,Z2468,(R u120 (R u96 Z3305 96) 120)⟩,⟨Z865,Z1931,(R u60 Z2655 60),Z3653⟩⟩,⟨⟨⟨Z160,Z3896,Z160,Z160⟩,(R u71 Z1167 71),Z2225,(R u120 Z2907 120)⟩,⟨⟨Z470,Z3986,Z470,Z470⟩,(R u96 Z1541 96),Z2358,(R u121 Z3143 121)⟩,⟨⟨Z701,Z4116,Z701,Z701⟩,Z1799,(R u57 Z2503 57),Z3339⟩,⟨Z924,(R u101 (R u71 Z1997 71) 101),(R u120 Z2692 120),Z3708⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3921,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1222 96),Z2250,(R u57 Z2926 57)⟩,⟨⟨Z526,Z4007,Z526,Z526⟩,(R u91 Z1592 91),Z2380,(R Z3206 u122 122)⟩,⟨⟨(R u71 Z748 71),Z4138,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1849,Z2567,Z3443⟩,⟨Z993,Z2059,Z2762,Z3756⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3941,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u91 Z1386 91),(R u37 Z2291 37),(R u57 Z2954 57)⟩,⟨⟨Z577,Z4060,Z577,Z577⟩,(R u96 (R Z1658 u92 92) 96),Z2418,Z3258⟩,⟨⟨(R u96 Z798 96),Z4167,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u101 Z1891 101),Z2619,Z3534⟩,⟨Z1050,Z2126,Z2799,Z3791⟩⟩⟩,⟨⟨⟨⟨Z61,Z3875,Z61,Z61⟩,Z1124,Z2194,(R u120 Z2891 120)⟩,⟨⟨(R u65 Z428 65),Z3969,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1510,Z2340,(R u57 Z3110 57)⟩,⟨⟨(R Z650 u69 69),Z4102,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1749,Z2474,Z3319⟩,⟨Z880,(R u101 Z1936 101),(R u60 Z2662 60),Z3663⟩⟩,⟨⟨⟨Z185,Z3900,Z185,Z185⟩,(R u71 Z1175 71),(R u60 Z2229 60),(R u120 Z2911 120)⟩,⟨⟨Z479,Z3990,Z479,Z479⟩,Z1553,Z2367,Z3155⟩,⟨⟨(R u7 Z714 7),Z4120,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1818,(R u121 Z2525 121),Z3382⟩,⟨Z947,Z2022,(R u101 Z2729 101),Z3715⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3925,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1227 120),Z2256,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z538 91),Z4011,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u96 Z1635 96),Z2385,Z3211⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,Z1865,Z2583,Z3469⟩,⟨Z1002,(R u57 Z2074 57),Z2773,Z3762⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3948,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u91 (R Z1391 u89 89) 91) u92 92),(R u101 Z2307 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z587,Z4080,Z587,Z587⟩,(R u37 (R u1 Z1677 1) 37),Z2430,Z3262⟩,⟨(R u96 Z803 96),(R u101 Z1898 101),Z2637,Z3586⟩,⟨(R Z1073 u69 69),Z2140,Z2824,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1129,Z2217,(R u120 Z2896 120)⟩,⟨⟨Z444,Z3973,Z444,Z444⟩,(R u96 Z1529 96),Z2344,(R u57 Z3118 57)⟩,⟨⟨Z675,Z4106,Z675,Z675⟩,(R Z1760 u66 66),Z2484,Z3325⟩,⟨(R u90 Z895 90),(R u101 Z1940 101),Z2676,Z3675⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3912,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1194,Z2234,(R u57 Z2917 57)⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,(R u96 Z1581 96),Z2371,Z3180⟩,⟨⟨(R u7 Z723 7),Z4128,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1830,Z2541,Z3410⟩,⟨(R u91 Z954 91),Z2048,(R u101 Z2738 101),Z3721⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3929,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u90 Z1331 90),Z2264,(R u121 Z2940 121)⟩,⟨⟨(R u28 Z552 28),Z4052,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u96 Z1646 96),Z2401,Z3233⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,Z1869,(R Z2591 u122 122),Z3481⟩,⟨(R Z1018 u92 92),(R u121 Z2093 121),(R u120 Z2790 120),Z3778⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3952,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1448,(R u101 Z2316 101),(R u121 Z3036 121)⟩,⟨⟨(R Z597 u92 92),Z4086,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u101 (R u65 Z1703 65) 101),Z2456,Z3267⟩,⟨Z833,Z1905,Z2643,Z3613⟩,⟨Z1083,Z2145,(R u120 Z2836 120),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
